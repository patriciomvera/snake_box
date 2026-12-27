import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s40038 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 114852675792889672658288700) (lf 8707610881700160389140) (lf 57349)) (node (lf 237593) (lf 113262784528412) (lf 237593) (lf 237593)) (node (lf 139100905971885) (lf 6715371534432717832222) (lf 139100905971885) (lf 139100905971885)) (node (lf 6241820701) (lf 122608297689144) (lf 6241820701) (lf 6241820701))) (node (node (lf 79791760533807327459983364) (lf 3227913) (lf 1098968476816965668) (lf 79791760533807327459983364)) (node (lf 128104447402121) (lf 139651063988320) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 1135001672419639340) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 8707529810309797806088) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891648401540) (lf 3375425) (lf 846770192461004842) (lf 918828891648401540)) (node (lf 1417361) (lf 954846689523630104) (lf 1417361) (lf 1417361)) (node (lf 100949364644900102929465358) (lf 1144050653250650208) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298226494919463764140) (lf 9445831918823750402056) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108257235077) (lf 3244399) (lf 1044949469739221048) (lf 117108257235077)) (node (lf 105015642841239) (lf 1134999473395925020) (lf 105015642841239) (lf 105015642841239)) (node (lf 729111) (lf 1044951121959649300) (lf 729111) (lf 729111)) (node (lf 139104664461525) (lf 8560145011103226118156) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1204363) (lf 139104127525053) (lf 1153002877057695764) (lf 1204363)) (node (lf 1351717) (lf 107212987695134) (lf 1351717) (lf 1351717)) (node (lf 140200551833759) (lf 918821191845249054) (lf 140200551833759) (lf 140200551833759)) (node (lf 8657838161) (lf 1098994320172548156) (lf 8657838161) (lf 8657838161))) (node (node (lf 110512261243017) (lf 3391773) (lf 8560226089090658467876) (lf 110512261243017)) (node (lf 1053936882281627786) (lf 900799095143366672) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119311039013001) (lf 139646433230894) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751456828358694338600) (lf 7674593206973476683784) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113810124955787) (lf 3457357) (lf 9445615764733333897258) (lf 113810124955787)) (node (lf 16308953267) (lf 9150341748868272947224) (lf 16308953267) (lf 16308953267)) (node (lf 44535523155985) (lf 1004406080123928584) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040960233) (lf 6272631652368769122316) (lf 16040960233) (lf 16040960233))) (node (node (lf 12282159251) (lf 3187075) (lf 9445615774628938547260) (lf 12282159251)) (node (lf 3825655833) (lf 113254932529180) (lf 3825655833) (lf 3825655833)) (node (lf 2023623) (lf 950373881590972452) (lf 2023623) (lf 2023623)) (node (lf 17114783987) (lf 9445795892225754628108) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630814725) (lf 9445881521099733975230) (lf 7010510435711887654948) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 10939531310) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 819747497601056808) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 1044951125986181200) (lf 1892547) (lf 1892547))) (node (node (lf 10403029131) (lf 3457321) (lf 9445498668943998795814) (lf 10403029131)) (node (lf 15906218155) (lf 9371702673355143708688) (lf 15906218155) (lf 15906218155)) (node (lf 59928551710733) (lf 7527172402059630149686) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638012073) (lf 9002812823478508863496) (lf 15638012073) (lf 15638012073))) (node (node (lf 44531361882121) (lf 3359063) (lf 1098976173398360114) (lf 44531361882121)) (node (lf 64325524332597) (lf 9150404799263056248856) (lf 64325524332597) (lf 64325524332597)) (node (lf 114912858284177) (lf 950357387305697292) (lf 114912858284177) (lf 114912858284177)) (node (lf 1990771) (lf 9445480640251838119948) (lf 1990771) (lf 1990771))) (node (node (lf 118757524684936) (lf 79169333723152) (lf 8560172060188781084734) (lf 118757524684936)) (node (lf 16845889725) (lf 954863182198259740) (lf 16845889725) (lf 16845889725)) (node (lf 14564270233) (lf 1062965521677123622) (lf 14564270233) (lf 14564270233)) (node (lf 141303956300021) (lf 6936741461720796839950) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 9597689991) (lf 17249067261) (lf 6936777502612443775012) (lf 9597689991)) (node (lf 1384489) (lf 109964249792584) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 94564442816556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 6051162634893771505672) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000833945388945089052676) (lf 3277107) (lf 9445579733737291612198) (lf 81000833945388945089052676)) (node (lf 34637770743847) (lf 9150503874056812068880) (lf 34637770743847) (lf 34637770743847)) (node (lf 121510062301325) (lf 927853679867445324) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 9445579717244617195528) (lf 1941613) (lf 1941613))) (node (node (lf 3422740499) (lf 3309923) (lf 9445831941913494585394) (lf 3422740499)) (node (lf 134702859460773) (lf 927828389891653660) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632852) (lf 1153044109549633548) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528305913909) (lf 9445534683447366664204) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86441664369572064459407374) (lf 89620801110044) (lf 9445804936808404729936) (lf 86441664369572064459407374)) (node (lf 1126003272882405530) (lf 1135019264605519900) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2056415) (lf 1098994318964588586) (lf 2056415) (lf 2056415)) (node (lf 17114833147) (lf 8707800029585975410702) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 155655) (lf 141304224768189) (lf 9445498659048394145812) (lf 155655)) (node (lf 794653) (lf 10939531292) (lf 794653) (lf 794653)) (node (lf 4228309023) (lf 7527046288075924013086) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 129756532932664) (lf 14832804045) (lf 14832804045))) (node (node (lf 79791760605869320014209028) (lf 3195149) (lf 7674692301558441803812) (lf 79791760605869320014209028)) (node (lf 15637749897) (lf 684626310076760080) (lf 15637749897) (lf 15637749897)) (node (lf 99135754527527676485861384) (lf 9372080991117006307372) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 6567779555349635563528) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789811215) (lf 3506497) (lf 1098971775351849002) (lf 43432789811215)) (node (lf 30240126951443) (lf 1143997876691763224) (lf 30240126951443) (lf 30240126951443)) (node (lf 131405666967695) (lf 1004379691844468744) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438094895) (lf 7674485122781442850828) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 954862087250813074) (lf 3482023) (lf 1062977062656868408) (lf 954862087250813074)) (node (lf 105015642742935) (lf 819749693805658140) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038938879508502) (lf 1153044110086504468) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9298276040563618513076) (lf 8560172032700990390284) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 1597587) (lf 9445872513899808129212) (lf 9002857866071852417044) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 107213658783784) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516153) (lf 1134993975838244894) (lf 516153) (lf 516153)) (node (lf 827459) (lf 1153024867290570812) (lf 827459) (lf 827459))) (node (node (lf 7379454317793297612932) (lf 3178789) (lf 8707908128071660404772) (lf 7379454317793297612932)) (node (lf 59926403964965) (lf 79171279880208) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 7527091336166825705524) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257865) (lf 9445480638052814864392) (lf 15638257865) (lf 15638257865))) (node (node (lf 927820697673220230) (lf 3539279) (lf 8707908131370195288106) (lf 927820697673220230)) (node (lf 33538930286643) (lf 774702705234247704) (lf 33538930286643) (lf 33538930286643)) (node (lf 53331750395977) (lf 1044951121154342920) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248936145) (lf 7010501415318493364236) (lf 17248936145) (lf 17248936145))) (node (node (lf 6715326495144419672198) (lf 3416479) (lf 9002947960054632546364) (lf 6715326495144419672198)) (node (lf 3825639465) (lf 138546786975772) (lf 3825639465) (lf 3825639465)) (node (lf 1777753) (lf 1062965521542905892) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 6272631653468280750094) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221568645) (lf 2105473) (lf 9445480653445977653284) (lf 13221568645)) (node (lf 88859811120685952419553314) (lf 138551552344110) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115941660810297348) (lf 900812290893873192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 1062977069569114216) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3260715) (lf 855775192826708006) (lf 11476787339)) (node (lf 103915460059277) (lf 918813493921431568) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928551661581) (lf 1116992771199860790) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 1044909887320424456) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956877) (lf 3440987) (lf 8781496953679609561138) (lf 9731956877)) (node (lf 33538661720085) (lf 927825092565123096) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432081) (lf 1004406080392364044) (lf 14027432081) (lf 14027432081)) (node (lf 16846332147) (lf 7010528436916257636364) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671579275) (lf 89619862126608) (lf 9445831948510564352062) (lf 10671579275)) (node (lf 12684976283) (lf 1144014369366392860) (lf 12684976283) (lf 12684976283)) (node (lf 1007699) (lf 950357389318963242) (lf 1007699) (lf 1007699)) (node (lf 136905641238745) (lf 9002812826777043746830) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 10134610055) (lf 3162371) (lf 8560090981101837107236) (lf 10134610055)) (node (lf 31338833174537) (lf 112163273048140) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893181639) (lf 7527091331768779194412) (lf 13893181639) (lf 13893181639)) (node (lf 16443580645) (lf 7674476113383164837896) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017453136398098436) (lf 3359031) (lf 8560226090190170095654) (lf 81000834017453136398098436)) (node (lf 61027123585067) (lf 1134986279256850448) (lf 61027123585067) (lf 61027123585067)) (node (lf 130305886822541) (lf 1144026463994642508) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788191944845590572) (lf 7674728314962298044424) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7748434236364146507923) (lf 3228009) (lf 1044938474622779448) (lf 7748434236364146507923)) (node (lf 1098981675319574692) (lf 1134993975837704220) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134704738771093) (lf 950362884998135822) (lf 134704738771093) (lf 134704738771093)) (node (lf 112434676557187076642734132) (lf 936825693676175372) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 999886538786652302) (lf 107213926793244) (lf 9445795942803289505896) (lf 999886538786652302)) (node (lf 4094074909) (lf 1117005965339246620) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 950363986925699122) (lf 1728667) (lf 1728667)) (node (lf 17114816755) (lf 8781695092272004923406) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1138821) (lf 141304224719069) (lf 8707664924895688933396) (lf 1138821)) (node (lf 303139) (lf 136352529055772) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 954849988058660894) (lf 8523341855) (lf 8523341855)) (node (lf 794719) (lf 140752454680632) (lf 794719) (lf 794719))) (node (node (lf 110511187370119) (lf 3244303) (lf 9002857874867945439268) (lf 110511187370119)) (node (lf 58827026571307) (lf 9297843639466133225488) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912455614601) (lf 927851479636181038) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 7231862342004387381256) (lf 15503777959) (lf 15503777959))) (node (node (lf 81605370723237347941498886) (lf 3195205) (lf 7674692304856976687146) (lf 81605370723237347941498886)) (node (lf 92487031301390908245950482) (lf 9150296712871999160344) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8781650092566125297862) (lf 950352988990685192) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503584176538449985582) (lf 9445372553860781031436) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1237015) (lf 3252619) (lf 1153055653616320568) (lf 1237015)) (node (lf 1107989974220161174) (lf 954857684640038940) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023641) (lf 1004400584444756004) (lf 2023641) (lf 2023641)) (node (lf 9298276040562678857908) (lf 8781587004781436207116) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1409359877) (lf 70927023726655) (lf 8707908119275567382548) (lf 1409359877)) (node (lf 99517145063557) (lf 107213927219244) (lf 99517145063557) (lf 99517145063557)) (node (lf 8657543225) (lf 927833887449923624) (lf 8657543225) (lf 8657543225)) (node (lf 942147) (lf 1071979319612260414) (lf 942147) (lf 942147))) (node (node (lf 1006739467) (lf 3309861) (lf 8781713118765142343716) (lf 1006739467)) (node (lf 33538124849165) (lf 711647912404434960) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 9150503893848021368884) (lf 5302231115) (lf 5302231115)) (node (lf 128108608430249) (lf 7674611221371986198536) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1187857) (lf 3293521) (lf 9003074050948594499626) (lf 1187857)) (node (lf 33538661834789) (lf 83569326538776) (lf 33538661834789) (lf 33538661834789)) (node (lf 12396576851988690042896) (lf 1153037512211431432) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15906709713) (lf 8781388846397831544844) (lf 15906709713) (lf 15906709713))) (node (node (lf 31337759285257) (lf 3383707) (lf 9003056046445689634876) (lf 31337759285257)) (node (lf 66524279119897) (lf 918833285130780700) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510288969) (lf 1098994318561935396) (lf 6510288969) (lf 6510288969)) (node (lf 70926621122617) (lf 8560027918612425900046) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 11074183301) (lf 70927023808609) (lf 7010528450110397169700) (lf 11074183301)) (node (lf 100616656707719) (lf 918841538581725238) (lf 100616656707719) (lf 100616656707719)) (node (lf 112713432342661) (lf 927833888658145320) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 1071986467847127148) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3359023) (lf 1071947978161717286) (lf 7453250302387237781643)) (node (lf 15906218149) (lf 1143993478645399568) (lf 15906218149) (lf 15906218149)) (node (lf 114912724082885) (lf 9298077857433082495048) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 1152996279987929096) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731940489) (lf 3440993) (lf 9002893911361545863218) (lf 9731940489)) (node (lf 93091568025198314593222676) (lf 1143997876692320280) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1745107) (lf 950373879980359692) (lf 1745107) (lf 1745107)) (node (lf 9224480056519836713138) (lf 8781415867995595816972) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946329101) (lf 107212584484888) (lf 9003074065242245660740) (lf 1946329101)) (node (lf 12819194011) (lf 109957605818396) (lf 12819194011) (lf 12819194011)) (node (lf 104576584825608356753915930) (lf 1004406082405629994) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1121531563521933528) (lf 7231970431693979353102) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13356032135) (lf 3227907) (lf 9445534696641506197540) (lf 13356032135)) (node (lf 57728185999397) (lf 113262784675918) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893165191) (lf 900814489917128748) (lf 13893165191) (lf 13893165191)) (node (lf 15906676933) (lf 6936615357632695353352) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787525) (lf 3178809) (lf 9445777892120896274470) (lf 112709673787525)) (node (lf 61026049777679) (lf 756688302966538264) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 1135020364117311566) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726093) (lf 8781587002582412951560) (lf 15906726093) (lf 15906726093))) (node (node (lf 46732801155093) (lf 3178861) (lf 1153024867290284088) (lf 46732801155093)) (node (lf 1499191) (lf 810740295393411100) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 1004392886789505044) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 1152998479011184652) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8191210140077751713934) (lf 100066497314844) (lf 9445831974898843418734) (lf 8191210140077751713934)) (node (lf 8389107741) (lf 1144030862041055260) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956932425629850) (lf 1062965522482430002) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056427) (lf 6272631656766815633428) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1138823) (lf 141304224522429) (lf 882786895388934164) (lf 1138823)) (node (lf 1351843) (lf 139651063988252) (lf 1351843) (lf 1351843)) (node (lf 69823216607263) (lf 819742000042917918) (lf 69823216607263) (lf 69823216607263)) (node (lf 1827023) (lf 1044951124644003900) (lf 1827023) (lf 1827023))) (node (node (lf 110511187370117) (lf 3195157) (lf 9445588739837034741796) (lf 110511187370117)) (node (lf 10994736874783047434250) (lf 774698303697944592) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912455598217) (lf 113256140750894) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500509225) (lf 9445471630853560107016) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113809185431691) (lf 3408201) (lf 9445579735936314867754) (lf 113809185431691)) (node (lf 133602945179827) (lf 7379454317788934766616) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092016033906830) (lf 116007603994632) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718439) (lf 8559955859918876213260) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671562903) (lf 3449251) (lf 7674728343549600366652) (lf 10671562903)) (node (lf 31339772813353) (lf 1144008871808172060) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728663) (lf 1004406082002976804) (lf 1728663) (lf 1728663)) (node (lf 16712130803) (lf 9003056020057410568204) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2483134469) (lf 115457138711701987074490430) (lf 6272640672762163413028) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 1144021519279570988) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 1144006672784932904) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1044951125180874820) (lf 1990885) (lf 1990885))) (node (node (lf 2885804043) (lf 3227943) (lf 9445831934216913190948) (lf 2885804043)) (node (lf 11068532865973856010252) (lf 7527028265980833103888) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15772278987) (lf 1116991671688233012) (lf 15772278987) (lf 15772278987)) (node (lf 136904835899561) (lf 801715504221143048) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1140973577) (lf 3424597) (lf 846774590507515954) (lf 1140973577)) (node (lf 64324987412517) (lf 9150395792063801491480) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858317001) (lf 1004392886252634124) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105577) (lf 6936723446222775697420) (lf 2105577) (lf 2105577))) (node (node (lf 84122707067016) (lf 3506559) (lf 9445795918614033694780) (lf 84122707067016)) (node (lf 94300641405253634983526424) (lf 1135006070465789980) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14564368585) (lf 950352991003951142) (lf 14564368585) (lf 14564368585)) (node (lf 113643749955258445950943288) (lf 6936723447322287325198) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1105927) (lf 8658067577) (lf 8781415881189735350308) (lf 1105927)) (node (lf 1035927981128999074) (lf 918844280247222307) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125907840311429) (lf 1144006672785342504) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258149) (lf 1153051261945249900) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143965709) (lf 3522863) (lf 7674692302657953431590) (lf 42333143965709)) (node (lf 103915460010125) (lf 7527172381168909221904) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 1135017065582428232) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 8560136001704948105224) (lf 16040943787) (lf 16040943787))) (node (node (lf 936828446616682632) (lf 3162467) (lf 9003056040948131495986) (lf 936828446616682632)) (node (lf 99517816152213) (lf 810734797835190300) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 1062965519932293132) (lf 1744981) (lf 1744981)) (node (lf 66528306159669) (lf 6936777489418304241676) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 33537050976269) (lf 918841536568459288) (lf 8707908152260916215888) (lf 33537050976269)) (node (lf 855787295240175770) (lf 927853678659469340) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 2056413) (lf 1044951123436044330) (lf 2056413) (lf 2056413)) (node (lf 8523849851) (lf 8781496933888400261134) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 936838887815708708) (lf 40133852274697)) (node (lf 11342766245) (lf 136352529055840) (lf 11342766245) (lf 11342766245)) (node (lf 57729259986953) (lf 9371864818334892130348) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 6272559592575707807752) (lf 15369543845) (lf 15369543845))) (node (node (lf 918813498284261508) (lf 3244349) (lf 801734195918815274) (lf 918813498284261508)) (node (lf 11142328850567594819598) (lf 819738698689249304) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1695823) (lf 1135023662652194900) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 9445777875628221857800) (lf 16980484269) (lf 16980484269))) (node (node (lf 83418980840616371454885892) (lf 3309933) (lf 1044942872669356088) (lf 83418980840616371454885892)) (node (lf 93694038668630720082395158) (lf 927833887449874460) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9002984002601856041108) (lf 950362885400789012) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104933028021) (lf 8560136003903971360780) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 253977) (lf 109964249595932) (lf 253977) (lf 253977)) (node (lf 11658900734476825231388) (lf 1135043453861691420) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 8389402717) (lf 1153044112099770418) (lf 8389402717) (lf 8389402717)) (node (lf 70926889492541) (lf 7674584206371291693076) (lf 70926889492541) (lf 70926889492541)))))) (node (node (node (node (node (lf 90117) (lf 114852675792889672121417788) (lf 6567806583544469602324) (lf 90117)) (node (lf 6509797401) (lf 116559171977244) (lf 6509797401) (lf 6509797401)) (node (lf 138551150149804) (lf 7822176178857304195102) (lf 138551150149804) (lf 138551150149804)) (node (lf 8389369933) (lf 116011630624824) (lf 8389369933) (lf 8389369933))) (node (node (lf 79791760605864921497911300) (lf 3293449) (lf 1153011673150717988) (lf 79791760605864921497911300)) (node (lf 11342749833) (lf 1135043458626453624) (lf 11342749833) (lf 11342749833)) (node (lf 99135754527527676485877828) (lf 1144008871808598060) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 9445399573259522048008) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 3408193) (lf 882798990016839722) (lf 1171471)) (node (lf 1384593) (lf 83569326391320) (lf 1384593) (lf 1384593)) (node (lf 100949364644900102929432590) (lf 1144052852273938528) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 6051171644292049518604) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 3285391) (lf 1062963868517138488) (lf 117110136316053)) (node (lf 135802505322675) (lf 1144006672784883740) (lf 135802505322675) (lf 135802505322675)) (node (lf 974919) (lf 1062965520469164052) (lf 974919) (lf 974919)) (node (lf 139104664461493) (lf 8707718963693170966540) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1335435) (lf 9445872513900345131228) (lf 7674692292762348781588) (lf 1335435)) (node (lf 29140078370853) (lf 92369915854888) (lf 29140078370853) (lf 29140078370853)) (node (lf 139650796011678) (lf 927828391100006430) (lf 139650796011678) (lf 139650796011678)) (node (lf 106390194929471084095537232) (lf 1099000917242314812) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 6198790635083801870468) (lf 3440925) (lf 8707800041680603316260) (lf 6198790635083801870468)) (node (lf 1417261) (lf 918813493921284112) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 1135043453861691438) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282196222757367775272) (lf 8560036922513145774088) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 113810124955783) (lf 3359055) (lf 8560226092389193351210) (lf 113810124955783)) (node (lf 16308920467) (lf 9371702677753190219800) (lf 16308920467) (lf 16308920467)) (node (lf 53331750412361) (lf 950367282642059272) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958125) (lf 6567779557548658819084) (lf 1958125) (lf 1958125))) (node (node (lf 10671546503) (lf 3219847) (lf 8560226102284798001212) (lf 10671546503)) (node (lf 8120639543) (lf 116553870065692) (lf 8120639543) (lf 8120639543)) (node (lf 1630359) (lf 1004417077119418404) (lf 1630359) (lf 1630359)) (node (lf 16577880247) (lf 9445804899425009385484) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9463472261) (lf 9445881521099197104318) (lf 7674593222366639472676) (lf 9463472261)) (node (lf 1368103) (lf 13087014958) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 9150404808059149271080) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 1062965524495695952) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3162411) (lf 6936777503711955402790) (lf 11476770955)) (node (lf 103915460059301) (lf 774698307187736592) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162629) (lf 9298059833138968330294) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835670185) (lf 846751500763332616) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5435957261) (lf 3424599) (lf 1153019369732112434) (lf 5435957261)) (node (lf 31339638464533) (lf 7527172385566955733016) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448465) (lf 116007872430092) (lf 14027448465) (lf 14027448465)) (node (lf 7852679219) (lf 6567806579146423091212) (lf 7852679219) (lf 7852679219))) (node (node (lf 118757524668552) (lf 107212047613968) (lf 8560226103384309628990) (lf 118757524668552)) (node (lf 12685041835) (lf 100062001020956) (lf 12685041835) (lf 12685041835)) (node (lf 16711884953) (lf 1062972118746890278) (lf 16711884953) (lf 16711884953)) (node (lf 136905775554793) (lf 8707628892800135020558) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 10134560903) (lf 17249067257) (lf 7010564478907416199204) (lf 10134560903)) (node (lf 31338833174565) (lf 1135017070347386952) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172895966150788) (lf 7527082324569524437036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 630578718380752904) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017446539126980612) (lf 3326259) (lf 8560145025396877279270) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 927820694518611984) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 954875277631717452) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478765) (lf 7231979435594699227144) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10134659219) (lf 3342691) (lf 855787287454646328) (lf 10134659219)) (node (lf 134702859460757) (lf 954849988058529820) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726246480931749908) (lf 950349690858405902) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329169461) (lf 846753699786588172) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87421577519247) (lf 107212987154460) (lf 9445831958406169002064) (lf 87421577519247)) (node (lf 1126004372394033306) (lf 1144026463994478620) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1826971) (lf 1153037514493132842) (lf 1826971) (lf 1826971)) (node (lf 16980599027) (lf 8781587005880947834894) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 155659) (lf 139105067245805) (lf 801722101290909716) (lf 155659)) (node (lf 204817) (lf 6442999836) (lf 204817) (lf 204817)) (node (lf 8523341879) (lf 774706003769131038) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 129757338239032) (lf 16980353237) (lf 16980353237))) (node (node (lf 84122371432583) (lf 3244301) (lf 8560136017098110894116) (lf 84122371432583)) (node (lf 1044928033423917192) (lf 5829855753602429288464) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455614661) (lf 98962489376814) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 738665109437841416) (lf 16040911047) (lf 16040911047))) (node (node (lf 43433863553039) (lf 3522881) (lf 1153014971685601322) (lf 43433863553039)) (node (lf 63225610018867) (lf 7526983234382605828120) (lf 63225610018867) (lf 63225610018867)) (node (lf 113813078204559) (lf 950340894362599432) (lf 113813078204559) (lf 113813078204559)) (node (lf 13503584176538450182222) (lf 8559928838321111941132) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7822230218758660702340) (lf 3178869) (lf 1153049056546455608) (lf 7822230218758660702340)) (node (lf 135802505322663) (lf 900814488306286620) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777875) (lf 950352990869733412) (lf 1777875) (lf 1777875)) (node (lf 9298276040563618382004) (lf 9445615748240659480588) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 7158066364012550996100) (lf 9335178535360133824700) (lf 9445579723841686962196) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 1116985077504344104) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8657559609) (lf 1144001175227203614) (lf 8657559609) (lf 8657559609)) (node (lf 876647) (lf 1153044112770859068) (lf 876647) (lf 876647))) (node (node (lf 7379454317793767399558) (lf 3195173) (lf 8781695104366632828964) (lf 7379454317793767399558)) (node (lf 33538124898317) (lf 1116971880478375952) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262138234951729288) (lf 819754094670823476) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257833) (lf 765686707202113544) (lf 15638257833) (lf 15638257833))) (node (node (lf 927828394321764490) (lf 3178833) (lf 9003056036550084984874) (lf 927828394321764490)) (node (lf 31339638579237) (lf 9297933715856727310360) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535388905489) (lf 1044957718224109576) (lf 44535388905489) (lf 44535388905489)) (node (lf 2105583) (lf 7674584201973245181964) (lf 2105583) (lf 2105583))) (node (node (lf 1253401) (lf 3441021) (lf 9445669817824467091516) (lf 1253401)) (node (lf 3825639449) (lf 139646432821276) (lf 3825639449) (lf 3825639449)) (node (lf 6510288981) (lf 1062972118612672548) (lf 6510288981) (lf 6510288981)) (node (lf 9372063017957968363702) (lf 6567779558648170446862) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 10000375941) (lf 70927023841401) (lf 6567806592340562624548) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 139648916504622) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 9150485872852442087464) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 1062977070374420584) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3309867) (lf 936839987327336486) (lf 13624270987)) (node (lf 130303739125901) (lf 79171280027664) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947140) (lf 1144014369366736950) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 1062924286098341896) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956873) (lf 3318163) (lf 9002857882564526833714) (lf 9731956873)) (node (lf 64325524299813) (lf 954846690329395224) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027399313) (lf 950363984375562252) (lf 14027399313) (lf 14027399313)) (node (lf 16443662515) (lf 7674611223571009454092) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302683) (lf 79171280199696) (lf 8707800059272789360708) (lf 1302683)) (node (lf 16845873323) (lf 918844280247222300) (lf 16845873323) (lf 16845873323)) (node (lf 1007691) (lf 116009885696042) (lf 1007691) (lf 1007691)) (node (lf 9445854497302812360920) (lf 846754799298215950) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 8707664933691781955620) (lf 11208351879)) (node (lf 57728185999399) (lf 1135019269370642508) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503794375) (lf 819749696624312364) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 8559919828922833928200) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787531) (lf 3424567) (lf 8707800042780114944038) (lf 112709673787531)) (node (lf 61026049810447) (lf 1143993478645809168) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960629901) (lf 9372081008709192351820) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429720636300764741676) (lf 8707745983091911983112) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1220629) (lf 3260777) (lf 1062952873400696888) (lf 1220629)) (node (lf 1098981675319574676) (lf 1144001175226662940) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 134705007206597) (lf 1062965520066510862) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028083) (lf 1044912086343680012) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 999903581552459926) (lf 10939121692) (lf 9445804950002544263272) (lf 999903581552459926)) (node (lf 8389107765) (lf 1135020364117164060) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 950367285460631602) (lf 2056395) (lf 2056395)) (node (lf 17114816747) (lf 9445777878926756741134) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1204357) (lf 141304224719037) (lf 9002812830075578630164) (lf 1204357)) (node (lf 319523) (lf 138549404860444) (lf 319523) (lf 319523)) (node (lf 34638307647519) (lf 86867861422110) (lf 34638307647519) (lf 34638307647519)) (node (lf 778319) (lf 1004407183125233724) (lf 778319) (lf 778319))) (node (node (lf 110512261111943) (lf 3293455) (lf 9445579732637779984420) (lf 110512261111943)) (node (lf 10994736874783114616866) (lf 9371630615761105649680) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 128106595147913) (lf 109957605818414) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 7674584199774221926408) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81605370723245044590043146) (lf 3227973) (lf 8560136020396645777450) (lf 81605370723245044590043146)) (node (lf 11289920812058490978322) (lf 9297870665461944008728) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8191291231262545068174) (lf 950357387037261832) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584176538181550126) (lf 6051198665889813790732) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3691192343) (lf 3375481) (lf 8707718990081450033212) (lf 3691192343)) (node (lf 1107986125593821334) (lf 94564442800156) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777815) (lf 116009483042852) (lf 1777815) (lf 1777815)) (node (lf 8523817079) (lf 9445669791436188024844) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 2483101701) (lf 115457138711704186634747998) (lf 9003074038853966594068) (lf 2483101701)) (node (lf 125906229469349) (lf 1135001675037114412) (lf 125906229469349) (lf 125906229469349)) (node (lf 1056829) (lf 92365419561000) (lf 1056829) (lf 1056829)) (node (lf 106994141370981130044981282) (lf 1153037515835310142) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1812045835) (lf 3326245) (lf 9003074047650059616292) (lf 1812045835)) (node (lf 59927477723173) (lf 9150296708473952649232) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893214411) (lf 9298077846437966217268) (lf 13893214411) (lf 13893214411)) (node (lf 16712016101) (lf 8560054936911655288840) (lf 16712016101) (lf 16712016101))) (node (node (lf 9346855575561) (lf 3342673) (lf 9445795908718429044778) (lf 9346855575561)) (node (lf 33538661834773) (lf 6715425574329711493144) (lf 33538661834773) (lf 33538661834773)) (node (lf 12396644407632502292496) (lf 1153044109281198088) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1941737) (lf 9002749775282748817420) (lf 1941737) (lf 1941737))) (node (node (lf 3825410057) (lf 3408255) (lf 9445777904215524180028) (lf 3825410057)) (node (lf 3825541145) (lf 927840484519739420) (lf 3825541145) (lf 3825541145)) (node (lf 8120967257) (lf 1099000915631702052) (lf 8120967257) (lf 8120967257)) (node (lf 66528306077753) (lf 8707601871202370748430) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221666949) (lf 8658083961) (lf 7674611236765148987428) (lf 13221666949)) (node (lf 127005875314855) (lf 100066497658934) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377215173) (lf 9150539916047970631720) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 1099008065611399276) (lf 7315726437) (lf 7315726437))) (node (node (lf 1155085) (lf 3440943) (lf 1153012772662345766) (lf 1155085)) (node (lf 12684992653) (lf 810727104206766096) (lf 12684992653) (lf 12684992653)) (node (lf 114912724082829) (lf 9371864833728054919240) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 7010609499510527197192) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697043081) (lf 3473761) (lf 9002947954557074407474) (lf 114908697043081)) (node (lf 103915996995749) (lf 756691601501437980) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728707) (lf 1004417075508805644) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 9002776796880513089548) (lf 2007157) (lf 2007157))) (node (node (lf 4093878293) (lf 774708756306296856) (lf 9445795923012080205892) (lf 4093878293)) (node (lf 16845889707) (lf 1117002666804314140) (lf 16845889707) (lf 16845889707)) (node (lf 1827037) (lf 950363986388828202) (lf 1827037) (lf 1827037)) (node (lf 1153058410315186392) (lf 7674692289463813898254) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 846766893926121508) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 116559172075604) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503777927) (lf 7600977387255553949740) (lf 15503777927) (lf 15503777927)) (node (lf 15906676901) (lf 7674485120582419595272) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552868493) (lf 3211577) (lf 8781713119864653971494) (lf 112711552868493)) (node (lf 61027123585039) (lf 774702701744455704) (lf 61027123585039) (lf 61027123585039)) (node (lf 8707854109071898132620) (lf 1144027563506270286) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484325) (lf 9002947931467330224136) (lf 16980484325) (lf 16980484325))) (node (node (lf 46732801187861) (lf 3195245) (lf 936853181466918968) (lf 46732801187861)) (node (lf 34638441930803) (lf 819747494782369820) (lf 34638441930803) (lf 34638441930803)) (node (lf 9003002018649834406084) (lf 950350790772703252) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576181) (lf 7010609501709550452748) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2080612377) (lf 100060054863900) (lf 2080612377) (lf 2080612377)) (node (lf 33538661785629) (lf 136347495694364) (lf 33538661785629) (lf 33538661785629)) (node (lf 1810525) (lf 1062972119552196658) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 6567779561946705330196) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204359) (lf 139104664527069) (lf 936830091722686484) (lf 1204359)) (node (lf 1368227) (lf 86867861331998) (lf 1368227) (lf 1368227)) (node (lf 12819292319) (lf 9371765731446508404766) (lf 12819292319) (lf 12819292319)) (node (lf 2089183) (lf 1062965523153518652) (lf 2089183) (lf 2089183))) (node (node (lf 92919001391241) (lf 3277077) (lf 7674728330355460833316) (lf 92919001391241)) (node (lf 11611234443) (lf 79167924437008) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 116554675683374) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196222757368004680) (lf 747672308692598792) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 87420906365063) (lf 3424585) (lf 8707718980185845383210) (lf 87420906365063)) (node (lf 12148170899) (lf 7527028270378879615000) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 74773166489608) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 9002677717688710758412) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268893319) (lf 3473785) (lf 8560172059089269456956) (lf 10268893319)) (node (lf 31339772813337) (lf 98959536537628) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827015) (lf 950363985986175012) (lf 1827015) (lf 1827015)) (node (lf 17114800375) (lf 9445777877827245113356) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 4630618117) (lf 115457101795695841518534718) (lf 6567788577942053109796) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 107214597963822) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 810740298346299432) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 1062965523690389572) (lf 1876163) (lf 1876163))) (node (node (lf 2885902347) (lf 3260711) (lf 765703199876530214) (lf 2885902347)) (node (lf 11611234469) (lf 7600815242275805528080) (lf 11611234469) (lf 11611234469)) (node (lf 13893197963) (lf 1135006070466150452) (lf 13893197963) (lf 13893197963)) (node (lf 128108474212521) (lf 6936777487219280986120) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44531361898505) (lf 3473749) (lf 882803388063350834) (lf 44531361898505)) (node (lf 64324987412501) (lf 7379517368183718068248) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448525) (lf 950350790235832332) (lf 14027448525) (lf 14027448525)) (node (lf 1908945) (lf 7674593209172499939340) (lf 1908945) (lf 1908945))) (node (node (lf 972861642219094152) (lf 3539327) (lf 9445804925813288452156) (lf 972861642219094152)) (node (lf 12819341491) (lf 1144013269854748700) (lf 12819341491) (lf 12819341491)) (node (lf 16711885013) (lf 950362886608748582) (lf 16711885013) (lf 16711885013)) (node (lf 113643749955258445950812216) (lf 8707610878401625505806) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1006706695) (lf 8658067553) (lf 9002776810074652622884) (lf 1006706695)) (node (lf 1035920284480454790) (lf 918844288233209928) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670172896167502018) (lf 9298275998224501112872) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 1153052360651571310) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217707533) (lf 3162419) (lf 8560136018197622521894) (lf 42334217707533)) (node (lf 130303739076749) (lf 900799096754339856) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 1144024264971386952) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846250155) (lf 8707709954294892953608) (lf 16846250155) (lf 16846250155))) (node (node (lf 1204243) (lf 3195235) (lf 9445777898717966041138) (lf 1204243)) (node (lf 134702322573477) (lf 819741997224149020) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 1062972117002059788) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 8560090967907697573900) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85837127663780156267462668) (lf 89620398997528) (lf 9445777915210640457808) (lf 85837127663780156267462668)) (node (lf 1126004373065187498) (lf 954875276826345500) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810587) (lf 1062965521945559082) (lf 1810587) (lf 1810587)) (node (lf 8389615731) (lf 9445579720543152078862) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 1044925280483213348) (lf 40134926016521)) (node (lf 92919941079177) (lf 138549404860512) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 927836087681400876) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 666607515399782408) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 3277117) (lf 8707664936990316838954) (lf 7527046280383705464964)) (node (lf 91277957943849737030778894) (lf 900803493189877784) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028331806735) (lf 1144030862041153620) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906480301) (lf 9003074032256896827400) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516071190675) (lf 3342701) (lf 1062957271447273528) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 954855485616750620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 1004407180440879124) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641205973) (lf 8707709956493916209164) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 6509813785) (lf 112155286593564) (lf 6509813785) (lf 6509813785)) (node (lf 12685058221) (lf 1144050653250650140) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 116011093688376) (lf 6510321693) (lf 6510321693)) (node (lf 68727329366077) (lf 8707601874500905631764) (lf 68727329366077) (lf 68727329366077)))))) (node (node (node (node (node (lf 155653) (lf 114852675792886373586534460) (lf 765693304271880212) (lf 155653)) (node (lf 237585) (lf 116561319460892) (lf 237585) (lf 237585)) (node (lf 1564735) (lf 756691605259616286) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 127557509644344) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760605869319544422404) (lf 3326217) (lf 7010609514903689986084) (lf 79791760605869319544422404)) (node (lf 15637749925) (lf 1144050657881211000) (lf 15637749925) (lf 15637749925)) (node (lf 99135164195684672269221896) (lf 9298276000423524368428) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 6125057697579801018376) (lf 16577798375) (lf 16577798375))) (node (node (lf 25839664226315) (lf 3440961) (lf 1044928579018096682) (lf 25839664226315)) (node (lf 11544101008) (lf 1116976278524887064) (lf 11544101008) (lf 11544101008)) (node (lf 100949364644899552838074382) (lf 9372081032898448162936) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438324271) (lf 6272532573176966791180) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 810731505810817156) (lf 3309935) (lf 1098992666072973368) (lf 810731505810817156)) (node (lf 100617327796375) (lf 94561087356956) (lf 100617327796375) (lf 100617327796375)) (node (lf 581655) (lf 1098994317488193556) (lf 581655) (lf 581655)) (node (lf 139104664330421) (lf 9445588726642895208460) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1597579) (lf 9445872513900345131196) (lf 8560136008302017871892) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 927833893154439208) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228358201) (lf 954849988864278558) (lf 4228358201) (lf 4228358201)) (node (lf 843877) (lf 1153024867290472508) (lf 843877) (lf 843877))) (node (node (lf 7379382255801213173892) (lf 3522845) (lf 9002947946860493013028) (lf 7379382255801213173892)) (node (lf 33538124898341) (lf 927820693310242832) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769540) (lf 1144050653250650158) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282196222757233557544) (lf 8707610875103090622472) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 711647915559436422) (lf 3457359) (lf 8707800044979138199594) (lf 711647915559436422)) (node (lf 8929043885775664726162) (lf 6641602569237720039448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523123217) (lf 950373879711924232) (lf 44535523123217) (lf 44535523123217)) (node (lf 17248936169) (lf 738667308461096972) (lf 17248936169) (lf 17248936169))) (node (node (lf 12282224791) (lf 3375485) (lf 8707800054874742849596) (lf 12282224791)) (node (lf 31339772715033) (lf 6442827804) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023575) (lf 1044951123033391140) (lf 2023575) (lf 2023575)) (node (lf 17114783975) (lf 9445831921022773657612) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10000343173) (lf 9445881518900173848766) (lf 8560036937906308562980) (lf 10000343173)) (node (lf 30239724216359) (lf 136350381572142) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 7527172394363048755240) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 1062972121565462608) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3195179) (lf 9002812839971183280166) (lf 13624254603)) (node (lf 95119232770189) (lf 9371720687753653223440) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 9298077847537477845046) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150634525732254580904) (lf 882780298319167496) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5435957257) (lf 3490135) (lf 7674692309255023198258) (lf 5435957257)) (node (lf 64325255864357) (lf 900803494800850968) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027432137) (lf 122604942196748) (lf 14027432137) (lf 14027432137)) (node (lf 8255332403) (lf 765688906225369100) (lf 8255332403) (lf 8255332403))) (node (node (lf 10404098780955983101962) (lf 878288798419763216) (lf 9445669818923978719294) (lf 10404098780955983101962)) (node (lf 12685041819) (lf 1116992771199516700) (lf 12685041819) (lf 12685041819)) (node (lf 761931) (lf 1153037514224697382) (lf 761931) (lf 761931)) (node (lf 141303956283625) (lf 9445498655749859262478) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 11208302727) (lf 17249050873) (lf 7231925407792333471780) (lf 11208302727)) (node (lf 22542605918217) (lf 927853686511222860) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 810742497369554988) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 6936606350433440595976) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017453136398098442) (lf 3506485) (lf 9445588740936546369574) (lf 81000834017453136398098442)) (node (lf 61026049810471) (lf 954842292282884112) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629957) (lf 1117004865827766348) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 7674701293364533772296) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10403094675) (lf 3178857) (lf 882808885621522488) (lf 10403094675)) (node (lf 134702322458773) (lf 86867861291036) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 1004392886386851854) (lf 134704738771141) (lf 134704738771141)) (node (lf 112434676557187077582389300) (lf 855760899175546892) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 105014032031887) (lf 92369915805724) (lf 8781713156148537688168) (lf 105014032031887)) (node (lf 1548349) (lf 954876376337989660) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 1153044111562899498) (lf 1728715) (lf 1728715)) (node (lf 16980599019) (lf 9445669792535699652622) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139105067245757) (lf 6936777493816350752788) (lf 77978150488493595035746308)) (node (lf 794649) (lf 13087014940) (lf 794649) (lf 794649)) (node (lf 4228243487) (lf 9371720695450234617886) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 130856849883192) (lf 16980353229) (lf 16980353229))) (node (node (lf 110510650499207) (lf 3293453) (lf 8707709969688055742500) (lf 110510650499207)) (node (lf 1400875) (lf 684626314640162832) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 100062001020974) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 6936714436824497684488) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863667727) (lf 3547567) (lf 7010609518202224869418) (lf 43433863667727)) (node (lf 11289650596080848748562) (lf 7822131139562495524888) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 131405532717199) (lf 950349690455752712) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503584176538450182190) (lf 8707502790911056789516) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 954862087049461892) (lf 3195253) (lf 1099008059235991608) (lf 954862087049461892)) (node (lf 855784546461073558) (lf 918828887084204060) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827033) (lf 1004396186398179364) (lf 1827033) (lf 1827033)) (node (lf 9150688575524852891828) (lf 8560226075896518934540) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 1089541) (lf 9445872510601273245884) (lf 9445588731040941719572) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 918828892922937388) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1056831) (lf 7527046293573482151976) (lf 1056831) (lf 1056831)) (node (lf 942183) (lf 1004417078864248894) (lf 942183) (lf 942183))) (node (node (lf 7379454317793767399556) (lf 3227941) (lf 9003056033251550101540) (lf 7379454317793767399556)) (node (lf 59927477723179) (lf 1134986279256293392) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443769480) (lf 9150404814656219037748) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915977) (lf 6936741458422261956616) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927828394321764486) (lf 3211601) (lf 9445777894319919530026) (lf 927828394321764486)) (node (lf 31339638579221) (lf 9371720692151699734552) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395921) (lf 1062965519663857672) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958097) (lf 8560027917512914272268) (lf 1958097) (lf 1958097))) (node (node (lf 1677893641) (lf 3506557) (lf 8707908141265799938108) (lf 1677893641)) (node (lf 8120639541) (lf 819754091852234780) (lf 8120639541) (lf 8120639541)) (node (lf 5973385289) (lf 1071972720797663268) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 738668407972724750) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074117765) (lf 70927023841377) (lf 765702100364902436) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 98966986031156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747322053) (lf 9371846801737359360040) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 1099005866588143720) (lf 1990819) (lf 1990819))) (node (node (lf 11476885643) (lf 3326251) (lf 1044926379994841126) (lf 11476885643)) (node (lf 12684992677) (lf 1116971880478523408) (lf 12684992677) (lf 12684992677)) (node (lf 100344237589254090412032012) (lf 9298276005921082507318) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 1071931485487300616) (lf 7449960491) (lf 7449960491))) (node (node (lf 114908697059465) (lf 3375457) (lf 9445579740334361378866) (lf 114908697059465)) (node (lf 64325524299797) (lf 1116976278525444120) (lf 64325524299797) (lf 64325524299797)) (node (lf 941365585509941392) (lf 1004407179904008204) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577880243) (lf 8560054939110678544396) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269907) (lf 107212048171024) (lf 9445669822222513602628) (lf 1269907)) (node (lf 12819259563) (lf 927851479636181020) (lf 12819259563) (lf 12819259563)) (node (lf 614427) (lf 122606955462698) (lf 614427) (lf 614427)) (node (lf 1153058410315284712) (lf 1152999578522812430) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 13355835527) (lf 3195139) (lf 8781451909986754379812) (lf 13355835527)) (node (lf 57727112241161) (lf 1144026468625399884) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512007) (lf 7527172396562072010796) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 9445363544462503018504) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835723) (lf 3506487) (lf 9445669805729839185958) (lf 112711552835723)) (node (lf 34637770711055) (lf 9298275985030361579536) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132676) (lf 954876377143345230) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824868412175078228012) (lf 8560226073697495678984) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 46732801122323) (lf 3309929) (lf 1071960072789655608) (lf 46732801122323)) (node (lf 9002857884217955877012) (lf 774711497837576220) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 1062972117136277518) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641320661) (lf 1062926485121597452) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 999903581552459918) (lf 13086605340) (lf 9445804952201567518828) (lf 999903581552459918)) (node (lf 4094009373) (lf 116554675683356) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 1044951123972915250) (lf 1663131) (lf 1663131)) (node (lf 2089211) (lf 9445795893325266255886) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1335429) (lf 141304224653533) (lf 9445534687845413175316) (lf 1335429)) (node (lf 352291) (lf 138551552344092) (lf 352291) (lf 352291)) (node (lf 69823216672815) (lf 1144001175226794014) (lf 69823216672815) (lf 69823216672815)) (node (lf 1040479) (lf 950367286131720252) (lf 1040479) (lf 1040479))) (node (node (lf 84122371432581) (lf 3326223) (lf 8560145024297365651492) (lf 84122371432581)) (node (lf 90068884478223274941366282) (lf 711647907975233552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311039013061) (lf 927853678659469358) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908841) (lf 8560027915313891016712) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723245044590043142) (lf 3293509) (lf 8707709972986590625834) (lf 81605370723245044590043142)) (node (lf 12282405043) (lf 6641584554839210524696) (lf 12282405043) (lf 12282405043)) (node (lf 8781650092566125297806) (lf 1004400582565707784) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718443) (lf 6567707499954620760076) (lf 17114718443) (lf 17114718443))) (node (node (lf 3691241495) (lf 3408249) (lf 8781505966376422457404) (lf 3691241495)) (node (lf 1107989974220062870) (lf 1116987273641295900) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728711) (lf 122606552809508) (lf 1728711) (lf 1728711)) (node (lf 8121147447) (lf 8707908114877520871436) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630585349) (lf 115457138711704186634616894) (lf 9445795896623801139220) (lf 4630585349)) (node (lf 99517413499013) (lf 1135014320024813612) (lf 99517413499013) (lf 99517413499013)) (node (lf 1056825) (lf 1116985074618056744) (lf 1056825) (lf 1056825)) (node (lf 1892581) (lf 1153044112905076798) (lf 1892581) (lf 1892581))) (node (node (lf 2885787659) (lf 3162407) (lf 9445795905419894161444) (lf 2885787659)) (node (lf 59926403915789) (lf 756683905322778640) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 927840485727911988) (lf 15772262603) (lf 15772262603)) (node (lf 15638241481) (lf 8707628889501600137224) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140973581) (lf 3375445) (lf 9445804915917683802154) (lf 1140973581)) (node (lf 64325524299827) (lf 7379508360984463310872) (lf 64325524299827) (lf 64325524299827)) (node (lf 12396644407632502259728) (lf 950340894631034892) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105581) (lf 9445471633052583362572) (lf 2105581) (lf 2105581))) (node (node (lf 84122774184073) (lf 3441023) (lf 8781713131959281877052) (lf 84122774184073)) (node (lf 8120639529) (lf 98962489376796) (lf 8120639529) (lf 8120639529)) (node (lf 6510288921) (lf 1153037514090479652) (lf 6510288921) (lf 6510288921)) (node (lf 70926621024313) (lf 8781388847497343172622) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 13221798021) (lf 8658083937) (lf 8560054952304818077732) (lf 13221798021)) (node (lf 127005875298439) (lf 107214598307894) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111478853765) (lf 1116985074618466344) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 1099008066416705644) (lf 7852597349) (lf 7852597349))) (node (node (lf 42332338626571) (lf 3457327) (lf 7010609516003201613862) (lf 42332338626571)) (node (lf 15906349229) (lf 819734303461523472) (lf 15906349229) (lf 15906349229)) (node (lf 130305886871749) (lf 927851480844189768) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 7231970428395444469768) (lf 16846282987) (lf 16846282987))) (node (node (lf 14026940557) (lf 3490145) (lf 9445669812326908952626) (lf 14026940557)) (node (lf 103915996995733) (lf 774706000279355420) (lf 103915996995733) (lf 103915996995733)) (node (lf 1990867) (lf 1044951121422778380) (lf 1990867) (lf 1990867)) (node (lf 68727597867123) (lf 9445498654650347634700) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 4093878285) (lf 107212584632344) (lf 9445804930211334963268) (lf 4093878285)) (node (lf 12013887643) (lf 1135017065582231580) (lf 12013887643) (lf 12013887643)) (node (lf 1810643) (lf 950367284923760682) (lf 1810643) (lf 1810643)) (node (lf 1153058410180968664) (lf 8560136005003482988558) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 1122313) (lf 3285391) (lf 855774093315080228) (lf 1122313)) (node (lf 57728185999369) (lf 116561319559252) (lf 57728185999369) (lf 57728185999369)) (node (lf 8486430125394151096454) (lf 918828888426643500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 8781289765007005958152) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835717) (lf 3277113) (lf 9445795906519405789222) (lf 112711552835717)) (node (lf 11142112669538808283150) (lf 83565970948120) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854107422429315212) (lf 9298276019115222040654) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 9445669789237164769288) (lf 15906676941) (lf 15906676941))) (node (node (lf 83417800140907063963435012) (lf 3244397) (lf 1153025966801928248) (lf 83417800140907063963435012)) (node (lf 31339772796967) (lf 900812289282998300) (lf 31339772796967) (lf 31339772796967)) (node (lf 8117540287063797563540) (lf 950352989795991572) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104933028069) (lf 7231970430594467725324) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 253981) (lf 107214597963804) (lf 253981) (lf 253981)) (node (lf 68723570810909) (lf 138546787385372) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321749) (lf 1098994319501459506) (lf 6510321749) (lf 6510321749)) (node (lf 70926889558125) (lf 738671706507608084) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 1335431) (lf 139104664527037) (lf 1062930883168108564) (lf 1335431)) (node (lf 1400995) (lf 89620801650718) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 7600959365160463040542) (lf 17114325175) (lf 17114325175)) (node (lf 1826975) (lf 1062972120223285308) (lf 1826975) (lf 1826975))) (node (node (lf 110511187435657) (lf 3293467) (lf 8560172045895129923620) (lf 110511187435657)) (node (lf 15772000427) (lf 810727101253779472) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 136347495694382) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282196222757368004648) (lf 6936723444023752441864) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 113809185431687) (lf 3457353) (lf 7674728333653995716650) (lf 113809185431687)) (node (lf 16308936883) (lf 7822176175558769311768) (lf 16308936883) (lf 16308936883)) (node (lf 44535523156041) (lf 122604673761288) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718415) (lf 9445399575458545303564) (lf 17114718415) (lf 17114718415))) (node (node (lf 12282175639) (lf 3506553) (lf 8707746011679214305340) (lf 12282175639)) (node (lf 66524279136309) (lf 100059182383132) (lf 66524279136309) (lf 66524279136309)) (node (lf 2023647) (lf 1004407181514620964) (lf 2023647) (lf 2023647)) (node (lf 16712130791) (lf 8781713105571002810380) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483200005) (lf 140204310388927) (lf 747687701855387684) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 109964249595950) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 9150395800859894513704) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 1098994320709419076) (lf 1925351) (lf 1925351))) (node (node (lf 5033517067) (lf 3309863) (lf 6936741474914936373286) (lf 5033517067)) (node (lf 12684992683) (lf 756683908678221840) (lf 12684992683) (lf 12684992683)) (node (lf 8634004080183119200394) (lf 1144013269855109172) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712016073) (lf 7674647250169005228040) (lf 16712016073) (lf 16712016073))) (node (node (lf 5435957263) (lf 3490133) (lf 936846584397103154) (lf 5435957263)) (node (lf 33538930286629) (lf 7527091320773662916632) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858316945) (lf 950352989259120652) (lf 114912858316945) (lf 114912858316945)) (node (lf 2105553) (lf 8560036924712169029644) (lf 2105553) (lf 2105553))) (node (node (lf 118757524684948) (lf 878285499884830736) (lf 9445831947411052724284) (lf 118757524684948)) (node (lf 12819341483) (lf 900819985864507420) (lf 12819341483) (lf 12819341483)) (node (lf 14564368537) (lf 1004406082137194534) (lf 14564368537) (lf 14564368537)) (node (lf 113643749955258445145505848) (lf 9445480641351349747726) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 2617319431) (lf 8658034785) (lf 9445498667844487168036) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 927851487487967304) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7822338331541218279556) (lf 9372080988917983051816) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 1153055659186454644) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217805837) (lf 3195187) (lf 8707709970787567370278) (lf 42334217805837)) (node (lf 130304812884109) (lf 9371846788543219826704) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323589) (lf 9298276015816687157320) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 8781496930589865377800) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422724115) (lf 3228003) (lf 9003074055346641010738) (lf 3422724115)) (node (lf 134702322573461) (lf 900806791724777500) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 1098994316951322636) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867061) (lf 8707664920497642422284) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1302559) (lf 107212585041944) (lf 8781713142954398154832) (lf 1302559)) (node (lf 1126004373065187482) (lf 112156629106716) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1827027) (lf 1062972119015325738) (lf 1827027) (lf 1827027)) (node (lf 8389615723) (lf 7674728318260832927758) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 40134926082057) (lf 3178761) (lf 1062939679261130788) (lf 40134926082057)) (node (lf 11342766217) (lf 138551552344160) (lf 11342766217) (lf 11342766217)) (node (lf 44535120437257) (lf 954857685445673004) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 6936642379230459625480) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891648401546) (lf 3326269) (lf 9002812842170206535722) (lf 918828891648401546)) (node (lf 11611218065) (lf 918817891967795224) (lf 11611218065) (lf 11611218065)) (node (lf 100949364644900102929465414) (lf 9372062998708729348180) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590573) (lf 9445795890026731372552) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108257235091) (lf 3162479) (lf 1098986069003108408) (lf 117108257235091)) (node (lf 93696104730989123407757334) (lf 92365419511836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729159) (lf 950367283447365652) (lf 729159) (lf 729159)) (node (lf 136905641205941) (lf 8781496932788888633356) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 253969) (lf 112163272884252) (lf 253969) (lf 253969)) (node (lf 16980091061) (lf 1144052852273938460) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 122608163455032) (lf 6241820749) (lf 6241820749)) (node (lf 68726792364093) (lf 9002749779680795328532) (lf 68726792364093) (lf 68726792364093)))))) (node (node (node (node (node (lf 90119) (lf 141304224768245) (lf 9002776801278559600660) (lf 90119)) (node (lf 6509797393) (lf 6442737692) (lf 6509797393) (lf 6509797393)) (node (lf 4228309039) (lf 9150341752166807830558) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 127558314950712) (lf 8389369885) (lf 8389369885))) (node (node (lf 79791760605869320014209030) (lf 3178765) (lf 7231970443788607258660) (lf 79791760605869320014209030)) (node (lf 128104447385737) (lf 1144052856904466556) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877768) (lf 9372062976718496792620) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 6272631650169745866760) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603766799) (lf 3473729) (lf 1062942977796014122) (lf 25840603766799)) (node (lf 1466419) (lf 1134990677302804504) (lf 1466419) (lf 1466419)) (node (lf 114912858300559) (lf 950336496316022792) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438291503) (lf 6936615359831718608908) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954846693886673028) (lf 3342703) (lf 1153035862406725688) (lf 954846693886673028)) (node (lf 135801968418983) (lf 810742494416699420) (lf 135801968418983) (lf 135801968418983)) (node (lf 974871) (lf 1153037513016737812) (lf 974871) (lf 974871)) (node (lf 9298276040563618513108) (lf 7674728317161321299980) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1335443) (lf 9445872513900345000124) (lf 8707709960891962720276) (lf 1335443)) (node (lf 88255274414894044227608610) (lf 92369916264488) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 516157) (lf 1116979577060327454) (lf 516157) (lf 516157)) (node (lf 876645) (lf 1153037515701092412) (lf 876645) (lf 876645))) (node (node (lf 7379454313395251101828) (lf 3359007) (lf 9445669804630327558180) (lf 7379454313395251101828)) (node (lf 24741897609229) (lf 954842291477118992) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 1144052852273938478) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16712016103) (lf 9002758780282980319240) (lf 16712016103) (lf 16712016103))) (node (node (lf 7600770206283894702214) (lf 3490127) (lf 9445669807928862441514) (lf 7600770206283894702214)) (node (lf 1482805) (lf 7527046284777389129752) (lf 1482805) (lf 1482805)) (node (lf 53331750412305) (lf 1004417075240370184) (lf 53331750412305) (lf 53331750412305)) (node (lf 1958121) (lf 6936714439023520940044) (lf 1958121) (lf 1958121))) (node (node (lf 12282159239) (lf 3391869) (lf 8781587031169715273788) (lf 12282159239)) (node (lf 66524279136297) (lf 136347495284764) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002143725928598) (lf 1044957720103157796) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783927) (lf 6125057700878335901710) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074084997) (lf 9408965512754617893054) (lf 8707610890496253411364) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 138549404860462) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 7600959370658021179432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 1153037517043269712) (lf 1925315) (lf 1925315))) (node (node (lf 10403045515) (lf 3244331) (lf 846767993437749286) (lf 10403045515)) (node (lf 130303739125925) (lf 819734300642885648) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 927841585239539766) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 936823494652919816) (lf 1925227) (lf 1925227))) (node (node (lf 79724190736521) (lf 3359067) (lf 8707709977384637136946) (lf 79724190736521)) (node (lf 64325255864341) (lf 918817893310365720) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912724066449) (lf 950362884863918092) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577896691) (lf 6936741460621285212172) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671579283) (lf 79171279937552) (lf 9445795919713545322558) (lf 10671579283)) (node (lf 16845873331) (lf 1135007169977434140) (lf 16845873331) (lf 16845873331)) (node (lf 1007709) (lf 1153044111294464038) (lf 1007709) (lf 1007709)) (node (lf 141303956283609) (lf 6936777490517815869454) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 13355786375) (lf 141304291885304) (lf 7674647265562168016932) (lf 13355786375)) (node (lf 57727112241189) (lf 112161125564492) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302198343) (lf 9297969755648862617644) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 7231754255613330292744) (lf 15906709733) (lf 15906709733))) (node (node (lf 81000834017453136196747268) (lf 3522869) (lf 9445615762534310641702) (lf 81000834017453136196747268)) (node (lf 34637770743823) (lf 1116971880478933008) (lf 34637770743823) (lf 34637770743823)) (node (lf 121509793800333) (lf 1135019264605683788) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429788191944845590604) (lf 8560145008904202862600) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12013707411) (lf 3211625) (lf 936852081955274808) (lf 12013707411)) (node (lf 846776247694688404) (lf 1116979577059786780) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 119311307415701) (lf 950352989393338382) (lf 119311307415701) (lf 119311307415701)) (node (lf 112434528969722038816768052) (lf 882782497342423052) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 105014031999119) (lf 94568939094044) (lf 9003074085033454960744) (lf 105014031999119)) (node (lf 4094074925) (lf 113256140750876) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 950362887414054962) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 8707908115977032499214) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1106053) (lf 139105067180221) (lf 7674647256766074994708) (lf 1106053)) (node (lf 794641) (lf 136350381572124) (lf 794641) (lf 794641)) (node (lf 8523341871) (lf 819741997224280094) (lf 8523341871) (lf 8523341871)) (node (lf 138553297895628) (lf 134154579509304) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 92919001325703) (lf 3326221) (lf 8781496945983028166692) (lf 92919001325703)) (node (lf 25841543503883) (lf 9150269686876188377104) (lf 25841543503883) (lf 25841543503883)) (node (lf 110514274869385) (lf 1144014369366392878) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 7010501413119470108680) (lf 16577781927) (lf 16577781927))) (node (node (lf 81604190059559036492267526) (lf 3178821) (lf 7231970447087142141994) (lf 81604190059559036492267526)) (node (lf 11289920813158069854242) (lf 711652310450946072) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 131405532684431) (lf 1004392885984198664) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503516619794991923246) (lf 8781289767206029213708) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 954862087250813060) (lf 3277173) (lf 1153051255569743928) (lf 954862087250813060)) (node (lf 1107989974220161190) (lf 927836086473162780) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777863) (lf 950357388916310052) (lf 1777863) (lf 1777863)) (node (lf 9298262528114529304756) (lf 8707800028486463782924) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 872488965) (lf 2089087) (lf 9445669795834234535956) (lf 872488965)) (node (lf 99517413531813) (lf 94568939520044) (lf 99517413531813) (lf 99517413531813)) (node (lf 499769) (lf 774711501327269928) (lf 499769) (lf 499769)) (node (lf 942187) (lf 1062972120357503038) (lf 942187) (lf 942187))) (node (node (lf 1138699) (lf 3260709) (lf 9445777891021384646692) (lf 1138699)) (node (lf 59926403964941) (lf 1143993478645252112) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443753096) (lf 9150485879449511854132) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915945) (lf 7231889363602151653384) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 927828394254614662) (lf 3244369) (lf 8781713122063677227050) (lf 927828394254614662)) (node (lf 64325255864371) (lf 819738698689396760) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750363153) (lf 1062972116733624328) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248919785) (lf 8707601870102859120652) (lf 17248919785) (lf 17248919785))) (node (node (lf 3825410069) (lf 3359103) (lf 8781695117560772362300) (lf 3825410069)) (node (lf 66524279119913) (lf 900818886352863260) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901717) (lf 1071979317867429924) (lf 8120901717) (lf 8120901717)) (node (lf 70926621122665) (lf 6936714440123032567822) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 13221601413) (lf 8658083965) (lf 6936741473815424745508) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 107214464090164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840344261) (lf 9150503887250951602216) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 1153049062116687976) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624500363) (lf 3457325) (lf 1062940778772758566) (lf 13624500363)) (node (lf 11611185293) (lf 1134986279256440848) (lf 11611185293) (lf 11611185293)) (node (lf 100344827939109294114947084) (lf 918844281589432392) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 1098953083654176776) (lf 16846266603) (lf 16846266603))) (node (node (lf 14026940559) (lf 3408225) (lf 8707746006181656166450) (lf 14026940559)) (node (lf 64324987297813) (lf 1134990677303361560) (lf 64324987297813) (lf 64324987297813)) (node (lf 696403) (lf 950367282910494732) (lf 696403) (lf 696403)) (node (lf 16846315699) (lf 8707628891700623392780) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269899) (lf 89620398440472) (lf 8707908145663846449220) (lf 1269899)) (node (lf 12819259547) (lf 954873077803057180) (lf 12819259547) (lf 12819259547)) (node (lf 1007643) (lf 950362886877184042) (lf 1007643) (lf 1007643)) (node (lf 1153058410315284696) (lf 7010609502809062080526) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 9002812838871671652388) (lf 11208417415)) (node (lf 31338833158153) (lf 113260637192270) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503843527) (lf 7600959372857044434988) (lf 15503843527) (lf 15503843527)) (node (lf 16443613413) (lf 639585917635510280) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743109) (lf 3522871) (lf 8707908129171172032550) (lf 95117487743109)) (node (lf 61027123585063) (lf 711652306021744664) (lf 61027123585063) (lf 61027123585063)) (node (lf 8117504253868195217548) (lf 1117005965339394126) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484331) (lf 8707800026287440527368) (lf 16980484331) (lf 16980484331))) (node (node (lf 29139004497941) (lf 3342697) (lf 1098981670956531768) (lf 29139004497941)) (node (lf 1098981675319459988) (lf 92362064068636) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 134705007206549) (lf 950349691261059092) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641320629) (lf 1098955282677432332) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 999903581552427150) (lf 98966985670684) (lf 9445831973799331790956) (lf 999903581552427150)) (node (lf 8389107757) (lf 1135023662652096540) (lf 8389107757) (lf 8389107757)) (node (lf 2056347) (lf 1044957721042681906) (lf 2056347) (lf 2056347)) (node (lf 2056435) (lf 9445804900524521013262) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1597573) (lf 141304224653501) (lf 846758097833099284) (lf 1597573)) (node (lf 417827) (lf 139648916504604) (lf 417827) (lf 417827)) (node (lf 69823216672799) (lf 810734800788160542) (lf 69823216672799) (lf 69823216672799)) (node (lf 778271) (lf 950373883201585212) (lf 778271) (lf 778271))) (node (node (lf 92919001325701) (lf 3178773) (lf 8707718976887310499876) (lf 92919001325701)) (node (lf 10994736873683535806474) (lf 756683904920027152) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107132035269) (lf 112156629106734) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500754985) (lf 8707601867903835865096) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 87420906365067) (lf 3342661) (lf 8781496949281563050026) (lf 87420906365067)) (node (lf 100617462112403) (lf 6715371531134182948888) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092566125265038) (lf 74772361183240) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 666609714423037964) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268893331) (lf 3424633) (lf 9445588753031174275132) (lf 10268893331)) (node (lf 3825655861) (lf 1135001672419213340) (lf 3825655861) (lf 3825655861)) (node (lf 2023635) (lf 950362886474530852) (lf 2023635) (lf 2023635)) (node (lf 8523800631) (lf 8781695091172493295628) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1409392645) (lf 115457138711704186097745982) (lf 9445831925420820168724) (lf 1409392645)) (node (lf 125906229502117) (lf 1144008874291871788) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441222253663977528) (lf 1134999473395974184) (lf 1441222253663977528) (lf 1441222253663977528)) (node (lf 1925349) (lf 950373883738456132) (lf 1925349) (lf 1925349))) (node (node (lf 5033271307) (lf 3211559) (lf 9445804912619148918820) (lf 5033271307)) (node (lf 59927477723149) (lf 7379454313390888255504) (lf 59927477723149) (lf 59927477723149)) (node (lf 13758980235) (lf 954862083492184116) (lf 13758980235) (lf 13758980235)) (node (lf 15638241449) (lf 9445498652451324379144) (lf 15638241449) (lf 15638241449))) (node (node (lf 44531361898509) (lf 3391829) (lf 9445831937515448074282) (lf 44531361898509)) (node (lf 29140480991253) (lf 810731502253277208) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396644407632368042000) (lf 950349690724188172) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1941713) (lf 747674507715854348) (lf 1941713) (lf 1941713))) (node (node (lf 119307280490633) (lf 3473791) (lf 9003074060844199149628) (lf 119307280490633)) (node (lf 8120639513) (lf 1116991671687872540) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 1153044111160246308) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445950943320) (lf 9445471634152094990350) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 7231862348606289805445) (lf 70926889590881) (lf 8707628904894762926116) (lf 7231862348606289805445)) (node (lf 819747502366670982) (lf 1135014320695902262) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 125908377247941) (lf 1134999473396383784) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 1153051261139943532) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957921293) (lf 3506479) (lf 7231970444888118886438) (lf 24740957921293)) (node (lf 15906218125) (lf 9150404794865009737744) (lf 15906218125) (lf 15906218125)) (node (lf 112713566560397) (lf 1117002666804510792) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 7674692286165279014920) (lf 16040943819) (lf 16040943819))) (node (node (lf 14026940553) (lf 3514795) (lf 8707908135768241799218) (lf 14026940553)) (node (lf 134702859460787) (lf 86864505847836) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728659) (lf 1044957718492545036) (lf 1728659) (lf 1728659)) (node (lf 66528306159701) (lf 801717703244398604) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 6241624093) (lf 878301993096364056) (lf 9445831951809099235396) (lf 6241624093)) (node (lf 16845791403) (lf 1144024264971190300) (lf 16845791403) (lf 16845791403)) (node (lf 1810635) (lf 950373881993625642) (lf 1810635) (lf 1810635)) (node (lf 2056315) (lf 8707709957593427836942) (lf 2056315) (lf 2056315)))) (node (node (node (lf 22541666230281) (lf 3293443) (lf 882795691481956388) (lf 22541666230281)) (node (lf 10920940896786378440712) (lf 136350381572192) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1646665) (lf 9150503889449974857772) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 9445372551661757775880) (lf 16443547813) (lf 16443547813))) (node (node (lf 774698310208405636) (lf 3178813) (lf 9445831935316424818726) (lf 774698310208405636)) (node (lf 11142328850567594852366) (lf 810731499300290584) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854109071898083468) (lf 1117009263874277460) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 8707908112678497615880) (lf 16980484301) (lf 16980484301))) (node (node (lf 83418980840614172431630340) (lf 3260781) (lf 936856480001851448) (lf 83418980840614172431630340)) (node (lf 34638441930791) (lf 918826688060915740) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406036) (lf 116008409301012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104933028053) (lf 7674692288364302270476) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6509813789) (lf 109962102112284) (lf 6509813789) (lf 6509813789)) (node (lf 68723570745373) (lf 139646433230876) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510321741) (lf 1153037515030003762) (lf 6510321741) (lf 6510321741)) (node (lf 70926889558077) (lf 6936714443421567451156) (lf 70926889558077) (lf 70926889558077))))) (node (node (node (node (lf 1597575) (lf 139104664395965) (lf 1098959680723943444) (lf 1597575)) (node (lf 1466531) (lf 86867861594142) (lf 1466531) (lf 1466531)) (node (lf 17114325151) (lf 900806793335734302) (lf 17114325151) (lf 17114325151)) (node (lf 6510321745) (lf 1071979319478042684) (lf 6510321745) (lf 6510321745))) (node (node (lf 110512261177481) (lf 3375389) (lf 9445615761434799013924) (lf 110512261177481)) (node (lf 15771984011) (lf 819734300642738192) (lf 15771984011) (lf 15771984011)) (node (lf 128106595131529) (lf 138546787385390) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282128667113555558440) (lf 7010510420318724866056) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113810124972175) (lf 3391821) (lf 8560172049193664806954) (lf 113810124972175)) (node (lf 12282388627) (lf 756688306724732952) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412365) (lf 950362884595482632) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144045712696983758) (lf 6125057699778824273932) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671546515) (lf 3539321) (lf 8781532987974186729532) (lf 10671546515)) (node (lf 3825655849) (lf 109955994992668) (lf 3825655849) (lf 3825655849)) (node (lf 1826967) (lf 950367284521107492) (lf 1826967) (lf 1826967)) (node (lf 16712130743) (lf 9003074034455920082956) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630683653) (lf 9445881521099734106334) (lf 6936723459416915230756) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 112163272884270) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630403) (lf 9297969753449839362088) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 1153037516237963332) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3326247) (lf 8707628905994274553894) (lf 9597722763)) (node (lf 11611234445) (lf 9297915697060171284496) (lf 11611234445) (lf 11611234445)) (node (lf 1679437) (lf 9372062981116543303732) (lf 1679437) (lf 1679437)) (node (lf 16712016041) (lf 8707664918298619166728) (lf 16712016041) (lf 16712016041))) (node (node (lf 1140957193) (lf 3539285) (lf 1062947375842525234) (lf 1140957193)) (node (lf 33538930286613) (lf 819738701508034584) (lf 33538930286613) (lf 33538930286613)) (node (lf 14027448521) (lf 1004396184787566604) (lf 14027448521) (lf 14027448521)) (node (lf 1153052362330144976) (lf 8781397853597086302220) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 972861642219094152) (lf 89619861569552) (lf 7674728344649111994430) (lf 972861642219094152)) (node (lf 12819341467) (lf 918834384642424860) (lf 12819341467) (lf 12819341467)) (node (lf 16711885001) (lf 1004407181648838694) (lf 16711885001) (lf 16711885001)) (node (lf 113643749955257345633878072) (lf 765690005736996878) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 2617368583) (lf 141304359002361) (lf 801730897383931940) (lf 2617368583)) (node (lf 1035927981061849222) (lf 954873085252239432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412634141899923931268) (lf 918828887084220460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 1153055659991761012) (lf 7315693605) (lf 7315693605))) (node (node (lf 80999653353768227677749252) (lf 3227955) (lf 8781496947082539794470) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 918813495263854608) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 9372081006510169096264) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 9002857859474782650376) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1812127763) (lf 3260771) (lf 9003083062545895768114) (lf 1812127763)) (node (lf 103915996881045) (lf 918821190502694940) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762089264516544363790356) (lf 1153037512479866892) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528306045013) (lf 9002812825677532119052) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 4228112399) (lf 1135014318682636312) (lf 9445795929609149972560) (lf 4228112399)) (node (lf 1126004373065121946) (lf 1117004865827602460) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1827019) (lf 1071972721200316458) (lf 1827019) (lf 1827019)) (node (lf 8523833459) (lf 8560226076996030562318) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 79790579942186610048679940) (lf 3211529) (lf 1071946878650089508) (lf 79790579942186610048679940)) (node (lf 15637749927) (lf 139648916504672) (lf 15637749927) (lf 15637749927)) (node (lf 57729259970569) (lf 1116987273641721900) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 7674512142180183867400) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891447050372) (lf 3350935) (lf 9445534699940041080874) (lf 918828891447050372)) (node (lf 1417385) (lf 927825091356753944) (lf 1417385) (lf 1417385)) (node (lf 100948774286038799349235726) (lf 1135043453861691488) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127393965) (lf 9445804897225986129928) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516071190661) (lf 3211631) (lf 1153029265336860728) (lf 99516071190661)) (node (lf 105015642841255) (lf 1116985074618007580) (lf 105015642841255) (lf 105015642841255)) (node (lf 974937) (lf 950373880517230612) (lf 974937) (lf 974937)) (node (lf 136905641074869) (lf 9445579719443640451084) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 794655) (lf 113260637044764) (lf 794655) (lf 794655)) (node (lf 16980091053) (lf 756691601904173086) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 116011227922488) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658419772) (lf 9445471637450629873684) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))))))
set_option maxRecDepth 524288 in
private def p40038 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10f402a867908bd23d62ac855b1dd2226621e80550cf211823b4d2571d8e1ecc32a83771dca31a475e810f1cfe08644b3886f12e626343b487650ab2156c3178ee9087a015433c8463048212fc1a98ed711223bbc37682ad079a3ac2448c735245905e6750810f1cfe3b1c9268261050a3bb432a87b30cfe05e42ac855b1dd210f402a867908c211dc350896b10ea23d444841799d4249341428eed0cfe495c76387b30caa09846348ebd021e39fc10c92631dd2015433c824106a63b5c34e87b30caa084c4b2896710d621bc45a8899131a12bc3b4800100120fc40bc5263a49a0a14776867f24ae3b1c3d9865504c231a475e8213021e39fc01f869d12ca259c435886f116a22644c684af0ed200243f9817907e23b5c1a984029123224476352618b7615e2926c10f1cfe495c76392431dd2198401f855b249a3bb43d9867f04d632c4763826b0cfe084c73f84af00121a744b3886f113247fe8ff8176a49b043c73f9257248631a475e82190cda08f411d804d06a639a476b81d9249931de7348e7f03b231dc77448c39342230a926ced71cd23ba43998c779dde13dc26482b7171931a6109810f1cfe495c763815d0e860dd418888db10d6262c63492431dd219842ad87670f661ec477687391de931a6763837504261d0c0878e7f02ba0c4446d886b11e209841428eed0f6622468ff83b8821f495c10c8051021e3bbc339823d04820a14193835f06b20d947768ed71d7a3bcc32a88910fee30b639a8ef4821f014492b8ec70432043c193835f06b20d9476b8ebd1de61fec10b87430cb6224411e86350cda3bb43d98765131621ac45a88db185a3a841878c6786e20962616c21704d60dd463448918e86085c63b8ec6821f30b4734805124ae3b1c10c8241047218e4328866d0cee09e47768ef31d42319c758810f065e3af40b391f7031a06140ce85bd0381043e33f8ef30f660984926826101ee04c40a48e7301720b8c02f88a7173622e40fa88731122043a926c67f017e39cc4538cb1916a21ac4b2869c98cf495c10c91fb185a39a406182a0985b1b8402892570432034c9268eb1185a090411c8c67247619b433c867704f20adc77484f71dae13241e18ef31d8e3bb43d98cb11d423af41ba9261195130b69268eb100a2495c763832706be0d641b28ed71d7a3bcc15b87fb042e1d0c32d8c2d248631de1308279050a3a8477683750f661d944c5886b116a236c634c4af00120c42616cef31d7a034c37092571d8e086477484f7099230b411e8279050a3a8477683750f6631a463b92618f3e0e4c2c987d0985b495c76382190c6a18dc33682331dda30b41358ea124bf096c92ec0190541493605a82af18ce49341af8ed698cf034c370805124ae3b1c10c8241047218e433686790cee09e47768ee91de613243d98c671dae13dc6318c77065e3af48fb879f07761f442c9839489ef13dc2eb84f098cf1b843fd834118ce318c30684f6a4b712dc27952598b8212b292bc2cd247d4956376925381ce49464bc888d92962232927c03703b210f405a821502ba0a5c461886b110e225c0738179097e1564231524d864e1b2c10a835906ca3b1c75e8ef30cb61fec3a182971186231c43588731316237c3b283a3061d492e01d843906b20d6c73f8ef303b2156c073844b2493222c923c991122549160288e7f009a39a401680110872086431b86510ce619dc7778ef30992156c225890f10d6230c1508eb1042a1b2c05a82af052d490e10c80550cf208f2920c0b91ce602d47348149015e317e1678c09809a03da516cc5f05ca3ac436c8ef118be28b475082ef1dca0f3475e9241181231a2920c3751d8d31e64ba88ad932222b2604c41b181207d45c64a2d8db21b7462f8c79053e3bc43698eef0d8e18f4516806b04b64904772827904fe3a4c776865f0cfa1bac4b8830310d604a44be84f9081e1c2a920c3bd247f3b5c2178ec698f33bc46938e730a2a0bcc6398ee50e12043463c841f181148f632f803d045948ee91e8e7f1d8e0cfc196923aa47b014412086771d8e3bcc1a0832f24773b5c91cc3c31d792576439895d0c6548de7398ef1246b032436c82a0a4671bac918c8c3134225c2453c21500be0b8c125412d9362229a095c12b003204b2917c3b507460edc58b522d9dae3bd42188ec6a457017433f824aa453033c2f85227a44e3b443d78ecea44f1ed43d98f00a44b032c2f85223932e2664482491d93122472907c619241d488606182bf01ed353624d848d0b4d352e6a58d4d0b4d487e36d82a0a43b0f8490dc7f10fde193a90cc1c9005512be33f824c895312bc2c784a88daf10f42b8867508c51b5636b86d50be1485e2e081bea42b17040e046a5929e1a8e4d489368c4b1a9431286a2899b12c4266487b90f6249a909c183037d484630c8469096614e4289520f88d2145a906c7ed1085482e3f3882aa41312cc276492d8b8607020e1c6dd0be106e60e1859303710f6e48889a312590f661ed85ef07b1481e36586e8a40b19f4366870ea407072c0f552018b42164405084aa95672acc61381fd15cd2ace0ff820f15652c465888c2703f22d32656ccad16820e5c59c4cad87560e846564b11841a07fc58851ff9cfe06bc76351fd818203142f851fb8c9218dc0288240a3f308541748292a3ef059c19251f5842208a28f9c04b01f1) (ReplayFast.packedGroup 6 0x4b2e30686f710514b261f892a2a58f1e7c0d292c5862a0e42961c6150f2e102c41a4c2f8396187490183dd033e06941924b6d96da30ba20bc6150f2e105c41a52c18f2e102c95a52bf88d212b295ec9a9134d26ae4d589390ac14aee49b89a912314ae62e192b09273266449c52b78836069490152b58c2a1f6442792a3106a269c959c9a913652db61048b6ca56306640de52af8f36186c353864f0fd61c5441f52ad833a06f2955c76b0eea193a450c9a911414aa64aa895713394a9e4d88900a54b06743d38390a547213c950c7d910014a7e0cc9202a53b1e6c94dc77f253316ec3e74229808208a294bc609089a15d245ac083116a268443e52958d221a3c2d352938fda4a463d38840a51f19543d7869c8fab086c34887d4a51b192431e806504b54a2e02580fea477040491d8ebca513012c8fe80f6a50f236c45452858cea15c43c84d4d8cd635343625281826a038273fc14901ed0b7616e8e7e84930ddc3408248a47f12fc3754101a5020eec91f40fd81fa004408052838b8606fa940cee508523b1a92ec68d0db2497412f527f8d9a0bac05c8294a4fb1a2413f898aa4f701a42d348fb930623ea93cc0b905c60a5293bc5bf0d861f42124c21104c60bbc124527581920a82939c4390992112a73fc04b01fe39fc20152718be247f426b80fea4df230c454491592962452936c963115113ae26c84eb0be149ae23584ac9d43099c750526982ce499e0258184a4cb1a14327526388da00aa92fc0b501cd495e21c855b089149362b6818ca3f31b348fc524b8d921ba2922c5b90b4d49060298571031948ee0878e9306563b1a3eac07104b91b5e02986d68f9b1f342c887d492d326444b45239839e073401548899346222291bc8c710e6229a434c869001948ce03582a10c7a097a916c1cd07b947fe1098375061d21b6436800c9de7079c09246db8db617c2774c99112e939fe410880f23f9118e21e84e908c5349e10c805106be090263bc4e509aa17c246dc9a111b531a62f584f2905b1b2433e86e90c6625c44d08958904b20942ec882c98cf10f42314c2d80e2169a4c7c983131d263610c804d05b208e24bdc6cb042a02d4264897a931701ac12d497ba4660a5243cc87912f5258e4d088b491eb086402a8679047d22e632d84390076132422587630dd921ce43988b891c318cc43c89628d1710fc036850f0d1611d246ec6cb0525231636786d10be121be239802a90d7086433b874b0482004c19243738e961e220bcc8130f8a1e22087c21924ae3b1c0878e7f02f20c9c196923b067e0d1c1b98ebd1d623b5c779826104f20a143a582150cee3a8477682410cfe004c02683251cd20eec1b88ee511c209244c68767916e0d4e4d188c482f3495c0bc88971d6209e41a98ee504321d9c11e800f04b61a3477886cd04ae0dfc75e804d1cd202d41b8886f06e6490c774810f1cfe21ac516836111be3b5c43982ab118e0a5a1a9c17910de09e41a983728ecf05e413c8635043209641b8810f1cfe19dc779925702f209e4921866d095223d47638eed0f661944437837306a63b941bf8766912f09e410c8769047a18d431b925e90df09e41b992570432085410b8eb11d7a1da411e8635062a09623b4c00f0022096c31e82a086e7495c9218ee9043208ec922823886a7043c73f925702f209e49218ee910de3bcc2ad86611d8e08641b9804d047a19b477687b30ed2225c76b83530ecf3af43a18a2d0ece236c4d0898a912f109476347698c6a05e413c821918cd0dce087925702f209e49218ec704321da41b883731d7a0d4c76b8c770ce608f400782568ed3043c92b817904f2490c774886f1d8e21ac1a9876890d739fc779855b007e3af40ae8a2d11b621ac44b91fe90df05e413c92571d8e086433b823b06c21da62128ed6895f1b4c1504179821e39fc92b8ec704323a8410981791de619dc2578ee506ee1da476b8361047609041308285009a3bb4734867f11c2092445b886f118a23744c68eb1247228b60ae830c931b02d414c86cd0d963bc43918eee91c30b844c68eb090eb21d4470498d85de0bb491b47699d8e12bc2128ee4895f05e47798ea10426043c73f92571d8e1da4777898d1dae12bc75882ad145a00b402680551cd23ba427b81d9016a19742648c632496039c75e888702ba0dd443588db061928b60bc8ef30ed2263476b8eef095e3ac415686cb0cee3a84109810f1cfe495c763821904820d6c75e815d06ea0c3446f8873118e490414b44af82f23bcc3b4898d1dae19dc7508213021e39fc92b8ec7043228b411e824104c20a141ad8eed1d7a05741ba8c2d015e03240618e731cd2017c01b84af116e21bc43688dd001a18c41884c2d9cfe3af40ae867f0426349469382a10c8e1b7436c83d11de20c3446e886f116e092425782f100b239cc01581690b46079c288812e945b3bbc10c8011009a01541508e691dd213dc36c84c9056e28b4778498d9dde19dc92b821906c2090402680551cd23ba427b84c918c60abc1de8eb08ed305e477992570ed23b5c1b088f1903a100a448c8db134223c23b4c3e5112105e6750810f24ae3b1c10c8c691d7a05e41bb8ee507763b5c3b48eed050a19b4921823d009a1ccc63b476998d23af476383771dca0eec76b87690ff61fdc6168eee8ed33b1c3d9865504d619fc3b4869c92d7)) (q (ReplayFast.packedGroup 6 0x8f211cc2190471097610d825c84bf086c12f425b8436096a12cc21b04b1095e10d82568af715442bd45758aa215d22bcc5510af112f622084bc88bb10f422e445f887a117a289c6190a2511d621f84748543087415045158c321452288c6190a21145e30c85168a33186428c48478c36211a41fc61b107d210e30d88429d27043c749410182023af2192c21f064947de10f91f6a773067449641ef8c3a07ba0f4c61d03d107ae30e81ea9083186c42048458c36211299ac41b26694d1e3f09346a5d71e84975527d843649f244bc2bb112d4ede0cb81ba891314ac24453b58f9e1f34952879925f54ece2df86bd0fa14ec696f87cc83e318740f853afa106462c13390d2a75b11ac2d353ab88d2150425653a9896613ca9d3c5bf10ca4e9635e87ca83db18740f65315a62a1eea9d1c0430145114e2a8878108a54e863c0877125b14e7e3779312a73b1a14362539b8b4a06f29ccc61908d2169a9cbc347069e41ca9cac7cf0fa61db4957539384da40fa9c8c1bd038205f499052d38c3a4b4a9c7c4930b4d3ba620d81a507210fd63b183f492273ba448949ab813a066490a43f58a9e181c1fa89aa935b24f44d6538d833a06fa4d5c80102e626aa9c5c79b0f9e1f4c3b792aea5774aec2415389822e046c01553878a9602740dd93858b4612b29c1c1832659488e9118436a5f3086497c5381a54e10da9bfc7e50fc6193a9bec5db0bde20aa48dc99912351c8643287210f994dee379937aa6971de49a548a5921a22929bdc6ef0c9d4de60cc9377813a06ea9a8c1f526a14dd628e8c74a6e71ef44c989af936218544d7883491bf264446f53718ef21f3a9b7c79f0fa54db63bc87cca6d70e9c3ca87bca6d3151439f44898d3201ec2228488a60b16f498252918c3a1084948536781e200aa2afc54f0abd4bde2dd92f6a6cb08641b453638fa61a1c2d3534b90ca4d2a9abc36926ae0daa17dc1f505f521de006894b10ed48d620e9234a60b1e1498245778aa2182c2bb5361839e12dc2f847218e422092949c61b25254d6613a8e98a6af014411e52f188d24bc29a0c5a3037524f64ab893c964b0ecc1d48b24924726c4491529f8fce0ff43bc8826924f010c07b44af843a12ba475c41526850bee17d935091b31f2c97592ae85f70bec1fe935704124d0430e929f033208245b683a9083631ac6308245083e320c3cb8615080a072c30e820503d22b0c081811f18f61c2417c88d711a623644ab8999121a249c47589bb26b220ec2c285cb0a094bde2a892f6a6bf16042bf837ca6bb153c2d781730ec218042b052e38aa24b8a94bc551252d4d6e1049340a6b310141be824518c14d5e1048c64a6ab164c2d287cea6a7183437b8822a54b1e7435387ca8ae7183441142fb85f615cc9a85235862a4a922b9c7e7083e072c1ee83df043e48d41048b6d18d60e7c30d935318c1114e2298572a6a7101c12290c924ba218490653478c36217c3cd8840a46b1e9c91a92e8a68b107c30d929e85f74d1c9a282fb26a30824605534b904a4d2c3e752f78eee4bda17dc2fb04124d049a7c61d253d480e30e920285f7101420d820918fe0bec9a0c20116510bee0cc8b6d18d631841228797073e28bc0e5861d0fce08149a081e9158610cc081811f023631ec12b93490e120bec63a90df0e4605249a6d0dd098e3ce2982c5510c164c12183c1990c3a07a40e081bd022e0c1a9a5c6f30dde4bca9a4c865259524a6306882885f71c243cb861526920bea183c17b26410bee1bd837d060e16141f08503051a24a417d890d11b14d2630a88ed11d6255c4cc8927136a14042e5883aa68b4d149a3c20919054d165b6879310a64d029a1c24506f94d0630a8205041208046058ac3165218740e592b703324a7c0f48c6b080a040c08f8c6118f60914384883905f226dc46ac98911a94cfe37b860d10554cf614683e0a677154498249a78f760e3e1c789a6a6734af448152358fda10740e59335246a0f7a99bd3230f754cd630e81a5039607c2999c60b10554cc625985f0a65f17b427a438f935226521c6c38d0b4a0e3a996c19d265716f40de53298a9e1d6c2b05293883a4a4a993c50902554c9604e9214a6471a8c4ca5321812a022c015531f875a4c763b087baa56f187495b531b8f264ad298cc5c103794c5e2a784450ab923a64d888e8a62b4b3c4c94941936225042c453138f421e9432745778b7a15da485c90d12154c464db892593122492987c6f70a9213ca986c7850c16209a985c16b0ea60daa984c75d0f7505861bd837d02c20c4a983c61d083e480a982c1830aed4c0e2aa85f0a60347f401552ff8a86145a97ec79f0f9d4bee359864f0dde1f9441152f98cda08ea278c54f0b56188c2af851b088613c297bc60b0aed4bd64cc88eaa5e71e743cc864ea54f4a9c4d752f18e3a1442977c7eb0fd2193a976c04b030a008407f52eb8aaa1fa43a852618aa24982974c61b0fda107c42352e78aa218242bb52e58aa215da971c44d0ae54b862a8857292ab255c4aa40ad834611b42d340ab8156003c05652af8d664aba96fc76f0efa193a96dc8630f36186c3b587750fc24b6a96ec31507b94b6e41f92d98e2a1c6432752d78b8606f296ac5c325594b4e0e4811703d123be48688eea5470fac95152b38b7e1af43e94937a56624da968c94d259f26c44d752cd8fce) (q (ReplayFast.packedGroup 6 0x4862a4bc04d292d4aee05f812892331a7c266c94b1165120e23392bb0906246448f81d1099953162f584eca987072c0f654c18a8e12a208ec471023a144aa5fc6450f1906a604f81a8a97b071c0cf81eaa977513c22354b997ea212c5fb538b838e4e2aa5bc60d296b1bfc41454b38d3e020ca58c88312d952be2588500a95b1be441453c383464f0a4cec99d0f7952ae37c8824a95322b444554a78dca200a0d4c6c10a9612a20b1c1630351529631f878ca9470144a50c6770481527e0298c668d0b1a1c34285a6a93b17d42b0549ba6fe51ae334946aa9331bdc37c80fa935f26bc31154978ce60b6c1205495823e07a2a49c5f52805524672c87fb1cbd523e222855e935b26b4950548d8eba522e3ec93150c2952263dd92a9a552188aa43c7930f2a332aa42c74d23ed520e1ee920d07b1520600882a085970b2c257547f853a193a477c8ef137551f62d7875b0bfe500aa3dc4690a7e12b2a3cc783104951de37b9208935f26bc4a654758d4e1f320c7c60d0dee13b20c4c18f00260622a39c75b0f7551c62df86bd094951be19083150f1d51b6064802a92fb03244be546b8cce20929f1d335062a0f649f183dc87eb1f641fa54698ef2518ea318824a8cf030c15054658a7614529d1c0652745518e39987cca8c30124633545f888217c2a2ec71d0a21516e2229198a8b34bbc41f5457809a0902a2ac7930f751aee35886bb0c9d25164a28915088d514e3f683dca8a31b0c3e9544f922e22caa26c67108bd512e0e4812103d111d623a85a6933b21c44ce54498c7e1e22a23c67508b51d263a48788a88b066c05354438dee1bcc22f5441817e03daa1fc39d0f7550f63f68846a8771684256543988d21442a1bc19d038150d696989a2899f172c2675433811e066c941539f8de64e7aa18c7990ea150be2e1939b284150b62f684f2a8571afc9b6542989e6509e02794258cea1182a11c467259150862e186bf0fa5253e2fa85ab0a5211144a7541f823a00aaa0ec6bf0f99506e230867109e54ed643293b4a8331a649b554178fce0ff441552098a764822a0ac09b0371217e42f87e128271e6c41f541181360702a07c3210ea14d062c79340a77f1e5c9df540d8cf2319aa05c5a50381254e4928952a81306640e05407884207aaa02c5eb1055500e99b8560a803013c22f53ff817e03ea9eac53f27a94ff62f584f4a7f7012405253f98f4e108442353f780c202929fac41f27e71fb442053f1a6fe17c29f7c5870f754fb62d087d2a7d7012402184f6a7d3012c07b43198f460c643a853e78b9620ca9f2c4b90e2e14429f1c7f1243d4f8636486530d3e1bac9efc95b12cd4f761eb85f0a7b700840c253d98c7e1e1a9ebc6d90541143636a850d09794f562348512a7a74a949bf8826a7a312dc27753cf9286259a9e6c04908b9184625a85f0834f069c30846a58d4a15729e5d31109f94f260d68ecaa78f140c9888836929f157c351894f0c454aee2fe84452576157a9e2c16503d14f0e0cf802aa7831e4c9dfc7d90c294ef60e581e8a743252c34e53978cea117a991d3230ab91e4625985108f171e4431c878aa72319648fa538b833e05a243bc87712894bfe335845e8f6f4bfc3db538780aa19e412052ff8b06120a97dc7e1107d4bc69d0883ea59312c427e52afa5c249e6029845ea4e7047c92ec4b30a25493e3cf87d0a49711a4252523d808a01242ba5233834e48ae03385a6945b115c9704611834200aa278c61109e126c635392fa93530ccc92749a38b7a4e424d0c5c3271526662e09386891316b424448eb8f2e23aa4cbc863255d25ee157897a93230d349cb49898a7e4bc24c3c61925fd08a633282289307181c96440ad8c3a02b24bec21d246525ce329924a92df084c93c49618cba49ca4afc21d24b9255e10b8a2c921b09b491548dd842a23723b4c21d0ed120d6108923c848f084c1234311842e0c42187c217061d0c4e10b8312861b085c186424b8426092a127c213049d0a5610a8294852f085414b4293842a0a4a14cc2150531111e21c8446889310e4224444b8872112a113c211044d08b6108822c89ff184c27f45618a9e15822aec54f0ab9158e2a785628c47184431146158c2a20d20f0c61703c120de30a883690671854419483b8c2a20ea282c6130a09140e309850289fb184c27e45018c261402115c21104550896108822491cf2434473487192ae21c2006c991001922064c888809287268c4a1486d934621b2488c9a3122122ae4d188aa92b7268c4b9492193122482467c989119d23064c488c08b1326642c449599332265a48fc9a9123d22764d8889c91a326c446848ff91fe261a4a5c8ff12dd24ce47f8932922f23fc48b41c592960712498c94b1261224e4a588929107252c441489b9306226a4a3c9a1128d21a64d08868929326844be463392be18ca4a3c9590c6525164b086329287256c31945d19292174244ec9470ba116264a1858890e325142c441c5913a0712006c87100194eee33f824d842609320bcc66902f14b8e2dc860925c54de60cc81ea9073185441c44538c16114a9b7c5c326dd49fe2e09378a4eb085493f521f843a49d24c5c21b131521ae1ad886aa41b087490f4ebd8c364832120c219048108fe10c823e88b710f422d4461887a11823a8c5550ea105a62ab81688477086411d423d8432) (ReplayFast.packedGroup 6 0x1b2401c95ab04591dbe96e95590576345496e95591b7e167c2ce83cd0726557c10e829d05360dc460a959905460c9c1b383691b2236bc1608dab0ede355c320868904aa34ac6d3804512e600ac4b8815b11b60c326abc26104b6560c03286691a551dbe30d87730ede219c7188db69a2b36fc2cf859d25ba55641e68393043a0a7414d83712b3209841518327044209c4137836706d20b0415f8d571a5634bc68a8d090d1219a432f80392b0608b43a095869aaf0194022825b0c821a240158e4b1aae37bc0ad865f00720c34943822ca5bb4b746dfd5990c36187421195ad1b7e109c1308dfd1b32098c138826f2b4a36f26dfc2611c023674131827104de36faad6c5e30bc20aec1ef55ab916621e43744e318c3655bc682885519fd38b634682589b8701ac12b4c8f863a1d4260acdc3182a178c2f083df1c260a8c193859b0b3a167c2c682bb05820afc6ce8e2f1a96197c3fc80391c6a08b439e872b116638b47188879098e306e36486ea982b370c60a840f0c361874206840725ba306a60acdc30c36187496e8c0f182a10246474c0f8822102c60755a789f648126dfd5a51b7d564e42d884f19414b762f185e125b9370eaac861d0c36108c18a95932b4e187430d8423062a167c2ce83932ab2087414e87f32b3209842ef859b0ba6163415d836905820afc6e1886706021cf439c877f0ede1df4279949f2b06129412a8dc71a5734ac13a826f1b4d34ae69582711a1d371e02280a69b875564acc82c10c3a186c2118dc70602370aac9d5591bfa0afc6a281d50602564aad3c2bb06cd568634495829b8f569c6db4dc39b8e1fcc130859d04c609bc6e1837f06ce5684032804504b6028c31a863f0d12161c0c18786ab43568469055a980ca096aad3cd990ff236aaad2c25904ae1a240328d2aab47019412b55a19a5e1fe4699549180ca388e344825a9b8f371c7118e2b0fea38726e3d4910ff21fdc72a4dc39b7a371c3fc8dc2ab3f17842e994acab3b04cc02d807eab3749b4ab355978c3a565aaccc61d2b1a0bf4acbd58f2b26565610482051561564eac7861d2b232d941078a94ab1f07f40fa81ff1551563630e958baaf655f2ac4d4a901bd561e45488db061d56162f185e10b3a186c2cf861d07ba0e4c211558384b6007c3275581911a037aabfc255072555f65a98209180955ee0fa81ff16f955e602e9562aaef09f403295758d1a096aab9c2e701720a52ab8c05d049955be30d88532adb217442c8d02aad719f434f5569826203e2ab3c05f05e2558aaacc61b0c3a55642115565836601faab1c681049555866248c470a3e3112aafc6190c36557636c868d0e3d55662f185e12ab1556e3e987cf0d4e4b7aaacc31507c1555e12595558d3e554e4a588beaaa306bc578554f8d1a262a2c3c5c30fa50dee19f834321210de61bd858706f155362df85c30151552e1b4857106cd552601d844724920382aa3c03323e95516038806b0a25550e36982c1243d550632f953d2a7f31e437549198cfa196448c953d807247d2a9dc49912d554e648b8884a01754e4805834920bd54e619983311fe954de384883689ff119c29184feaa6b1d2c192500fa01e406c83c83372279535e021814729ad403ea9a900f0686419aa9ac32b065a3fe2a99d53306860cb48355533a0fa0cdc89f55318b76182c3bb92e0aa5f1c6c237851088af1824259853b0dea115c27653c190964f029f8c60d27e154b624f866b00921182a95c5b10a46188aa94c165018e00aaa93c5b10bf2188a416c653105954964db89b9124a255427e857d0c45548e2de8095030206ea35cc6b90fa147fe3a191feaa430124335849f08bd4336162804d01fd4116122841521913a8e751907b208a09a474a4ea3a19a098c1378ea2a19b3b2413290ccaa3f182c3068c66aa3b19c433a8824aa37004c07c55198db2519aa8bc04501515456a8a9089054e3ddaa8ac2ab054a3caaa7cd1111e960ac48294f4f9e9e53e47a382a91e4d53e615794f89e9f3dec84682a722293cbe79782ab0562415a797cf4f054a3cba149c2e10525544e15791a4aa2300440108186aa1f003c00d8186aa1b44b415290aeaa17542ca86911b05563e0aa86c2ad056e3d22a85d193221a0abc7b9550984661e0c1b45507803a007c98955058ce653a411e55038ce608f2a80c6530dcd53fe7b187b51efd53f67bf82a7223153ee33b823a91cf1d8447354f9856a413aa7bc04d047153d600a80f6a6bb40f486794971e6d239e9ae8173127e239c1a852a9867240da87dd2a90f793d7614182389e873d0c87d82a9054e3d7287dd06b055e3c8a7a1d0fb20960ad47a154f380420632a78d1fd298e03daa77d4ef29e241bc1a38ff2a9e30d141a19012a9df4504805834f20bd53b6339823aa9d7012c0c654e9802a005c98954e78c0a03740ed54e580a600aaa71c60b0de61e04411547b8d8251eaa6dc5a3033e068ca6d8512a9c317dc31154df8bee14a431154dd8246536e090802aa9b3013ca6bc0bf01f14f3e9e7869ea9ab014402a8574a5e320a49788826a9a74b94970816700a60612a68c5d90bb60f7aa67c6c1095953362d181a30a26532e25d802aa52f16e494b46d18da212f2a64c5b90959531e025804f0ae94f2e384846709624f2c41d5389a97a4e22978c7e1273e4bc29c4d389243352f40f781ed0346)))) (q (q (ReplayFast.packedGroup 6 0x463c2648f70ac0f0c6cb0056058b1616640dd56038c6e18f43625601832e05a2affc58b0b3206f29cdc591273557f6a76823b0cee208aaf1c21f04360e4aa8ac19d2bc6070298ec46d00e5395604e8e552a2928160308043014d280e2d7931c93eb280c502802a8f7f27d44f8802a8113060ca0a4087810e000404447b98f7215fc3df55fb8f26180c3ae83eb256952be41c9311295d4c8e99187bea8230674a0852a18b6e17f42228761254157e63c98411256957de3d387a1064957d62f681e8abe717f4a474b0f841608345544a8b951607f40ff8a8c95172c3c1078a8aab43086cad05541856a5502286c5d70a19268643189a0a3ff0cbc8ff55f1833e07a21bdc34706f550ae432942aabd3186caf44e078bea381a6e8c6751ba120163ec8804a74709f49d150cd818643327aec0471eb9501e0d294069313186c4c44229842208a24b0c03b12c1528e1b294a288a716e422952eb863a4baaa65c7930c29492e28b851508e2532a119c315046608c492553378f4a1e8497792d9108549162a89244a5434cdc2ae44fd8a46119c27e450d819614324d3c793134e4a82af7c1cb0c3a1f9c30685f0abdb06640e092d3264157ae25884fe9507216c42e8a82abd3154c21f85c30f36169aaf3d16b1ec613248b255e58ef22092af0d5e12bca0d041a5907cabcb45ac8db83452119578e2c88392abc34634859833d236d3956320863b2ba61b126f9cdf31b560ce472a55df8b3a17c2ae4c5472b9157760da85a6abb71f642fc85b30f2626baaecd4ef203e0cac7fe55d7850608f2aeac5ef1051574e2a595c8aa2b10f421f85c1095553e6a8a94f8aba307dc4e1418f802e009407b80ff0a92063aae7c2211e9e0acc79755cd87a217c2ae5c2231fe94b463f3882894cb1e9c9684a5d8a76063a52dca5b0a3e14a452e4a5b94ca148c52d418f887a11040c755c9887a10fc04e85c1094d571e2a195c2950b217442a8a84a8b71474a2d55c3888210fca2e55af8df2100441255858a96028aa38c43d087e51c2ab7c28526ad557e1428d56aab316ec2ba52dd8b86154c21f879f25a306742d352c3ab862832943c2850f99492e1c6825104a648e490d83dc8977046425d85129c1b218ca094e078b56188a6eec53f249537462b88460900b213c96147ff8ffe171c4024dcd81924f5a6bdc62325a220da6adc01901ed3526007801901f5118e027867108c5292630c861d001e00440974a47948e29243274d458d1209e4336823d001e096a3b7d56f1a9234e41598d5a83f7396471582b31b6d07ce30d861d03f607cc3b78d451af60c0c2119559062a0d9c02592209af735ec6e642cb81860b2a6a2c1f325ba351439a955e9a8b1dbc0f9827906b656123b7c1f325ba07ec3b787352abe35140f992dd0ede07ecac687391c0e05441824d45809a4a1a699c21f043a0f82586cb0d1ba20aa470e4b0d854a0acc6ee41f39c1a0ff40fd859f0b1a565c0a881c103e6351458695af06065632586ce0d07fa07cc6a28e1103f6565c0a88d330366167430e85d30b1a0d841af87cf1cbe4b94588875b161a07fc5a555c58dbe193a706d5c507fa07ec39c8e0d06c25634acb81511c0d57161819596ab8707d4510490d842624326decd211b3209946de55c1862a108a9d1c151274556fe03280a2ab7b167c2c681baab7318f415055b7899a1a72a81d2a710714b7696e8433085e384296ecdfd086a38aa943c677047938c602695029c2718dc11e4dcd9c2610a46fe4d7b884e10bc7004d578cda352e026823c9a7f34fc6ce4d458c361874427885b17ee30560fa8c2a83f73054adb81fb1aae1cd46a28d4b085236541b08e309a9707ec6ab8c150b3616742cf861d0b1a38046a59287037a35ec0d781d1160607fc5774d579aae380421a8e349aaf10a42168e109a8b34fc2148d45056a382a69fc59b0b3a167c2c692dd1a9507ee60a95b71aae07ec1de8dcd1a7e0aa46ad4dcd854e0ad46ee41fb9aae3054adb81fb077a0ff470683611a7236341578daa83f7355c60a95b7077a0ff40fd8de51ac20abc72c4d57982a56dc2ce861b0b3e18742c68423062a0e4c1de83fd0e6a37340fd8e111b6e0d841af82790f9e06f4ac683b5162107ee60a859d0b1a10d46ab81fb1b293736adc84351a8a0a9c6e655b99bca0a9c6b04c15ab6e3054adc8d492ade37f421a87351c5556ee1008209161d56e660a95b7085e35141588d94982b30546a4842f1a893056adc8dfd0852384caac861b0c3a3052adcd5b70c36187421382ab085e38046e68c15912e3052adbc76f0c3a4d44adacb5503fe2e4a60acc15084556ce34482589913320442a8c88ab630ad472c55af9c2236dc1378d32ab5b19b414395a5808e08f2ab7d56f056a0ac470e4e079a56381c6ca559992922592ac3c8b1110601fa703cd1d04e6381aac1c083110622c2ab7cd99056e36aaaafc5e10ba620ac70652dd856a38ba943c3631c630ff4706c59d0c3616346f7c8670e721f420fdc3610f9d07ce0fd861d03e630a41018b1283e707cc0fb8b4e9b7f128c0534daf8b3e16340de4d578c3655bc718885b109e34024bdc65d12f5345636582948edf0fec3b741fb8c3a2c1c5b481fb17e930562ce859f072a0e4c1e695588edf305415183270b3a167c6df92dd2ab20f341c9955f0ede383415d82c1057e36547058d450cbe) (q (ReplayFast.packedGroup 6 0x4824a1494169cab16dc991930b291d280e3c99372882707d4a3983b50a9e07fc34c85b72cea2f0c3ca841290e3014411c464d875a0ed41db8b148a9f5aa4b6681ff2d820c0c0fa809d0a9e06e40b5969728e607745fb8bb50f2610443268bed0b5e1d8450194031326171c9e4464d97ee1e4c5be96970f5a39542e08551174a19345e18423208a3804b29464d8c16015c22985511412170404e854b06025b2421b8901259e20e4381870917ce4eac32694390d5212e4327454f8b820274a399305286e5a6c0fa809d0b8250dca43861717ee2df45f68bc3174a153c2d7819510e223aab03c17b2c0d5b060fa81ff2d525b3418194732d822f0c1d1861b0b822df49928599174a594c12288ed90c2434a438c8ed11d221c44c9846526d61a54b4f56d187460eb45d640578b82060402b56cf915608aa209d36b132623a42098ba4ad2f0e8c1d6969726495b360fa81ff17a15b2e3b8940ead932ed41f38b92ad8f087c10e83d8ad8b547463353338f0a4ccab61c8610fc24d4ab60c19d26495afe9db802aa68720fc97592d8882706542099342ad7b19c433792e0a87f1d74a1f56b58096061a04fc5a10b221b0404f525d8a7a4972b4fc54b09594ca69e08937265149ee036927aad170184015547388125a7a99cc5c10a8e12b2956c5af28e51026ac784092d1626cc35181f903fe07d499c8b03255a060cb5a52adad1626d497a89590f2650545be83b5255a2f0c0ca88eb17494ab69c192ad17da16a4a394409ad525af40ff81f503ba56445e18795074610240ca96c117da16bc3ad947d2d0205ac4c9941511d25afc5be56c188120e8c0fa81dd2b2207fcb60843707de5a92b60c1f503fe4ce40ee959101122df40ca840907461e5448088e92d7f0df41228ba4a83316dca0c56bda6725aa40ff81f5246a2fdab5dc0330455581e0e69606a837506c27756b9812e5ade0bf81b89c27013406182c51c260a82b5ac16b26522fb2b59c54909ed5ac607196afa4a21baab56c4b30a7a13cab51c659045957e62d181c088ab01ac092405788aa48f4a6394d500ad508e28e9422a6734ce4afc53298bfe4ca2a60c8f509ed4ce699c969ea91b07fc5fa5339ad520eb499c875d03ea07fcb51968b291a26d44ac87b90d2a563c2db85af17da2f745e8844d013a5302b51c1ff03ea5a8c5fb548d875a1044a4656a3abf207fc0fa96a317e95aae2ca85f0ad475aacb51875d075a07fc0fa8bed178616bc20496ad2d015aaeac7933903ea07fc0fc8bdd0a925a8c3ae83ad17862c0c20496ad2d021ee42db86952d555ab61f59222ad4707fc0fa882f2d455aae5e8844d013a12a2b54c1f903fe07d458156a78bf252262d99488a7df16049f75339a67257e60fa81ff1769133e37280db099e529a99cd69f0c061d741f595f9267207d40ff8bf6a67307fcb4f83eb0eba0eb40ee81f52b2210745e1840926725a961808b92ad3f07fcb4f56a397ee1076949841d0f4e1caca1e56a182ce0f8ab4fc1f517e92cce1d183ad076e2ccab4ec4450b5e17f42ae547b814251ea9d6c7a927595a6e1da83a318815a66338845a8f6f16dc3db5697833a32aab4ac19d2d27028490b54a78c060fbca535691876a10da490c7830ee6193a48ec8731115132e49084ca8f6f157449d86a3123a26543db568f8dba12f2b46d21b0be15a2e20893c0920f46642648f76919f233c4835689857e4402931c43f24c55a1e338866709495a16444887ead071e9c41f56818f2a0e8c3dd567f88221024665567d921a017445a567b87c257041ef53398dca4ce2b3cc3e7086d59de23986928dfb1e0437e882aaceb218494956738f021bcc41545418a82483aa56c7e110c252b204fc09f095959c6026962ca89318d4a24566fa2de0d24840500ba01641cc89c8337202d59b6320864b0f56584ab35c5af280559a600780fa8e5314643948512accf1704053566585065912b31cdb71b120cdc6fc540d80aa5032b30c69900f63be2b2fd51d08b55976028823eacb70144b195659845e0dbab2bc0bf024959563a387890c6a1eaab29c25704b201bc94a53c9a59e532a740ce81279159462c8859307254bfe24b92fe87bb059c1ee53298b5e4ca2283c5070be1593e2c88593072158a62c985910726578cb14564d8c6e19143c4564b80c2028ab24c6372c8f19143c356458cee0b3c6a54e81835e06cc740541f857e507ab21c675009e319a1c1c32b20210e061c183810b4d59063d38844ac7f16342f8561b8e96586ab1ec66f0ce215ea9e4d3c9203958ee258851f0e12549441c563988da12b2b1bc5b928f558d628f94e0ac6719cc120541f818603ea08cc119283d58c649c85d0ac5f0a6c1ef562d8cee08faa46c793291958ae2388518a6471a642fe8445264558a6128802aa73316cc2fb87610d4919363d1864d273106a622181a8ac4f11ac3495625a356449c15691deac471f644d756218ce2527aa1fc795287d587e13e961d80ca029a352c529088a1a94311539988d24e6425d81a6ac3719dc3c454bf8c6e52fab0cc21906cd585e91e81ba90030fac3ae8800a67310dc99c87fe899f171c26756158d561adc9774fc39fae3ecc1528fc2ac2710fc2a985a6ac1f583c28f8bccac23278c0ff8a0ca76f16f40be93b6ac1f14742948be6ac1b2824b05c1ff13c14c8e2d79322ab23563cac85609a2fe) (ReplayFast.packedGroup 6 0x4392bc9c70909625494a9b534b8b864d2ab89c6f910ca5c4abc8c5ef280d5c1e2c185048c2318443275529aa525c1a962c79f25895e3e038825a95cb265c3f48e0c954f2b941048aa6af1b15542d3578b848a24044748378af1314044a6578787d60e5c21b57858336024490a5783a372424c1549118af031f9c1ff88288deb1bd43274195a47a0652333c6670f9958f607680f50055251621c8944a46f48dc4b7457bac7a15ec97284e90b725002bbfc689131557162a985550bca179cae2577d8cd61182ab9c6cb2ae55dee261847d088d5de627d8530aeef0acc41a5775833a17049d65773816a5dc63658296aedf1bec27b425d8faa097403785a6997f32fc42e8cbcaedb31e41164a83950629f442c8a78aed7127cbab4ca39946216c42c8c9c9947328c42e8c9eab37566c1155595a77a108a797c2a91e5d452e07b80c103d143ee42e90fa881321642045091ab1e5654ac85013803200440534f4fa1223d3c8a5834b0662404a848d76b2eda424419d9060aedb0ccc1a6906eaed73fcc7fb83351ff9452e7a7900d067240a27a7c34f06920cdc8a54f2f8cbe08b445488c30d9625ba790cf4f1e5e0adc1568f20aed31d1c3a6836caecf0544021922086231d0c18857658cc60d3c01e822aaec702e493a97618222224c465575f8cb208aa316c3750c595d76131822aaeb7092c0038294aeb317bc0f856e3909e5b8ababc66b0d895d562e0926300560244253575380a613ba9e8d3d118a95d4603092baae9f071c0f453d184122dfa94bc19b023607a202bc09d0b82182422692970a8e015c253817d24c603ac9e85445837a51140dc574d84120814546574b840a08245695749ae920d0c19b9142ae9340841959014ae8f05740ba57459dc211fc8d057438046005407d574186ba47dab9fc6690f861e22b9ec01b004204a2b9dc4c92a815ce642b885117f95a9e42b96a6a1f716cc87d56a78eba5a9ab9bc41f03964fcc75e85a51b9a07c2316c96311b655c43168310ae6b195c23f80872a72111aa94c1eb038206f403080452a515cce02397318cda08fab97c24518754d7686390bb055a0a94155935cae5b155c2a8818cae57183c2f856178b7a0604b0b565d86ca5972b94c05b005e04cc04157278ca619fc240869eae4b195c4868447122222dab91c01102514cee2de933aa2835c8c837914b067a4502b91d72321220cac8b7572386520cc48405721a2d60dd48a3450192464b3c280571f848a0be2b6bc79d0f32193c95596d6ae3b1c7442f571b8a2214542388124ae334f5c00c825aae2f170c3e755598f1e55643c457159fea0cec8404475a52a11d2599cb3319595c4e20095e4ae231e5c42a89aea06f40dc8c8834321715c3e0b28184ae1b15442aa878eae1706649de45018a0614042c193e6ae13168c0f45707833207ba436c7ed107d035621c88b7117a24444368883088e03540415705805e194c264970388fe111ab80c2ad11b95bfe1639632a03f405c80f834b1fe90c1e18381c72bd95bf63cd886328415bee2bf92b48dbb1b7415056f98e4e20fab7bc19d0f3e578ab61d2db2d855bd643292b299bf216c66f4d0590b63412516c77b0b7628b2587c201161d14362f6850ca93b16aca4e5697839a5a5ab1dc5ab2c75027e2a5809ea81f1e8ca0755f38b5a57ca502c147140957c60e395f089e317d42784233843208caa78c55129e126c643289b093530aac4d453cb8a3a4f2aa66c19f2999524e2d79492985f5b1c61756f3896a1b7ab78c35b2db31d2c3c753ed8b1e4fb29e4c4b30fce34cc37b853b2db24c0c415867527915bbea96804908c219d43e856ed8df6151427956eb8d7a1f3266fc85519bd341642a8d04add319dc3c756e78f3a1f4ab72c51b09ed5b8e3ec8802adc31f9c9a456df8aae155419256dd8fb220da1d2c3a511d558ae259962aadb716ec97356d98fe21c5cb5556d78d661f32b55c619096614ecb558790adab1ad4b6a441988324f02b6ac6a90c9d5b4e25b80d0a8bf154ca2f56cda0ba42d41578f34ad831bdc2a284ecad4b15543c65697863e5802b0cc21f2c315a362598514acff1bfc415540589ee13cc2b89404ac7717d42ae5309875a4c22abdc4b30a7613caa32c4b328c9115e2a88619096614eca978456a6631864998548fa2e2463c156910aa6071864259853b2a5e482437a86f12605521e8d587fb23bd51ce27184d90a2150a62d08072a81724444b3448780f6121aa01c4b30a7250e29e4c6192a5e4c0a22bc4572d194c0e327921b260526262598988a75711bc4c3530f8c1a4c3a9b9ceed2142099487453018b32066c980533788de169a1d7c699075e1ef2991c5f72c754c2e3f088612595395600a8027030937468fe80fe94071d4ca2a499fa66e21024cec67118cd2656019865f045525de028818c876f0e8c1db8b3e8c2f014c6e8454f888a2efa096c303025911962c8940a882723ec4bb41e191fe22fa0cac575272e4b92096d57b03ea104c1da854f0d3216dc30b8995133e07fc5fb948714061ef42e785c9132604b496788390e062f0c0ca899d03c211942338103130e2f9a4cfc1ff2cfd2656a398413076a153c34c96a90b6e11dc0ff8bf70f26104450187bd0b8e264c4ca899f259e1a8c4858839086e0f94b5282a32d924c145f68315174a1c245f385431caa2f7430686f70966))) (q (ReplayFast.packedGroup 6 0x32262f684ec9903060c2bc4c6b8ec21e541ce9492981b1e5cbf34b97981a2e5a616c05325fd30361048c80965b060cb6d4ac5814224b251cd26d2a8d28de3cb8415279528ce210964088eb5354a504207985a11d20fbcc8918d628cc0fb8ac5040d07de5198a3703ee2b1451c4a3794662b1451b41f783ee2b1642a8c6a83ef2b146448b2d0b8631ac51981f7181a4f1495c4c8998d628cc42a8b98990f1e7c2d34ac59466321a103c207158931c63cc971698d760c46358a33146228bc6448b2d1092321c96d8c7d307e5084a15941d0d7e5b5c63287e50dde0e5c5c983e903ea302c0e598490c1a207c63a92012cbe31c42229164b09316742cb86d50be21cfc25c84b5060648042a641c383860f8ac1fd83f191160c65198c89165a2124643936f0d7e60fac17c281292151de3069476b05b17fcc2657418e965d02b8dc5d90dbd55be0ce95a903814ed60cd81c0a42f1e7435387d286c30d84a7d52018b4a480405086d7242d0e960c983a4991328cc6444b2db05a28cc42a8b2ca5b728cc6439531087a4b6c42a8a3716554b6e5198c872a6210f45178b2aa3e755bc1b44c85817e47ca595c60b0b761ddc9da4a35813a4c94bc281b9032e5392519d71b146a5c6c5198b2b041227a44f392da965721243cd971b14661f34b8b86bf041a612251ac85d306128cec178c85146628d4bdb982f2e363214424879b0b0e2caab81c0352e05614638a86deae375c6c5948b93268a4d42c17c85b305d613e2dd87d2b05f60bcc16584d8b5a1582c25d66f1d3960bec17879b1092161c42d8a31145e5eda595c20d1655612617d8af2b08f080c5c658459726610e1068af2b083014c22e583f85f62e4ac1ed4431045115e3048456a7a754c43bb860b2a3a4f4ac1dc5430232492a3d2c2591c5a1e9497d58398a7e50e2c1bc63f0d8960d6a7694fb104960ce2639540b06308245ca52f18c161f84978582f90b6216463f4c85990221746424c899912216c4278c82a6eb60bc2919374b05f31c428f8c6cb05b2ca4b8dc20117252cb61068b2c990f5c6c643885d19055c6e429885518fd516e23b969928b552c602d847f010613aea58862483cb0efc1e084ea818f0794063971b025560ae61b885b186560a626f92feb04f055426f80fca4e3013c93858258cd65002bb0c7b3090209d4312429981720bac27d97610531608e0d880310109229e33f88a6b04319f434f896512c60b9448655538cfe09b4453c69f2aa6229ac0fc68109f6044438788ff1129607602780fd080603dc27387e723f95f0602d80350cba11f4bbd813b2f81606e2de92e0a4af09b492b555580860544a2052578cfe11fc32e9555121900fe01f92568c5b0574316581980ba19fc136824caaaf099c33f805f2aad39fe05f8e7eb02f245c4428084b02b22144a5869e996319fc65855d7808e575ac09c04928992b7656d885515b9604635094b101092b8657080d701b62f7a570cae101ba2aaac07d40b0c4960361b094a0b017026c4965807b00e2f8ac04d2430af1601e1048ce8a89f1994224944f045160162dc80aab0074f0c2d353c78e124f1abc4d7891c0d5c1e2e5970691b31e6c46c48518f2e4f9a27fc8510b66148cc0184ff124624944a689b70c46171ca6558038b661e4c2e585c5135d60063c993e6afff21544298cb8a9171d6c3c9948aaffb1f8c18c53e7aa561c244a68923259e4f9c27e57fb8c1a1bfcbc057f98c16154497b87772a62208c0298c7728994fce3cd93f2a6234c4496457f7839617c2bfac3d527b95fce3cd93f4adb71dfcb6d57f1803203e2bf7c6c32ab15fb630585f0afd7170c18357e9812e06fabf3c855081e4c8abc9c5f70a3e5e4abf2c19725ad59762d084a6aab316fc25654d18cee59741ec94d106b61d2c47a9558afc719dcb2e57e18b4e124c0e057038cae5c0abadc1cb0fda107c1ef51eb827e559288ec6810d9a0b94bad5043a226436c1718fd49fbf3f7c821826d26e53f7e110827326e532c6658824a9ce739cc7ef4eff9dfe47ac23f91d49fbb214c3c988389ce739cc23f8fdc9d63447423f8eb0a1f70ed434c879321f55f7e87682f11fc9426e23f909aa68f107c9a357dd95ca1cfabedd1bb22320b948704311865e0c42becc3ad0f26214cbebc7612cd54c6e2ff875b263510263f98408afab213455757d3adbe47dc3a785f0afa3028490a57cf832e05ec96b57cd818203e2be5c32b22b95f263659236af8f01946e357c5833207a2be1c0cb02515f0648b88850101492692480e6af7f11fcaa44a658c362992bdec19b24555aee33196baa603065c980450783ca141a963c41b258d5eee0a481e8af7345c4849826321c14f160cc81c12bda052c9e257b78e4e2b920e4c1c903d15ed607e860d23f95eceb2990e0a3635ecc3da87b123615ece8de87b3236559be1378269207d407e86c82632111264680f89912cdd5ec61a5905eaf5f0cd48a057adaf5a0cbc1a29060af5b41cc19c9138af570a1497c562f805648e4b1754798de651e2a28c717287122462e1945086230ee44488310af5300c432a847f0ab61124a0586a0af4f00ccab8926d23e95e961668f5caf47197c15a953caf43248c96792c90b0620ca1c8c19d07215e7e96a93b9008a0632bcec6350d125e6e3c787d0af331e648fb579784fe388abcad39f0e464bea719ce332ca6) (q (ReplayFast.packedGroup 6 0x1ecc32a831107720014b6788f294d30d7c0288184889701042254a63b09e1e3a530c0432881297e3f7940e94b706c404242978d9602d448788c3052d295e33294bb04512956027846309d25324a264a518cbe47d251fca3d29525e8a51ec039098e04dc0714a3b800608b2514d08320f61ebc8404a1184463a2c500d07b04da40f24fecb27308e31d24fcc9e30c1e5a3c4f649f5866e0cec85c49ed8c3a17c42cc81ea93c708740088025019248624eccf171e360cbc78a49d78cbe551a4eac5c1013206ea4decac1157a213455f485196e209145d6463bad5256ec577820d16c917262e194088b530634015819b1345064e0c981dd03ea5842258c12d21210c3e47088e3061d064e31d819313ba0804506419390a217240cc863b0c3a064c3d68a010882154c540879310a64adc9a78a552cda290c20283a30b5216f42e089d10e1229d453089b72916249453e9423096121469a285c88c77172431d89410c3a064c3d69863033216f495b966c8c97182ca2f463b928221440c987ad1402005c323864b00520094320863b003e26f4433878730ca082450a89f50eb627b4384871f23e12746384840f107126f622085532bde2504c3289fd03261e4c50097e7130708244f64941a60e16949fa872b25d1184e30992e890a3064c3d68849150a188e9fa86138b4a4c1a2e4c851144116d6207931a8a071d6c42c879330d6260a280c3f12581080e2ff83eb30cd064e0c992c304061404c3682052eb11406c3689bd0402270a258d5ef14d1080e5008a11032612c441786470c82007c95b8a5514861c7c12f8709141a08044ee92db040628a2258c4b130de2842258ca81032728444e8819330de6192101c39f048a43420c9ca11040617ec4e88503140221544ec879713ae12c428f85f70c2627542da81930c4626bc4a685c91282119c28049d58962278c2d8851f0bee188c4a689232bd6040cb8589d493c72754ae98a3c93b312c495b8a3a93af1014258851f0bee530c9a789d5020616d4311894d124657ac280d471147912c628f85f70e1212c43ec895326464f9c20284152986040c2809789129a297cb1a85bf0b6a61549a789d692a7147c2fb857f0b06188c4a992c88a0728044fc92b714a261bc51f8a6d0e1210543cb885513c620e44db89b9124a2554311857d0b6a140c4ec8a4782065c2a4fcd47114b5278e2f985c70bf2517c53549df813a12aa4e8c1ff10a120ce3cd886310d912c62fb84b12a4a5e84419894d0afe188a2fdc20f0bf527162df84aa8bf708244e142039422083c2fd82032ba22712101c5fb004a007cbc982028bf707fc2fd88518412278a2fdca010882154caf7986f30e24adc2fd84410aa657bc00b8029004a007c428820929de28643df89ed08161e5c3ec93e72e2227e42da95c913a121462fd86470c96190431d8a1514ae291cc2c89df30c25724543885114c561c642a885b150d5b8e1f896e2b0df1e6c43193f4942328441048a78b0db009400f979382525c2a535ca7d14d65e4c543586b871e4ab2c31c20d30c561a627a815509d9617e3c28184aedf42d47d082a722655d66c2f89d0ae2b0aa46f249fd841227f2aecc54901e65dbaae7c07b1dd94a462109291034a5d62352c5ab0d4953be291947113f143ceaec94ef065e0ce4b8a4203937a080c4e14f21ab9e3c827ddd0f321d613ec7dd57b1a2826174bd897acb0bb45041a097ac8bf717ec50686070c02617252fc43d14be54c453145fb8bf217eac33c7632581616e1cf84368bf717ec2fa985ab0cb082450c586384122742c30c1992bd1617e10589c2a8e3152ca38585d887a29f4a988a74b0b710f400b8029004a007c4fa9531142961661018a7ca8bf1f9ca2f585790ca5072538c5bb0efe15e2500ca0114e15cce3bf8c809403082450045758b7a15d2a2fc61d0396517a640c5bd19015766a7795d9065a0cdc8404287850e5ccac2ac79f0c3a0694b0955d58bce17842d3556d93160e5263cc6c90cbe1ba463c95468e273c947a282a91ed91c462ed95d48c571c4431587129a0b55b46828d00a937526c4145853859a0d82c26c60b25c161267b787b51f3160fe47f88ccb03f1b24c0f583180a20d7c11c5385868a5aea043c1450902021a01fc65508fe00fa90ad2150b824e12b78c6772de15ff615d95d6afb3014411e57238076039ab34c18d001e5c8aa4ec0bf2cd24aea995c18326550e761ce9170a7a71d8ca4e5365a6ca10f4a9853658b764f4a9abd36526ad5b6e425948a9937268c64d54d5aa664072a49d493202e06cc73e5493835e06b4761515ba2b6462c1ba90f0a85707540e98f18a5b70664c0552738c1a4cc23ddd2db172e2e4cc21942b25a6279c4f487bb13462e423ddd273170e524c5ca8b990c1a1d842fa8b850f2616cc0fb83ad081e5f643dd816b132649fc9678b8b1072532c9f387030fae2e3c0e596aaa4e72e64a498b950f2650ac2a4820d15e64c145c88b850bea279c4f481f7060e4c942c78b8b27ce49cc5c75493a8562194a49877926a617ac2f797bb261d524e95b8b8710ca0c0c5b68b990c3a07dc5c483993086170c5c28415048a38ccaca8dc321a550ae0cc9842a5b72e4c5c692db1732083457981990f2e07dc9de9203170a047c2029323171d4f2e20a9322a5b74adc5c4523d87fa4b32919d233247a028a936c7732ff9) (ReplayFast.packedGroup 6 0x86c032802b0bd217949d180a3029603420bcc47f281d00260dd863a800b377c1ab899500960b4c2a88557030e2cd407b801903561d9c1b18de10cc60d546e48179001236e4182826104fa09fc6888dd925861ecc00288b306e2252c12f867b0d392cd62cc858b02a207024cac3570bd21664aff8995151f5eec31d4995801236e41ab95ff1aea06bc9d18d1104de00f41698179060a09fc6ec975f1162220c0438dd70e7a10d46f143578ece05e42cc858b1a7a00e44ca8d1104de0d5c6ec975f1162220c5478d75037e06c469e93851ace35d40e8813f010e2cd45444a8f9bb234442cb85990b160d8c6f087d10f6618a46b381c1027e06cc0438a8f166b053c6eb4357932a34441378d3d00721d9c0bc80091b7249f46b3805b01620d5c314c1b327090d5e108887d10fe22ac11596bb0c523784434835706c637240ae8d74932b00246dc806504fa26540048db90ece09f4032821b0bd217942a98557166a0d8c022802b189649f40684c4b9bc2165c2c58dd90fa21ecc9e84b359a7a35d4aff81d12aa12c5623f8c4a8ecf318c6ba81af18c657fc0048db90ece3444032817904fa2c544cac2711c4637623b3cc631aea05e40048db90b32162c03a826f036206fc58a876704fe37842cb858b1bb21f443d98b388ecf05e42c58c630b3201d40df8d75036209bc01e80091b72374c6ed89951162220c3b38d3d166a359c02d813900fd2cd603a821b0aa6155c2ca858b00d602fc015804f1baa49f46ec84ab08fe2cd23b3c17904de374c6ed858b18c6166403a81bf1aea06c458a80d3056a0bfc3b34c638aa206242cc858b0aae063402281c08ecf374c6ed8d3d0bca17540fb8de310265c3433a8dd509ea13246314179864e0cf41a183450656373c6ba8de11b9247ac69e81791bb209c48f58d3d0aae4904b718dd50ece34428f5c04b2e591d9e6e98ddb02f2376423f82b50ecd374e40e95c282f3155433481792e1a378c1ff881d03ee0ad46ed40099ba6002419e832b1b9e0eec6e4400984c61544b6088b111060024332865f0cc619646ea8ddb1bc23764231952d1a7a344401c805d027e020c03f84770362185c6ba40099ba600241ba8dc90776377e2178dce801347ac69e96c11152236c4b18263085e373c00494251a2255c43408ddea84b0b4c0a88289060900266ec867f277655c4004805f1a22359cb45821f061a37228f5cdd32d8222a446d94251baa01048f588af113610bcb6756e38aa2155c022835d03195b3e6e796cf1bc20eec6e496e31aea06bc0e89746adc701141b1972cad9f373c1dd91ff1b9147aeb6094251baa0104458888304c647ac68856cb88ee1a7ab36c5e50aa21754b6754bb8ff62e5aa12c8b111065b2c69e966d1166252c131855129765b8c688952d09323764a12867f1bc21ecc34e56e38072098c8f5c05d23d559b602480531a2235d402e813f2cd952eeb658d3d0072098c6eb94bb0092014c6888d7500ba0504b3654bb9bae34f4459894b1162220c2f285510baa52ec6ec867f0d3e11dcb67d41b08b952ee2a8952d2efa344423b805d29755b2e459894b1162220c1318551009e5b2c6ec952d2efa344423b803300ba06cc04256cb8aa2013c33f869f0d3a11dc3d994251bc15b0613185e90b325b04bae8227005a00cc01c82a31a2234f473f81512d8707a484856c18cbe19646ed87331bb15a766ec952d1ba9374e2148dd29bbf1c9c6ef568b8086154c2ab80bf2d155a3eb478da9055a362ab47c2b3054a376ab39cd790362347ab1fc58b2c7d59b61328033068606c4ac3975c87b7111c1ed8530a91704eca455471826e51c2a45c4c3291558d6340956703c21c3a316c62d10f957ae27d88bdaace22f44498110aba711f42628ab90d822b62ae8c3452f95573611b8368ab93132471b4c01876a0e8c60055c38cde5c3261ec3b3187956ee2638e3a824b007c0128124a62f16b498b4cdd99ba216c66b50298b4220f42884ffd9ffa3e2c8e684c723a5142e30c85950a1617c2682cd0510aa214c4278cfe9ffb3ff48ef84c51f413ff626184c91f253da6064812493233da4ae18f6c86f726447fe837b1fee0d148145141ab765eb48a055c7833a0e4aae1c4c31ecd56eebd797b09ffb26441bd833d06823ff246ec6812f4d1d9e2648a56848f091c3b388dcaa4b1b341729524ab3b1e7c3cd8422aabf1b3417280b52a4b55e43b38294a9df0f4cae654c9805e52ee0a08082a8e3017ca38548ba59211f4923892f2ef151c617880b1303d518e7be908f056a46d2932c7a324c92c3e587974d1606083c544545f88f6295aa29c1cb28a5290e3ad969c9307260c521545188fe3bba224c47f08914f7e329867d12e64f7c34f544f90c25e52a11c2eb2ec5503e01a9724a80b00d4b9a53c990ca518a536c60d14d9295e0208a56a70b00bcace53658c0e5b8a9a1c86526c91fae3f59850a6470104a27530994ba5b0a964c65d2ef51a962fb86a48897199422552c384de4e1290cc3492eed47c625c9450a1a31d1cb9f43b98fde0ee2286c5e50a194206167955e9c630b6c7184f1b819e5a3a36ec0cf0db928b63048a2c9e2f570c0c94f15ab8e064a52eca5d032531d64c5863d243d2c9e3f69342950f182ca024a6d94ba4f221d7c5b7075d29ae42c93089003216440048f38c1a5b021dcc7a32d950c463059672800b))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c1558d9694cf09b417295c293f3169c2ea814f0292052c2f295d5187e129c2778d1113f235446838d591a9e130c72749f9abaa169c61f814b029e129c68881490bca175427783030602584c691884903ee27e431089f3192e333c5338e3b08fa34b2533ca6703ee21242f285550baa0abc15a80051b9a487c288873f107e3384b018ce9109e1c246738dad13621de4afe49f98baa053c0a585e90bca154472182b7055e0ad470b80051b4260c41b08dcd0376208c28883bd13f218ea691c9f3026234c439c8d231c6e3494720847f1afd348e6948d231c7212046bf4d299c9e34a423d8d7e9c9f11f46bfcccf04122f2a698c9f31c7e34c47238e5700764b2423e8917199e223c442820d0412020400380e09a2305240a785e50baa13bc181830102961cd439195430e6620fc0028d110ce608f402881bb1cb635fc7278e3f1a62361c262847d035a2d0a6bfce37021e35fc72081ad03a211fc57d4e4fa9ca348c71c8d7d0c42120472754e5898a334c23e847b1a51334e667885519a5396e6a88d071a9e357c69a847d0c42393e0d68b449a2317942ea84ef1a2235446838d4f1a6e357c6aa847d0c4209cc6244d119a2207dc1538d0d1b42367c23e84c50c42333a688ce3f1b6a34c47238e5b1c9e0a9c23e8273123130fe18185a70baa053c0a4814b0bd217942aa85512c26575461f84f30e461ccc33886f10f2212b4230800f00220054097864f03d61a4c20d8256987f0c0418192430292052c0a78d1129ca296c61f80052cfa0abc1538da8a9cb17942aa85510e4e1ccc3358c3f08b6319c36f80152da9344618083032486053c0a585e90aae07dc5b694e52d1612b493e87391a215a2e2a89841172606ecc214c3f8aa2053c0a485e50baa13cca0683030602052c2f485551b9a032490f8c750a2218dc22d8c67293e12b400787390d7a04bcb9b81eb077a0f341b388290f1a341472e837b1cae344471387fb187d5396104935b26a228bc94b81bb022e5392b3ecd071ab234dc15481f716da357c13987391aa9599e3b58750ab93183427955c3805e59f2addc149257555462dd8460a97716ec2d3548d8c124ea2779c0691de55096414860d01f1503e8928f8f054e428a76fcedf1dc21fd476d53dba882003c95d4e4da1060cb48384d3d9a7a3a726f1c2530729378600893da824b10fc0c98f15024a1c7428c4ddfa82242426edc01b002606f4b3381b89bb3004c0534b5983fe2d626ebcb590412305a6eac67725dd309e0fa8209184d374e2048b649a7b34f486d4dcfa64206ea6e5c7d1050e0dea6e4c8f525c1371602897309b730b8c17590de9b1708240fa8c289aeb52345b44d67841e2ab269ec273207d349e9c093be93e727ccae48e429a2337146da82651a6132ce32f976d0dd520d632f953f106932bea0a863a98c75abc0744c4b98963922629cd831ca6156c71d4c4b9ca61ecc7044b358ff6393258ad26f1a29296e2a885950b162674b4c8049095927ce26295ba8c5b198c116455384f656a21aad40b0d3d07562cc858b038102160e0818a800b00146c58085059a373c2178dca810b075468880051b1616642c58085294635d42a983612c8a373c69e81d91b9606fc0d8835515e1154e0ea8d11000a362c04294a31aea00c41308279050a36e46e58dd900ba19fc2a98dd508fe296c43e8963049a0dc41ba886b1b91154e02e80051b16528c6ba80310aa222649c38477064e0d6c52d862d1b9102160ea80051b16179c2a885950b2e17542c58de10aa627cc1308279050a36e46e58dd90fa219543d98085281a226433c84ad1a4e137426f8dcf1bb620ac69e82b7297502166ec867f1a2201740028d8b0b2a162c6ea84ab006a11fc350896512da258c441824d010a0e6c1ba8caf06b237224f9c0051b1601446f08d110b2a165c2c59243047a37546e5866d1bb21f4425587b304ea2c522a9cdcb03aa34446ba8031000a362c2a885990b1606c40df855304c209e41428db91bb2017433f86550f665ea46ea889908ee60422a9c1d51a2206c40028d8b0aa2490c6ea855b163a0d5613482751b7235146ec41d586aa01840028d8b008e0a0c0a580a32bfe00146c58dcb03aa0b346ef41d5800a362c14183552fc6378410c968b1a7a372c2f285970baa162caeb95ad248660c43398dd90fa2375427a8dcf1bb61ecc26481d517bd0d566e580051b160a0c2f385970baa162c1aa97e31bc2154caeb95ad306218d43398dd90fa2373c4158ddb0f661fec62d826b2b5236e22a9c0051b160a0c1aa97e31bc2372c02382190bd2179c2f285530aa2155c2ea82cf059a0b440688dcf1056376c01583410ff6019459a8db91bb634f46e580051b1617942cb85990baa375427a84c919660d641c98dc906ea33121aacd671b9600146c58047050608642f485e50aa615442ab85970b3235d41aa82a3059e0b341688d3d01a2373c6ed80b1006e0764015805900ca36e41098c4b2c5a0d6c1c98dc906ea05745b989f3001a09ac4458dd901ce54b42648dd49897376c6e785e70aa217546f0882b0ff62e045f7826b0ab65a721aacd751b9600146c58047050615442cb858b2bae56b492186771bb237546f087d10ab61ecc629826b1b7257fc1aa4b35a81a226424c84f2932b01244ce47678cb2099c33f869e86af11dc0554005800a372a1aac5530aae) (q (ReplayFast.packedGroup 6 0x24849bd920aaf87512c091802a8fd74c4c14e87eaaebb33dc4298cfaad6f0254b5b567d801e5fc29e5c79727954ae629d94772a3a5d722e4d2b90b9201142e197eb2cf95d2630e96f725ba5faa9b8c39326e2006c12d56df8bb217ac27756c980c258aa324c649005559f60c6802700524f12b12d37f25951bd637886f4aadb508499a841b2ad94dc62e1921728424dc2af1c3ff2cf94ebe2a280a12fdd4eae1fe96e08b0b20ec2c285cb0a094e4e33686770fa14dc612d95a9001e06340df53678a32064a18fc31f2f3d4d0643289b10f992f6e42a8bda9e5b03ac9b34cfd8b4a164c35f87d099c74bcc2d34bdb90ba33f258dcbdb0412338a58ccb1b16313c6e78d934121160adc796534185660ad47bc4f1b9f2a42a415891ac9d37099c74d4cad9e3653ba285c06d0b2a17c428597c2814b005400e85c30b7e02923a7c61d064a5b7c3a797f6964b1c6c9d54a11a7263a324fecee1212609cc8d949d39efe46e4157911881df274c077811f2ec6150cb84871d0e361c5c508800f002a0c0c18087230e4e1cac9eb825b164a32b44fe8f2f26824d741008b51109e2d3a9aecbf7109e2fd29a0c85510b608245fe4f2fa5562092656cf5d009a05624feccad02b23c8402493eb1ffa27f2656c04301e2013c2548cad26b66112656d625195a08241068afd0a522bea656ccad2d922df484991b304ce4382656c3ed04023b8484991b304e62c7a592ccad00862c94326935d291e10cc6528b39a2020b8c7e5464d8c9a2ce2592c1f716da2c94869918b04da3b42656c159008e3c840fb8b6d164a4eba61ec04b008a0562508c543023e03bc50885a32e9217acbb18cad0bda34ca508c543023e5d8c65697090e3a07a42f697490b4228440f749d3823e5d8c2a181992e1207a40f785ed2e92274c65685ed2e92168438e8a11abc656524e9c0952a460564a75934081df047c9de8199023e4ef42d285932e121cac39387d3023e0c049de85a32e9217ac2eb97090e561c8c18180ef1046100a077c543023e5d8c9b889d3195a003cb84871b04b64adc0169535187a03bc0218045008e0c04391872b27ae3cbc38981f681df00b40ac80ef2a32263402587230e4e1cac79781f7197e2844bffd7af27a132febff8cbe9e5f434c8858fcd231e39347979082b0230abc7654b1787560e5c58b57ed9a0a3932be5ce2d0faa261abd8c4c713212c8608e84b32ef5193632683ab07522c82652d7b110ba215465257b19942214c64e53718e3a5c224e9c015023e150c30e89d302b20b4c9de85990b465d242eb85eb096637424e9d709043a086400a801d023e054418083030e461cac9de85a5034a066405492b32f6230f4389820d13a51c4e9b891070e260a9c83e57b1948228bc5268a270752087410c821b034a294c1229371219d5c2608f85430a2a261c2f69708995b047c01594cd2bea047261ec64d19592ce63268c3d16715ebe42e885318b15eb6bac94eaaf53176c1f051438b7a1544a638dd09c2f1d1c3d54db381864a2a6c7ce17228641c41a291609adf35bc6c7833b1b6135c66c88d71067636cabd0c639306d385e70b908306724642bcac6f30dee54c49798053274e5132bc9c47f29655286b1994a110495e2601994b2aef7003c00c80fea967017433f94b2aeef163c2c88692aedb1f9c1f054b1806a52c2bb1c4412ec55da621f84410a22064a916c31b24594dd621f84410326150c2888dcd0dba144a98bc8270c9d1d463f3831d0ee65da43a84c7b8bfa4c5a639c6652b35209e30587e30ee2209a637d37518f631cc2948c6e85331b3414c5763887e5d240c954758ef251d2baec5eb2a5e4dfabacc021002603faba6c5512fd95d262a18512ae7f0054013818cab430e2c1bf87512b415cf62e1921725565b5cb8b55dd836e5cb4aee57258036003c0c6564fac9e50da8a5c04b009a43ca73cc5bd2e4906be73c81ad035e3aaa73cce7903664012530c04314c2452ab9ac4b32a5d5c96305938708ea6132803d007200a442419d90f8a00f5c94803832d21f95c961a3832f20055c4623a92e0a9ab1bdc07e4b15816a2c54bd1438387065352726d7491c9a3ffab71c6850d895b3e010801301ed5b0695980aaa9e70044a7956bb865e363ab4ec045030940de81b969d068a0d1c7ff569da0420d3c84156998cee515ab45c04704714bf62e192fca7b318d49ec538591064e12b3fd2952b51546e010951aa96b17bc2ed94b4acfb1f9c306967e963b17b40e6924109e92c6e58d84451639267e3f6899eacd35cf4b3455af90c256bab09c40b2e2153961038392a8a7197469689130dd9385e195832f2171277e84889df0c752a2e545820b1c2d277e2d0859113bd4e9615086dd039e17c251fc2b5147d48be0b283fd03193d269178f4920a20abc7944f49856a0aa47a4522f9f06425c153911a9a4b2dcc1da8bc4968334949178b40a6e31c4c15782b520992d365a6820117e5396e8fe928a9c9f442488587af22092d061d9839f1681390e104820f153139062df879b10c64e9271cc3a9086d1b562cb86d525e538de2e193709c2f2a2c10681f9156136b620f94529a630d6cb164d2d8cba00ec2234d29819204a2692cd25245e2c82692c3a1245e310a423c8470e562102691c3270319344632c827323e92bf65ee820d15f933860d68080992f1b341728294987f) (ReplayFast.packedGroup 6 0x173638487970b9a173c41d89b3136e1a8c49288d50a0a0be42be8467048a157c66b81a927a130ee63f80d301ba339496686f72d660ef49c38712958f025418f8cb925de340449e840f07d208145a692b715ce3324a728797072e525467749df8c1a5aaa49ec209012a32723f5d34f16990c7e1048095063e1faa472c53f23e254bc4904721853a0a6c327802b0f5255fa1b0c7832b990c7e04a831f07da0c0463f431f812a309c95b831e86a31c0cb84431f84120c7c97780951a0a21245a68c270332081457392d314ee29e4b0383fd03960c0491e929718fe339401580dd02fe2754bdd8350863f02541028ae7184e2d3418f8cc908161e5ca728361193a4a9c677436183324b4c53b8a792c0e072c94b802b2d72616c9e8435199ca156466b965f306d0c7e04a92ef04123402128c5c128f502561288721187602540fa855919fa09841a8836110ca0c7c2e19217033a1e7c9b8436186c2362a1a8ccfd06c209846c58209158e082460b83e902e62884c3588650c025cf431b8e370ea64a7c1a888e5127a1584b1d85ad0886307c35e89df2de94a7e848822306024d4271bcc170fce2194130855925b21f349a982fb04761af4610845b0446307c222907686c308241b04cfd84124244392c30318090d8660b8c0f07e909463908095187607d435c81f30b8618041b0879f033a0c5496e839304a2621439287530412362c84892d5264a307c1f8884f02d616b49754725833a1e7c18a8393258a5bdc2e192fd0bce0c543cf87d10d661a9c392872f2b4257141de829d26ad0d8635c86010412362c848836118320fc44278501100a1d4c4dd890b30821cc604d8cfd12591c860fa92ef012a4a9235cc7e710ca1de471b936d07fa4a7c3598721104a176c37787311a665da49794251833a1e7c18a83932c0e5bdc2e186bf30fa094412992d70fa248e401586b906c61df414f921ca6cb4bccaad52a5841230aa61dc0950c75303e207841118252cde2078c0e86c3102c2088c18812b0d8459b820501292b1e61d8c41075232aa43dc40f0816323204ad2a5012a21ea46bc40f08162b1a469c0dd15bd21ee43281990b86485c43d879f2ad921ee3f388650332170c2ac82092e964d3c9de81bd28122b544e689c907d259a402283972e7a12e4b9686370dde1c5caf7949f0dbe2b7ca6b83bd2bcd02569528559012916166558cb519164d943cb87092e5e235c46988d510f64bd44db858506f94d9665a8c8b0e125cbc17c40958332170c0de9409012a0634014973ea54b21949b687790fce072c1fe8721104a34cc3989769269537761cf90449943066430e944b2f86613c0154b37a56e0d840cc85c325de180459b820504125e7c9a793bd139a272456a8acb15d60fc43ec884f080a040c4029749136626ecb0392d70d464af4485940902d605fc9b280612f861b8495d8ae319422b6c050985b157932862d68467146e157c9e38adf08865b9259fc79713a12cde1b0970b1653170cc334997999631641228ca0927f468c844826721b124d62c985a50f95229635e85bf1bb90d86c4692ef311e080410492b7254a2cdc1f481730ab206244328b3f132e102c1b08b47161e2cc41808b29114a2d1418196eb29f64dea452c7972be624d449f92cf114a539c2e7883b146e624a1b0d2a5132e2cdc0b9855903121f9c43296e126a65fec5948b0f06060d849bdd5cb163d4a964ed89dd039621942ac87792e264eac1fe9667283a2ca45a39479104a0fb406e86ef26f64bcc95293a70b262d14b2f84451eea5eec1825895906e54dcc49c7032e122d22c47c201311d6236c4682010412624695b8b3eae0f103c38489d12e0e54dac47c20916a16236c4692ef040208245a88b4f04062cdac46d2ef258e0804587820916622d4459f8b4f081e0fc442788051376242c21b830330c157b61f683f1172d539608f970aa92b10dc953d2a713a1071e0cc861d0b8657b4a7281c72929622e1cb938087231e7c1c85889b10a0e4a900c6c324022242c43c19b01160702b33c7e70f320c74b33584fb09e5ef2c42c5a72f1f4a54bc75883840a2b2abcfc20504122ba2ba4cad304062b52a42d4850b4d5cfe0cc85c325ae5cfc9e25503aa0610daa72c1990b861e7cba492d52f3e26ac2ab816729c962069538e38b0f74a9cc2d43f5909e0fc430087632df60fd2c33c14b281152ae95b863a965f103c2058b2ea5d726b42b052d987fe52aa3f5c20515cd10060208cb2824b4bac20087e1024a52b437c94790bae619c96c87eb10d94bbe977987b184d4bae3b992eab0ff1e94870587ba68a61eac3ec17f2fd161ee9778b4caf231e9c2109791108d61e61508011047961cec3992e8b0ef107c75e58758bae1b7ac39c41f0b4a07ba1f1c41f03960f8a5a6c209169961c6021901301f14bbe9779858b0db509416f586b841207d450e58678e2234cac32cb6d03ee27f2b1dc6012c76158c0b98c16b0c7134c27085f0a5df1fb470688630f361c9c2c34997966e0e5c59f41258882049218cc8630f9a1a9c359899725de0c62c30cb1f073e2cfac2cc8630f364fd431d4c3b873e0e5c61d5855a68a4242c28d2951315613e2f481e8ae5f5cbc655584782ae13dac20d85b180960de2228f74a4bb047c92e57f7890252ca52fc3e907e232ea35cd2df14be1ae432757f18bd6504abf7c3fd24da))) (q (ReplayFast.packedGroup 6 0x180463e458585fe140e102850103320bec9de81031b8614041ff80950fb621ec28183e915a653942c245038fb6431c1808ad5048a2af2280c0950a0632346458c9f0eba1402281ca5f012a1f6c43d81cb0f26214c0cc83f514ea4ef40818a7f134a140c5748cbb14f629f4969809b252e4b243008cf88a07066404a86070fb2140c4008cb715a6293452792d301364a5c3004a7f90a6248c9679707278233c4a728ae894eb20bc43387db10f61e4c429819922ea45c41de910b277a370c86982e52a05265e0bd831727151ffe1e6934e890708243ff8483076d239e366805d0d020b940f0c24b03c21c32241ccab0606120a300d5232d7d120e9a28cab256e332c9a7840529ca33cc5408a7f03964a5cb85819925a60fb404a83f518b2370c4cb88e72c0e00aca91817f19f649fc3008cdb0d32120cc038a7507fa48f439c90da94eb16bc6818d0515d5239e65592b7268a316404a8ccb07460fb465e8a750446239c67d4cab840a32e2641c02329e9234e06b88d2980703f430494f08fff1ffc1db44838b5e1a64222851d09052bae3ad92ee8fff08249a2820515d60c0464147dda70a22c20cac19503751f6e1d683a319551ee6482895912064af448088e90eba2004a1f87ff0f721f743ed85b726be194c33f93ce96a34b9c4b543b78c764adc601820907da2d44597809510a62c3c1db8b31086e2404967935096a308244a08b509807300c9ad53518f26214c7ee89d131253046311863a98070c045874b3b9676111459e4bff87e20254601850326360ed42078bfe9807214c6088c03081e4cde1da9301a7024f0297bc4292635488e9119418840f5a5410352ef87464bba978c405269d4bbe9119680a5c71bd427652c98c0205ccbeb502585e240927e3c8631f8d4b1613297a6a4975da4925471781d61c5a3a8c3fd0ea14abe4329474a54b194c60d4b1585522c5294fc0352915112632b84488a07140c04a4a3f816228fa51ec2b514794a6e2d796daa4ef09b4b934db3b0d658321f1c7ed07c50b261648db29a2300cc6884d2d899234b2647c7ef191d49be1ad961aa4c700d4964525b809e60a2286c5df0a190fd63d683f4a4671c6438a871d0326193a8f8c85f0e2a1c64b8e81932555035601780d4a29312fca2d50c38b825f8271ac63f2f3938ce71a8e32a04b017cc0f4fdf84da608251ac43d14693f1ebb497dc91b3218c46c4e558b3e4c02283c6190a0d38de43296d685bb47ac16e4a3d816228f26e7c6592aad362e17595a69a032194a3440c78bda031a67fc0751fbd33f633e93e09877430c7e382f12291309e81281d11ef12d3e9379770969b498c2564b4b89f60bc4b1a4a0392b2280a562c199265529de0be9696812b08241028094906f4e2c562409587ea025457347178a92496a04ac3f5184e29dc04a83f5106e33da229c6190f524cda1b0c53f23e2114c327411987fa0c541b0854324da1c8408c967b24962c942ed87172fdd2b160cc92d31b9d29de1fa8b4c94e7513c39b8f16946f2184978483794f229dc324c1992869172621f844126cd14168b6910105d63f2a1fac1f50412025428283f5184a08240fa986b1146305c1f485c91856288484885c3165630a43ec884f1826303c3248c19033a4b54a08952302fa301471c8901259e20dca9b87033076308a324c3e90b8614044ed8753180a1afc04d84650fa1172651085c318750fd610482050b92082410283f5159627344e48b4b0c925e7c432889e8c934adc56a8199277a228c56983e9139a272430e85c30fb214044ed8753157a1afc4968ac525ae1f4404b806115b605f43ce87992f8619245718a3715bd0fd630e92db03324b4c3f595231696228c10481cb29ca4a5c0c98a73005629345208a2707d20fd452989db14f50fd643283f494e729ccb854b4b8412081453a986f15d529d60cc952325a608240e593452e164a5c53f8a81005629ce0a593b693bb1ddca988865307917265538a7514e617224edc407109e33f2282c209040202545a589dd13b62d3c10082090c76624410482010c762cc467f8b5107e2213c3ec840f161e62544dd890b06e20c0c282843699ff16ec4ed89dd18752d3e5958b4e99fb62044024cb9a68a2baa63fc9e327ad310690d81c30c9d192691c864898771e6c43193949147170c3bf8183165a5ccc0dc939b11452b1e0c985432ed11dee2dd877b0d661f2a516c6df2de6175c95792e48a0b1414c3049538aa248ca49ecfcb05e245b2280c6070a01234639691aa914754843e846498aa228b43048611a436184204fc09f24ed0fd63bb83f525c6192225dc4bb01dd20ee38489532fcd192697b953100a6182c2a8883b113e009c3248e54913f4bdc3bb860b0aa218740e587e710462314bca464983324b4c30e81cb0fce539494b85f10c9212f241dc7e703960ff4699861d0c16072c2a892f72a62014c3bb85bb2cce505ca2688c52d7a4bcc32786ad0fa11faeb7b92dd1345173679081f68afb144c0c9450587420ecc62043f58c3a072c3f397f8863f1e7c94d41a9ae9e03ba04ac209012a309c04a831f19724bbc680893d081e0fd467f83e902e618045638849040a2d3421a87eb256e2b9c0cc9595199253940818cef0b9a06a40ed8301187506a63848797113e228c4688923259e24e417c883b048a172c9e885050afa119c2af81a919ad) (q (ReplayFast.packedGroup 6 0x1f6e26384c9235612648d0448397ba2aa430382ff16fa389c7158bd1090661c42958f7f23561cec39b91b30fb61a6415d8bf32126170c9b782672f65181e17f8b7d1002181c7bf480190023b82450c27122e12006167875721251d7e46388ad0ebd1f6e88c91b90546034c05a82df2ee225ac46591a1111a1324b9147bd95462ddc03d8bca8f2b131c3ca47b9a3724464365826105460a24141827d23660b7c87094d70cfe48dc7ed47a3816204cc06f479582822a8a3bec37727751d7e4eb875784de45c2392c0bf1fb51c1e3299552871f0e3c400470588ee153234bd31b154d18ceaa18fda8c0f04fc77045cf8efa319a241c5cf01563b84241847580ee11d2300d5990d35173e0558b1f02123b822c2d7452365160657a820b1535140e565820b166114060968b04896338c44fe448395b601f455e447580f23122084ca8d00f62d12083c10702122e82229d4fd21250fd61538f7e87e355dc87043ed97262f7455480fd01b63dfa1f4d17121265ee413795771dc10f760c2970f07b90ee67b19073054e44021dbcf63075f41cc15a916a86fb5a2c11c805103710d862de938708ea606a190d08d0656451a187c16729d508268478f7d054e445a100c0eb1346065c0cd8f2c83eb0c0484841db83ba12c20ebc7a306423ba20c8c7090a42042ca574095840202520b0c7a91bc502561048094824b1e541d187bc812b07d404a41199caa070204ac11902c2075c6148095182e0ff40c883b7062a54243f3926d024a288450e882f03b6026cb03831528225ae4a8a962904a6073c327829f2cf5076e0b09090812b06441db8119024a058404a879310a60eb49648c250b7a377a0ebc191076e06740928161181e02543c9860707e24c6c95a8c250eba4cac60b411982c204946078c0503ae30a404a83b703220dc40ed8c17062a0ff418783ed18524c1461285af076a06743c98853212204644da89590f7a1a649928c1e8233302c61496070fce06746098a21143a1e4c429882f13a2308cb5b8118861f304c1da8c0f143e286c4299691227245c448087350e721cac967916b22d245b4a6586530d2e1c143ef830e83b705840928c0f1826075c6148095076a0edc0c8819d144228743c9885307d24b2471c8c25120224142a885bd07724b3c4ac89d1075e308c60f845306c1075e04a885307e24cda0c8c161032208141818ab083230584092819103ae02544298c0f182630646028245074620bc211879307fa076c60583ed292a4354611830506f3370cbe541db840a0c0455841d782c2301404a8c190746049441784231826303c3c98853076e305c96490451c0237fc0eb8c24832305846098c19180a0914092882f0846303c04a8853076e0fd4614886717fe16f4719412583ea06440b08c2b07e230a41f48c1707da302c4308124832307d40ed819102c259d461541db83ea0644102816118562ac4181809502c2076c60c8c130746301412288610f4a0ff486341db8606058460b8c191826101c04a83a3143a301412281db10921e9486490c7060229cc60590cf06f20ef485d437985520abc81e898d1e6d076e0b08c1918263014122809507461e5430d83b7259230942a885bd2ca623b20c8c37903b6064491a83b6832307d41bc81611852058460c8c1302c208145588725076e058404a879510b20e8c2038437120a25649568c25030616f448088e9048a50641be8c1f03224dda1bcc37903b5115e04e969e86f310740b080950fb607d460b8c29182630643038795080e1d7442c8a1f143610dc97789010b0223a41be82450f71076e0b08c1483af16f4b294161841205820cac60d0dee51dca01957b284e20aa0b0c483076e058495b887b07da0254429819903960654b0381d725a653940c9929703b62904646802b074605fcb5c89d51866488c64941db8f26214c0ed96b90056294c53783a32929076e3c988532d3610dca4a890518a2331c5378959283200ac66a817f13a9075ec4181952c0e21ec1f680950f26214c0cc81d3040a4ef4b5c89cd13922b54be183a3292a2b8a0e9c2a30609065643d83ed012a1e4c42981990fb6065496994e50326074ca4a8a4119164b2464d41d3812a1f6c65a8a6f2592268c6764195812a1f6c0e5887b07da1e4c4298199086e240448192cf1142532c2e785c7040a14045658ad3139a27244e892c915c62a9c22b85bd0c16234c0ed816b263206520b0c483076e4adc0b041938326047cbb14161840a05846308301159505862819607039606640b092d329ca4a5c0c981d32d7200ac17e8a2e83a75c2c081887b040a025442981d305f62db453f95ed12025a420e9c30102c3081456182ff012a081456a83a30a062b0c1fd89cb138e581c43d83270f26214c0cc83f5157a09149de81031b860de41f881d703a62ba49828aa70b5e59ac3ab875f0b0a09143c989b5136e256497a88d526d6058417c869710ea1c14319458595862ba437c89c9139627344e3879310a606647ee89d10e0a1c1c571895d2f8625d40bf86e920010de612283a31396271c429882f086e438448089050e6a1cac39c886711d2256486e90df21b61fcc4758379105a1d0c9f74503a56e081404a879310a606643ed8503130629046458acb25924b4c64d4503812a1f6c0e582050f26214c0cc85030b0a28bc5188c6515864b24969809b252e) (ReplayFast.packedGroup 6 0x2bf2242c43b090a0fa48dc80fb1efe057c8d584c712d62f2c8d0847b23660c04ad64485a37203ec7bf815f2356131c84982b5171a0c0421dc0fb23723dfc0af91ab098e234a1f4d1b901f63dfc0af91ab1dc21e5421d83e9090a12a41818512890b3b8421d83e908ee057c8d580fb1efe46e43ca8285090a4684289c30124851216142866d028200bc263865d143a223c93182a3000e245c11e888500a223ac040443ba37203ec7bf815f134a46aa0afc0fb1efe46e40af81570e7646cc329843b21260a0c023953b234200ec26489fb1546121423b8d2d1442245415182af12da575c88c8677112e46f441290e117c219fc371869b0eaa2512242c0a700c223a221dc3ed02be1cec8d980fb1efe46e415a843b08ee1f6c24c8a21234110ee39d91b30a361cb48dd88a10cfa1b2415a82110ca601d4bd189192a825cec45488b30b62468443c894b29c201249cb89730d3a25448de891b0eaa121421d894682bf3b840af873b092f19ac8d9415f81f63dfc0af814f1fb602c409885131dc246e424b91b3038a46842a5896a892f03ec7bf91b9050a2ddc26491a1092e25aa0afcee10e7646cc0af866b84ea45c20afc72d23761cec8d9867d2372194c0af84770a263b8407d8f7f2ad625944b3896d12c624444418d2d234219e402a866b0546090411e827921c245c402e957130460dd48158359229919ae77080fb1efe19ac09f8a988cd70fb417f820f152d057e07d8f7f02be46e2289c0fb1efe46e41f4815e89833f6c3d1888b115a1d5cbd143e981f63dfc8dc847707d220048d040fba3720fb407d8155029205448d58fdb1dc2130486682cf210244648d986530902554c87082792486468425484c317951306770909309820a8c154911901864f5c07f91bb009e4a7c8d040fba3720fb407e82bf059e4464849866b29ae010c3dc80f930e2031407d91ab143e144c8d9826707e22ac2289d1ab07da548424991a10a26130c5ec85271545287e54b852d16ed03ee53a80fa8cd703f41679093057e44641518ee1098246ac52c89d71152230c3358fdb24ea287a335c0fd05460b3c84989d71166252c32f94d90cd64682558c65923563f6c8dd84fb0d9a0bac902898112d2228433e96350d3e438423b827d202529fe27c870494fb196433f876712ca259c4b188ab049600048fa4a7b89f658d253ac73b114246ca07dc04302a2507c88c82a90cbe1b2c39d91b301f611dc24c91a10e5a08a48dd8a6f91661c964a5956a81f71cec8d9804302a2507c88c872d237619f407d8a05014e3f6c032923721c103ee0218151283e446413e82ff21c203ec91b872482a7010c0a98dbe94bf130c52b4a59a1261d5c770466b8e761cb48d991bb08fe55aa260d0931dc229648d08757009e146c32f8ee10066275c45888b3110621e44a584c114be19ac33a91b3237a5d848b84a5f809e3b84a008c6708ee16e4041805900b601747ed90e124fa4afcadd44c1826214b4a0f84c10dd529668498ee108fa130c3ab8a5694a70bc46e740df81be14b40734a4f8e6e46aa526d0931dc20a9c39191192376550c3998fdb236627f432c867d14636054b94447984ce1d9c26697a287d3424c15a847707d246ac24b91b313fa1cb448c91ba87d3424c15a865f1dc200bc0a084c708f203a48dd888b115a0fa48fa4a2f8ce60b44aeb4a219a5a24544bc92a5143f1cb48dd44198162106250ecd2d122a25e432e8a1b183602d405891bb22323f6c15d8dcc883304dc20c4a1b8076492422349cd828646aa4e5c4430e6612a244ec13f01d1223e0a084c52a9120068498ee10076132469682b514ae245c4fe8265111e43843d1927d1fb5162623d844689831b2c88c441988f6106223cc0e924a2306a20cc4c50cae55220afcee1134a46ac39d872d236646ec0af84f90a9a04c41808303029e3f6c05881c5234225ac40041c58ca61324bdf415f8d9246cc33e86531dc20fb47128e29139646844b5909313fa0ad44eb954118f2246445488b1116617dc26095270b6211e44a4894b129a2544385870f0d3a4b3c3c987d90832162444e815f016607124e5c6c90cfa194c01784c908fe5c1452c890f122a25144a4897912da1c2c373869f0d361e4c2fc82750eaa52224d2c141098e269456c8301060631b462282b5055e424c88c889721c227261349170934b131c0a0802f090211f48d991a10e4e25ac8dd90930d920ad432f8c628c6702d405886332231257633894008963120423e91b3304a46821f6c95d07da05441818b7d134a1ccc25849a587da0c045c9895d02aa46ac5ee91b90dca130c5fa91a10fce20a4027951d0c16319a4aecbdd12ba3dfc4d287db23720fb40ab814b23563f6c39191bb241e13ec5f349a592ba0fb42a58f7f17ba0fb48d584c7098a46e48d0830106061ccc5be924313f925767bf8bdd07da25744d289c7898e13148dc9813234126960ab91aa92bb3dfc7708bd117ba0fb41818b7d12ba46ac39d91b313fa25acba2495d898e12048dc88ed8e6646ca475c1ad2055120e5508445154d0fb624183ec91d304d47ed48d382862a8a400d093056a6192303ca9b154a1c24557448397ba2aa45d28607090620047bf94d700863f6c07c810b018a4f545f3480185fe389c71587db23721cdc39182c1235646ec88c97db098a0ba4ad195a92342465c1c4849d2759)))) (q (q (ReplayFast.packedGroup 6 0x4cc1f484812e8a13748d5448580b604ec0884295a12603ec06f84bf049646cc32c8295223219448708267090a3dfc373c801295254f2242c4bf09c613a424291aa8ca303ec3288ee1046609f44508b6c8ca3037c25f8d111162223448a88012e06194214ad093049608cc14a80fa8ca346842748f7e852b424c8d9865901be12fc16584af1efe02bc01c80e7111622b445091f484971ccc07d423381f646ec06f84bf05460b5c1608f7f223218cc36688011116221c45688c3052a49d4bed8fdb24fa1e5207dd1bb01be46e412582a301f608cc88c82af05523dfc849804d2102599414195d72366490c31a86510dce56a43aac8e921c11b9e8d08439237246ec8d991bd097e1d5487097db0dce017c1f6475582a201949b480a684670a8c8dc84bf04660a0cad695d7112e490c8d986370ca219dc87091a1243e46f421c8fdb00be0bc447486e7842619f43649563196222dc4ad89430eaa1b9a119d1b921260ad4bb38f7e81f7092c15191bb2372037c25f8ee10ebe08cc88c82af1efe42048d98653113a19ac07d489da10246cc92184df04f246ac870843d89023f7a119cee123721b2406f84bf112e438444e91b30ca609b407d843d24864e1c4758f7f11da1b7411948ed805e09b430484db113246ac23b8141296508ce8b8889721c2389c71594ef232e08cc17783771739227606f9081050a490c39d84f68ebf3b8412582a3237646e436480df097e424c32f82b51efe1d7c8708265113a46cc07d88eb89be234c8d58b4b1fb522768dd826500ba46e412582a922320ad47bf80330cbe0a8c06f889d1fb60bc4acd83270186389c7159171068a0cac1a191bd229a40ac334874b23ee0f541eb821d0dba0a844c185f10c7a4fc4304946e913b234c0a480c322e21cec44e48d3809e39fa44ed1ab23724684931847d122e4fa4442982320551d7e8dc824b21260ad47bf865f1dc246ec06f84bf0ebe46cc4fe80fb09be1cfa07dcee101f646823afc24b054646e41549119056a3dfc06182a10c7a1b748dd80df1c4e38ac93e827f1fb6096cb15873b23564a7c27d91a109ce53bc5d082f3232d092e8dd91b901be12fc12591b3254a25c4461875f113a3b8446990e111d6446493a8c971fb602d47bf82cf2aa923ae14182bb16da23a6135917091a7011c1418e271c56225c032911924ea3f6c0a5898b2c96029cad1819d0b824a5244ec75f2376037c25f92a512f222344ba924712d225c44b18e271c565c0c8d0889d21c249dc48691ab2fb60bbc26884db29de465a44ec0df097e09e444b924322320b3c7bf80b5005e039a3afd1bb01be12fc9528979111a25d445689711186258c8498d111dc21d7c88c92751fb620047bf87db21c2099c88e48018072497a3edc27d0f730184add940314091d7e06f84bf254a25d445690931a223b844b889630d921d7c87082672f46559c7bf8fdb057e55523afd0931a223b8406f84bf04fa4a343718f7f11425502371c2bf28cd092e8dc91bb01be12fc12590810cda0a147bf86e31dc20a1cbfe9119016a52448708c971196223407380e5006e00ec098902b23425f8ca96849f0c124cec05546e3a1023dfc8dd80df097e00bc3dc8285112e0aec87089c916d9092e8dc91bb01be12fc849824b1dc21b8c7bf80390ebe1ee688c80b501ce221c46192751a2a3f6c93e97da8ebf424c06f91bb2372092c77086e31efe00e425f982f0ebe3f6c05880e7111622b4bdc97a28ebf0a240a580611a52500c053873b27d51b8e14490930cbe1b2425f976722321b8c87086810ebe3f6cbdc92368ebf197c5028477093e468460d80411226111a371d27d1fb649d4260d2311835092e849865f04963dfc37184c121c11b8e01980df097e0994aa388b1111a2272260d093006649f4260424b8cbe46ec37191190ebe4384bed805d04ca1a0451c824a8ebf49f47ed875f24e91b8e32f80df097e1b8c87082652a8e22cc43c8c1a8dc70afc13f875716d91216a2f91a08877559c48e80e085030a04bbf43edaaaa3f6a0a9c0650502054a1f4c02f01625ca4b4280e081f75d14b81940b2ad5037e07d83e9145e03ec1f4843b1efe0fb484986e32356121406f82a72232550c7ed81370e4646ec90784fb154a0274258c20d15fd037e06f86e32356121407d83e907da057c5c684690a5a2a640a58723130d037e37191ab090a11dc84980fb07d210ec7bf80390c660fb415180df111622b425891a12a421e568d98659114254f2258c665098a286a242c0fb07d210ec7bf9813138e46845e5847b11d910ee16b815101f90fa607d8ee109620b4439191bb090a3dfc37191ab2ed2050421d847713964684a0692430b720a1413c84ad236643842358a6707d21b4c88c4513a81a4c349c3448585a21c8c8dd90cd009a38c424291191cfe098413c91ab0d9a3f6c8708db914f512c607d88ed1dc21b8c8d584b11efe050407d863321261204526851289631b8c8d58ee1212600cc07d82d701fa04c40a48fdb00b612c423b8795236627f42548083009e21f407f87231292030c8dd8d8b22311e5639980fa896303ec16b80fd0dc646ac77084b10e660c0c4fe8b748dc71cdc07d451380665624688448582aa0b5c07e443b92d64684262847d17950fa63398219262e1c020afcb8d0a3e2e3a07dd1b901f63dfc0af91ab098e0fa421d8485013a) (q (ReplayFast.packedGroup 6 0x4fb43498dd480ef01dc4de80791831316e12b8259053a21b431a9506982b305469e4c57a35e0bc47ea4c559fae3c1c15a8fae98a33dd415a9086988b42148c98c2b856a3dca614c25704b20064adc4c25960e2cc415a91b505e23f5a591cb2321b92a4e54990dc9847422c1549112982b3054133826d1d19307e8da91ad211a445476d90dd0cb23f7a56dca1b1fad29e666f8a79109e336a50dcfaf05523f02084c65904e656dc688407d9d5a49d4738407780ee286c03e8cdf15b501de03d807719be042260ccc5710aa317260bcead1dba0bac7384c0bab26327c42a8ca6963f0b9474e4abf963e216c6058abe963f2af41058b1e982b422c76c826521b5304e2a894ba981f466c76a826d21ad302e1078c56973b302c5ce90df05c2445a605d10d232a0b9486a4c0591d6186cb2088450b22594a5ffca050a7e5d425efd0db207e09c48634bd99b8628cc22a4b9d85de0ba485e49c58d921ba44b9865f2115146628c89c50a9911be979869308d611bc2a64b45898a4672598d08f05e23eba591cf39056a40fa583cf7d05e23c1a2e6c2df0b992bb68d28ae7a1120ad47bb4ae39e7204dc7dc4907920e131c2618f7495ab49f434495a91fae3b6c02d84fb0276508a569d0d91d3a04ec7dc4acf959e437c85e82eb1f712b468d3911105d60b947e9927d21b12b3e5678db905ca3f62567d11705e23f02565d0870552443a561d11105524222558d1a705e23f4a549d03f055242f2548cb81175209145e34a8d841a2c1a542cb7d10b62e02540c85517b907160588133038929ee33f869c94f3337c66c4a7599ea216c6774a6396fa21545c14a5f974a21545d54025804a297407c4a5994b2217442a8bfa94b32fcc4298bf694af2dfc42e8b7c94a32e9c42e8ba4949f1de4b164a4d843a1b6479749c98032004405447cb89923ce23bdc6770ef61f2c2c589c92d66183c6564a39974a216c5d4491d923a217442c8bf494432b44567884d1595287e3cd92b2943b2a4442d8a8c94372a4c548884d151927ee2df9216939b1e7c95949cb8c3a600a4e4c2c52a31271e9e181f0934b006415046c58d0619b43624951808e56fa4a2c1a70725250e5ab8107153524765f9885b17f124665ef885d17b910ee058843a92272a14540885314f1078634081e091db23d43068825105259c49fe40e995525f5455640e581ca000c07448eb8b2e179c41f48e9805e020a468c7d30f9a16ec33b83650f1d229e2c785910d265162450c0c908a922769ae885b10aa2ff2447c88f19d2213c673488f90b62154675488b91162fcc5fd884d17f1222eb9c94b8910f032477948019556217455447e99cca3b6c2648ed48fb74aac97987d30b1e1a4a3cac7cd28261e6c3f48a628ebf029c05585c32f791d563648b4a8b1311fc9ef44758b12315442d8c5a80f31d5423a8079109a31323aacb1f109a2c8a335ce211c2a156c6bc46518c662bb442e8ae88c67216442d8ae68b13216442e8c5689c711ec52f44978f6a45b2223c6650082111ca05876687e3197ca9f89d687db11fc52b439d88ee117a14ad825233905e610e921a81c308a48ce40df81c21c8c07082952366037c0bc80df052a125a06fc3ed01be03848dc82952366000432984bf073a3b84abb8283008e438433f872d09ee19e492197fd0546446436592370dd63f6c4ba814b00c225a4b6580a6873b037c07091b9052a46cc0008f7f0ca600bc1ce90e107e246ac0a097f687e31cb4070439d81be03848dc8295236600047bf802f07da194c25f8279073a553c44b82a31fb644643d186cb2d5d0fb614a91b301c2424c1f689fd04ce0fc21f6c0df01c246e414a91b300023dfc01c82b5097e5e8c458888d01d21cb44e64001800219ac0bccee12aee1d52000c00121260b3c07d91190ca605e477095770506438492191a10e5a46ac23d88a707d905e60009093059e013425f839d21c205e48d584e322e105e607d9119097e137c8d0817905c639fc7ed44e380ba19fc93b848112ca259c4b689631222220cab8970330460dd48d0902b229a0d649c3439d80ea1a3413c954f04b6490c7ed805923425d14b818035122e2214041813b11a1000607d91190d9612fc15484e31dc255dc87082672aee438433f80fb22320aa436586530dd625c44ba8963115a25a452882270d3a00041ce93ba89c7194c25f953f1a210a5639380e084970aec36c987884670514ab240fb8db21b8a070c0df097e46ec07d8233145e3b8412591b3052a438413684e31efe18cc017843b1fb6550cbed81792af2468445b84dd111246ac0a080e0887700bc099843a89c719f477084bf09d24684ba2865706ab0d54b814295849646cc07d8233145e3b8416882791c62490c7bf91a12e8a18cc32b888f149d08ce07d80df21260a5412591b3046643843288fdb2a8644641538f7f09c613a42c491ab2342245423d896d0ecd1946849824b236608cc870826701f646ec06f84bf2ace22dc44489110b123dfc31980392501162632c84bf09c613a48d591a100821622119d1bb049646cc33e90930cb20a5407d80df097e08cc88c82a71efe138c27491ab2342010423d8447121e24544a4896d1b161a7c7ed87db13f908ce12591b3212608cc07d91bb2a863f6c16586dd1efe194413e95a90d22146439b91ab09f622845bc4651a366037c25f8ee113fa) (ReplayFast.packedGroup 6 0x1c6c79747bd80021734412867714a2019c549809514b21de44768241047e003c0088129107a1cfc3e5853f0f7920f639d86bd168a1ef2033c305000217345698abf15c630e45678ced19961c9c396883d20863174033865098bb186c0238a1f0ebd30e630d80470432260c65197b70f36287c3e9858b0ebd2b8e56990c880cf2ce4033826b15c52afe1518abf186f025451c4ad3860a0a8c00085cd0432209433b8a51159e2afc023962d0ee61de4919906094a3209410c8a0523e2294255fcacf0e4e1cb48218abf21ba3ce485e8ad31d3a4364329802f016a1b2c26396b0957f09b46754a05812a297a3f0c8250ef260d22a6c54d0e7d000606f8001057e03ec10e87e1029205540a897630e7e1b8c8408a05157e2b948644abf8dba030c23a8d05157e36f475e88eb009e53bc56dc4e701fd2816061920d0e7e087496580ff009e2afc5728a04957f580c8308c5d10d91f8600082bf0609138e6198c37109a30e2000c0df00020b3c0269645104a39fc921908109c605540a887cd0952328c23a90431af2303a271c00101f30b3c1824067a1b2459c13591a28003019c393872d01f246e48709119212646cc8d586cb0cfe0aa4133800109c62db491b91a1060253647ed40f980ce1cb439380f9029205441808c1530ca32f456d862118650d5607e84bf2aaa510460a8ce7009e0d5207cc0670e4e1f84671879b01f2161cb6040f980ce1f84393872d0e2a1c646718f1701f230543cd8587157d03e69858f2f0046005407c4ce397be32b604a8a568fc3019c3938bdf13111626b1292cb0c1a18e4a8e85eb25c5019e03380df812a037a033c067029205541808acf03ee32f4310846f812a2e92033c7e1060a407c39d883300ce302c6568c1880cf0a8c3f9959f104a1ddc03385452c8616240218bff01f211bc06287e50dbd019e41287750eee1fcca1385890086404c05380ab004a509400e806300ce170c2f387e519c5407e3f088330e7e407c864c0951139407e35e901f30e228166538989812a298a3f0c7e1029243223f0c30505461f8439f8989140a1fcca5688252616182cb21858917fe43265678a51812a2942502c475195a328a4c4cca5195a5ffa3f0c3050e765da48308a050d6a1f843288ca3159e33740a28a932ea22624a6b47e1a95a4c2c3f092fb0bae1b7c98994e9004603e2502d0c90ca2328c5678cdd140a051454950c9a5f651ac9ce5061812a2962822ca052ea2500ca6b501fa59620943bb860d0bd6509c276500da52638b276ad1471eb20ad4830490797be329c39d9521120e3b52800c79b10d93fdeb398dfa9f9f0544021961c9e8f098c8b54ed5a03e459a719d10122d60aa48394e299c523b5a66ed0d922220b948d34cd9868a46a2653cca73096431a653cca704ca59bc8394ca79d1a098c7614c6580d634a2120c67900aa08fc17f8240963f302c565c833194529d66dd8d971c2a3864223c47f088d21666dc8c648c4b194466c852f0a4a29d442c8cf0892f331c5658cf308fe5c0c48a896d0d3e189433e849695273ab458f8edc80f3086403c4355998e2a4c5658cf30cfe11fc1aa4bdf97be329c8b482632115336666e885d10b23362714d08904ca4362712d08f0552445a700d19f21ae0bc47e84de3801e18d412d4ddfa4a64a926eaced71cca04dc7384dcf9562436260fc97112ea230c456807d183e413c88982730451307e60f8d11211e49d47d74c1fa35e49d47ea407d80fa3b724b9c06b2b75162660a858912e646748cf8c791da925ce60a82290cca22cc43c89731b9e46b423f8c1e9b9f2714903911699bf337c7464acb959646726dfd1ad22260abc7bc4ce99b72466c632c4811da9241e483919d120e3192665cce9199533466688c0e9ad335a48cc919b1eea435c76a8c0f19f135a62548cd118321c746b491a3021e43647bb8657005e5e4a6b4cdb92ac1334625487cb1ad2333e667885b19a135a66dc8d69234536e623d847d1db12ce659c90c69af3335c6b4c10f04da436266bc62108f6336442c8cd69a7b55dc3938cb89a2b34549a68cfb04ce131c8464d15a35a131c7bc4d039faa099c7d74cfb9e4e099c7bc4cf9805e5fda67acca30f5a32c2679c6530cb24232663cc232359140e310850295b72a4c56d9043198e0b8c32c8ead02761204bc44cefa34642241398ed699db00146b482e31b75306660c885b109e3162675ce7105c63ab2674cce91f720b847e04ce985da0b9c85e4ce79d1a3b6c66fc2a91d59336e66a9061065a3fda66ac32b06864032665cfcf21aa0b8c8864cc7a09e40fc1718fae994f329c5ef4cbd958646924b9cedb1dba25cc76c4589a11a423c8458e8d0b12421a65cccb921163a3413a9072997332e413782711db132ee61c8855186511be41287750b922b3c2378a4b949621545204cb9a2d209cc7614cb7a35e444c1758fd4996b17842f393a32b4656a403280a7033a12849d64cad982a2ffc5674caba21a4214154919288df11bc7974ca784d6099c8394c9f826a04fc7384c9b9efa3d1c1758f06991b096412b8635001e08f2645c465151531f67be8f3905ca3d1a636c0470aa60194aa692168f97303c63087cb21b92d1648391a5168a3dea632c4c51ef5318e8ce8f75055e443a630cc0f0fd209b48d684c91ef131762c8965c986b30d46198857186d01e63cd94130f9a))) (q (ReplayFast.packedGroup 6 0x4204746865f1d5a1b2c4ad81f7000209fc93e807d119a21e437584bf060259f4711495ba102000413f927d04361c9c2e4982f19ce256c52bc09514ae2b94531495ba102000493e8a1b04fe0a8c39d8ac30d12086c71285c909f6256c82780b905d6121444a88ff0c5620bc7118c0b0b125dea4add08104de38ca000c00101bd24f6a8f8828907b0bc436481e08f871694a1446ab93ae0174ac142c581860b14604418f831e1622323c82512425282275c83f2de64c4a266d2830b4a161a03fc47f301e5c0a000cad300020c0c03f4377a222544c7bb435586ea0f348a340d793ae133493b407f80fe10d48b5407f80020bfc27586dd06aa07dc355826106ee373490f873f0c8e1b1c41e8283127a0174571867f0ca61f0c0178a5f0f6a1a744b3896d12b6220c0d9807f01ae036ca8087f3113a01e448e4a5f805e194c02e8dfd1bf62b7ca77813f296611dc23f916509b625aa3e1c6530cfe3df47b194ff0f861a74598896506ea258c9dd493d886a3b0a41ec1f7086a2b9a1bbc4eb06aa00043558261107a0a0c49e872d14be01745918ae30cfe194c58387b50d3a25944b68963110655c41bb8375166200bcab24b319eb20f347b94b079ec633e48b34ae3886a45a252fced91ce23b0c6ea867f0ca6017c3da8a9b0d3a0bb44b28ed312c60f349dd83751d7524f600086ab06aa13ac41e828305fe07dc1308a5f15c62c1c62b867f0ca624f43da869d12ca258cab8837106ea30ec4358825283a194406b891c95c704e454d4a5f9db239c47618edd0ca6017c3da82f1196120f617f81f704c23c6c57381f718aa017c679867f0f6a32c434e883d12ca31144b183cd27760dd476a44eb86aa000417f81f70d5609842e68dbf05062b8c88a8edb1ef645ac02e87b514be46d439691a5090213aca644a5f85ca239c54d882f01ae297a571c35500020bfc0fb8435088f111c7b14a759cca0abc75645818f6a53fc223c2af22010d5600082ff03ee1aac13080fd097e0d5436e80fb01864884966873f1812013c02184e10a764f6c58f84470b023b6a223ce01166229d457184471fa92b8e17682f1232a387ca77458195c63b6473882f10ca6017c67a435580020bfc0fb86ab0b020d540268e7e8b03000417f8c25181203042c084351671309617f8c1183ee10d47194581a12202540f481990b011aae3558ad3886a431a355c00106061aaa314c8830c511aae00086ab15a63dec1448edb0e761afc8d2814110011aae00086ab05fe07da5f1c14523491aae00083030546000439d87270d552b4e5698000973b00ccac389d69537025454d4b2396463ddc0998fd29647050409d8f0695cf41cc15a8f628a130a8c65e85091c492b8e67380fb1db914260aa850927b52b7e8b687c322c52b4e144828506060bfc39d87270d7e07dc3558ae715620514400c09510012ac674682b51cc91aaebb486c10d7e1aac64180fd0b12328c6829615107e16843c8862527b62ac255fc0632455215e023962c9063215c4184a8188ea4becbff4025a8d60094b124831909631623e1c6c910620bbc0f0475f8f861f249c7875e949f0a8c07b4a1f83a23d8a4c1c5db191123a602e88e88003000406f4139993e3c1c09c8e649233293c41248e5abae56b4472491384d245aa483c8f50f0a5032476ccfb1e71223e11d82390c6e520241ec2ef05da518c6e68c548f7b0514732477b8b7616fc44c471b8bb231a2125c5d927f908160f4863a80cf06e431d400180ce0004102871b05760c143e582bb26ea490c30d821d0f364004bdb93f304961c743bd471b80021c6c447800100ce08143e58f17043a5edc5ef4205800243220f3c5db28590006033882500020aec33b97e3306a5ff4125877920c24bec2c885a5037e3042000c82500ce087400081e7131200064128067043a0004102830126ea1b74987890711da47c451b87bd168a20f4a8e946091db025447649078e76055c60a48ed860207dc5918a5f11da1cb40a78c24840b000448382050ee761dc84842058e4e1cb449f87731a2a188456f820517b9241e0008095111e23b63b9890715022f8a447c73b17bd20f6714934d107a099484684c71e4d20f676d84c71cc91dce96585eb2b9107c60cc81f080cf019c3b9871a80cf000403385cd0602490cb5981f718c604c410c8773107a3c543e597b71b7e195c61b888f0e5a35a4aeb88e58cee1f32447cfc7029e2b3a41ed6b3060207dc44e888f01ba2d1479c873b02ae31823b9c067060200042e688250e2260d41ad976c80cf00042e680670d161c6e04a8a848d170864412898903cf47c4656406780021734033868b03ce011c03080a70ee6287c3e541e78d1600042e682190ee6079c393872d0e2a1c6478b871b04824ec43e5c0951239079e3b9868b00ce00042e682190f962e7484881e7107a3f1c39d80792bd22c3a41ec651040a24723e5c2191306328cbdb80788ee71a2c864471b89ee3342345c0670002173410c88250e2219dcbf1868b008e592c030962d1a62580405387730e3648cc9cd92fa8e3717043bc85cd0432244c01580cb11ca4ac4095468b8002173441297e3060a0864345930b295a47c4305940d0e361c9c3e587bd812a246238dd2fb0b2216940dd8b0e8d1700042e688250cee019c10c87bd0e4e1cb48308779048208fc254800f0022005c345812927ca) (q (ReplayFast.packedGroup 6 0x3b746ea80950c0d03960008025112e31d40fb876918524a4c1f6844701ca0c1439f813102aa152c2a4811118aa3c6c22f823f18a1111e346971887db18d431b89a504b508fe23f8cd309923c9c1398139affe1eb4a584111912e04440aa81571561044644b92210ede2ac403295a9014e028c2e0819d275a365c15a8d4681cb00940008c750b9230a4949821b0d1260bc39d8e23060a03660ac977b0632432203ed3b90c7501de023806512a25dd4053402580fa445400080250b9a09e407291ad02220c0403b868d2aee553c716872d04b63b6c8d2800f1646120411f865107da1e7c3bd87d280ef0444180807d000200942e6911501ca46b470d8e1d04f21cfc09c8edb01b2262c6e180770d160a5613a916a827301944a880470942029a088c07d000200942e6911501ca46b413c924302721a34abb872d04b63b6c8d2800f090208f411c9479022104e60fb80250002173413c924318c601f488a80e5235a46d439f829502ae152c0a78edb1fae11fc1758095173d039613c87270e7646d48d28d4505462b5203ec0e50272000401285cd04f201f4346825b001e38b4aa783010e5a2c8c52b823f92322002072c139000200942e6807d2aee3ab4365957704f2553c73282a30e4e1cb476c8dd51dae194c26386eb12f2223404a80e48273000401285cd04f201f4346825b003e003cabb821b03ee490c6a2823d1b7e29d4631863708fe191c088c72d168a13dc2548cce80fb01f400080250b9a09e418081f7248635146df96b318c61cfc0ab854b029e29d423f8111186e333c2648c9a822307dc2e687e1088e160413a93d080fb01f40888001004a173413c80d91316370c09c8077847e27ec9b780772f22424211fc001004a173413c84971b8504e60008295004a173413c811100fa03644c5868f05461fcc412868b25f62b8c13a8139123201548b68f6322ca579c364847f28a504e6bf18a59143e405a06cc5cd01b204e441990c8827301d409c865081b31a2c5288cb704ea141203ec111000200942e682790e7e01f40328951008e029c63685532b4617040ce84910c6a1a3caea823f2d0607cc4188d0480fb0a541518111000200942e682791db2399403e898b1b8618fc34780d9092e234473e81d1212228cc44e449795be341206cc001052a00942e682790546044476c8e6500fa262c3478dc31d5a02d468f8edd1a42209497d97e31cfa424401b81d1034a377c52c92950ef61fa203ecedd00fa305c4668a51153621e451c80d925490fb62548b23168a13dc56c4295804a00041f685cc831f09e4aeb86352b51044601285cd00021a240c785530221063e000927d0b9200942e6866d0d1209e410d873b1c462c8c0078ad32e622094a4d937f30ea2482088c00124fa009460b873b1baa2a6a012c025222a063c09881510292055476d8fd7234a18840888303000205548d2862102a23b6c0a48fd700b604c4180868d04b64694bbd84bf0e4e46b42408537125e491c4409703233a490c846803304e6020a088c05b017246948da82eb09f6044444a893311fe14d42998d8b08ee11f425f82952359063e0c782ff004a063c24b91148a1f09c48b54497859e42341518001092e1c9c34695770e5a553c8d6825b1db646947eb80591a2200cc13984810276560a24bc2cf211a0a8c70d8e1d000246d424b91ad0e7e19f42848edb27463f3c250d5a92b46067425092948a1309cc08487ad2ffe2a0423a87a70f49125e39d8ad523490c66306949a831f256c000818f0d1a096c13c8c10831f00940c7800106320fb613c8304863303f425f81f70e7e609c182826104fa125c76d418f81fa000410d868924fa1cec39385c91fae60bc0c791a51db604ec56940f7938a3b5a012c00107da55dc3468703004a086c39683190292262c05f897304f20bfc07b850f0e3a07dc07e804f0a12308c0c7885915950c661f6872d000255dc34680250436162418183012ec6096412d800f00e25dec590818f158659146a582390c6e1c7c18c87ca958707dc6118cdf158612049498acb9a0a556453c45898002162413c8c248b130fb439680010d1a086c12c825b003e59f42c48a57a1924a4484849c59ce23ab476c807d1dba60fc6c543ed804a000439f815507da098413c827d05fe07dc07e982719ce12fc24b43ed804a1cfc0aa800107da02fc5ff8bd918be262665c898887db009439f81550002295c16783ed27463f3cad495a3008632d40ce84a126de5a0c682959f106320a42ea929487db0a8c39f8001138a20c4572967d097e137c9858acb15a246bc847919f04e60fb2572c00104ae2b7e519909090630a8c4e288312cfa12fc26f8a0515a246bc88b919f0ca61b2c60f86ea95a31b2456f82eb1faa2b447d74adfa09e444c568c27307e120c615189c504b619ec52f8831235e423c08482732f5d20c61518ad11faa3ebc0848273106231e2568c2a305d6413c88981090f6a5a2252fccb9197527167568ed900fa3b7460b86cb119a19f443c88ff138a1c343f9882f1815295e012873f02aa0c124adc00f1ab50096000827f0d1256a44ad81f714be0094393800104fe49f410d85c914ad0096840800124fa1c9c0128faf04de3f2a012c301000249f42e4827f0d12086c39d8e23001e59f40128ad302762b4460597b719452b4e3288ae501d302540744a5f8e4e) (ReplayFast.packedGroup 6 0x485c2c5858d0a6e53e46748adc8b9b142497992b281d3063c07444758ca21464830418f80f2086c0008303031e38c40aa815102720b2c39987230b9a12441048cb7182e09cc54097ff273e11d22e6c0010e4620cc00087230606063c0a88733059638c42e68c0b18321f8410445cd80021c8c03c8303031e05540a8873305960b5c718821b0dee4d0c23184a90b9a4dbc65c8cbb196e305c3de847f1632083462445cdaef6095a0c7c30300f2086c000868f0b920c04399873703ee200442c85190d9e124423a818f07da1732367cc0511d6186ca09879b0bb217ac36787d506fe14249598795253a1c04a0d975306cd1f563ea82592b46095cb2986352ab2003c2dd941b0e012166181868f060220040fb80010e6601e442c8d05181630640c78c29095e4dbc65c89cd1391216683080010dde0c0c3478301100207dc39985c900f2086c71b87cd0fa6206c405858b0b1a4e94418c4350771200600087370b9201e410d8c8d248620c428c96832dbe2002418c00100f2225c0fb87331062302c0c78c189063000403c94ed112e07dc3998d010922063cbff48018ce6323438086cf2d051fa631e87008ee71bbc3b947e1996e09cc60b42098fc2423a0c7ccb70a0a09d41388c17031e08243f0cfaf05d6413a3edcd4526da60d203fc4bf09d201fc3ded19f1fa20bac88747a59f820a9c7d7457d8afa3992224c03508911dce95587cc80f301e4347c72300011a2e04a8a088c4b18940a187bc8cdf0d0c8b34667828e5d42323c41f0c7518ce04a8bf28c4b3ddc09f8ed68c0f468c76b847f233116262df8049094915f675682a71d1911066268855189110fe0f48a8a827310fc220857c80f304e400080790b9a19cc2c445cdaa861724369821d262621b22c4c589000201e410e81390e6629cc181900117be11d22c4c0790002550c2e482c102721b4c10e873714e61b7458f900110da14546e785910b424c4cb4386248a6f1b4c29b4581b00e214c42a8ce4858f0b1c33986d330f104e600081390dee432209cc00100f21b4c09c82c10e021424682413980021bcc09c80790da6087439b976920c21f6c3e645378fce4e9209cc7330001029635f86bd014d01e609c80a500020b4451780790a6e160439987370606490c60c8c0b0952303c66e8db914f1160600080a5027201e429b82d106063404a7640798e661cdcbb480788a6f02940008a2f05a204e429b82850f9a528c2c0873718162a4c66e9493028a50bc50e45818272029429b82850f9a0004168867304321de4a5080170dde1f6a29bc0a5000228bc168813904421ccc92194ed0e6e12a46808a791832303c6dc8e9308fe468a09cc001014a04e41688a2f0ce6086418187330e6e38c411e9243095212440288cdd20c229cc23a891d181e335c6134139814a000439b81390922162466e41398e6e28bc0268491159e337454980bf0c420514a4c863315d1029609c83030149140e0028c3f1a8d029609c800105fe1ccc39b81f72ed214dca7c8589014a04e417f81f700021cdc29b94f90b02000409c853705fe07dc39b94f90b125da428145898922160663e86210286154e04a8aa88a07302c52586ef0de64bcca10850289233294651849114e514de29b855300021ccc09c82ff01fa0a2c9f694732ea114de2a9813905fe000439b853719ba535432881452aaa2a4a2a9c0010e6e5da4399813905fe2b3c29b8553014b1e6c14585090fa602944534553959e0004a6a8c0a8a6f329465186f72e8629ca28cd39f25f5142633786668943422c7bc82a7222508fe11f97ff26262a02248ca4110ba291209cc001012a04e42488a848273000439b8733027224fa24bc2d702920c12248c09514c6217c539823f944e21745154139812a00043998139182a052c18282d711da18840a18aa882732b3c0008139197660ac5118a728273000439b8733027224fc11f84fb1a063ee211fc0010e661cdc49f8a050c42290464c8a730a2a5fc46514139a1be46bc133908e81bf0ad47bf40018002037a088c1ab17390366a7f8f78804b2c8c6ea401fae4a50ca000c01f0002009417f830301b2257c6e6849081b3000400f8303004a036425080d9003e0c0c24840d9803e0c0c3b9801f05fe0094000897d0dba0c0c13e827f01b2097c007801900e20a84906863720c2432439f92cd127a146206cc0250002007c17f830304fe18f434782a1019a41843e985932d85007e0008025003e1a34806955d2a9e1cb4223825b2a8a0c0403795f52121007e0008025112e007c846811102620c0463a876918520fb47eb929301b246b439f81570a96152476d845f04e604e48ce40d980020094088830118524a4c63a8ac704361a24c17873b01b2388a088c01f236a00040128897211a0c1415182bf022246b433e8509047e039695b9090803f0004012889701ca34f4346900d2ffe306412d801f14990396072849700ea14dc9498075004a0afc18081110002225c4c44537804a0afc18081110002225c62d8988892f009407282bf06020444000823f092e128695b88a0892f03941808025057e044411f8491a66a424218cccb9183108fe0008025112e370cad1825718b63b74738806f14be0bccaca8ed28223000410d868924fa60bc39d8e232b661724007801b2526492c0888b2315a651aca4d83192a3e2d1404a8aa28223)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x183c95e88d50dea200c7a1871306ea0bd415482af1e3d2166284819d0f3e0c541c985c325aa4ee41b18065249e1afc711484d833254a234bc0951419181e04a8bc283f3213c1f281f88a13005c0448881012a0f94581889d03f314245e1409f83f23082044c017013e02240ff83fb812a2daa11fc1ff16a902260ff83fb109a027c2fc809507ca42443038b6701122d8c97b823e81134e0c0448b3718024c02303d091012a0f94303875306c64b0496a8b5a8c0f02543988b530c0e2cdc5ad987b1009181e2e1819d062a1e7c92793b90726022c71144f189ce49c21fdc63b013f005c04f83fb012a216404a8a171432216c1f289ab269e4adcbf58ac517ae10145e48bfb17e216c457543fb813e005c49e409f813e181c1fd92b707ca083c56288d70d2d0fee96385c32c0e06641fd80950fb221342fc820f269e4ef445192d72812270c4df8a9f080a2a9c0b5817f06c629840308797100a16ac01597c3014a26bc4d989b901962a943e8851f0d4625543cc879d15461bd42784607961e027e00b83e5013e26ac9a7970b29ca4adc2028b29158a02543ec85f908ea16c430396130a462fa498d8be48c0f02543038bc4813f0fec04a87d9109a17e41f2820d256e2bcc57a8b2f15f21e5c96088050ea626cc4dd92bd1216529c21b8afd07460e7c49f8b0515e22bfc9f3809f15f524fe08f925d0b464ef234bc0950d2e2aaa49ec0951061161e2c387cd06c64e6a499cf55056a4172497c09517ed24666e98bf291db02545b248d18bb64cba453c09517f92256bf58d6691034b1c31d485fa56e2d9a42cc20f155d20c61068b0883075f442c440178306005c04a8a09141a2684c2c401783061e6c04a883110b2170cb7e801710c65c5c9598363288a3c54b0589a090b318ec418d86f0305005e00a80171341206e10f821d07c520062a885bb31091f6e04a83fb17250e9e1d394190d3201ec4cd88c104ed060e0c186cf030620043ed93450fd120060c188010fb6250442e812d041a2c4a400c0950306359c3ed47e9812a07fc5b447db83061d6e04a8bf4830725040c18409812a2fcc0ff8b6683071f6c9a287e90b661f6c3e5809507ca48d42048b5b074656445ab840725de10dc3ad890516c625640c18089024a2d4c34a8699133216d23f4c7db268a1f8604a8dd28fb7250431d47d596661c4a3dec63529491d8e692839f07462dfa1d0c3a115ee0e5c57c455d8c0615722d6c2671d510e861d083ab1759157622285ad0ec626b42ae46f38f3e571a367c09517f11a3e04a8bea8ca302545b44607812a2f2498d8bc08b9b02545b145c9812a2a522dac09516b9162604a8aa0831f3cb427b40f781ee063a288c0952da11426402840b07424e021c7c7d90f260e3c5354317862e6222282c5af0eb6138e2ff92ea894310245ad4497892e398a208c41116ad125ec088eaa88eb025423a8b9e89232e9c5fd870917d111d604a8bd717a62f542da8bce888310245aa4319827613ec55242998b465e3a11fc5ff0eb616bc4d3420980b60a6207bc0f705520a9c7ce4025804a3c3c0a08fe2831f44bc7a882b520b103de85882af1e6102ae32c8a6f1a2101e624095831a21009609d81331f2100060008079004a01ac93e80f7029609f4abb95a92b461a4418287370df202ac0978a331a0904be09584550196144207bc079004a49f400080f70e461cdcbb4818f131618d431e820900f200940c7898b0002125c6e187370e4604bc07b927d06321b3c7068a33060217aca97812a831f000439187372ed204bc012807900d6086c18182ff047e341423a86252cae28cc12f86350d22063a11fc2ff03ee01e4000812f01ee0094aa1927d0a124fb4418818f8e6e1c8c4b9947327ca1c02097c0f7004a0004aa1807924fa086c39187370df229cc37786f32ed207dc097898b092e1a442be84a129f212040c79559041332e411f418f99721102097c30300021be407b80252a86535441881f681ef01e4012806b000219cc1688279047a3234aa7898b002218f43488305029e03dc3808791025e28cc86440f784f20b44a76898b043629cc957906081d333a4303407f9a0a2a0c4cf402580f200040c7802500ca03a413e9577145e56a494695a31c46172431a8691060a1cdc16080ab047e01fc65140aba6de02ac2c480a281d301e4012818f000209f437c830480ff082465b82710a09009600085cd01d21a3c03f87330e6e03dc01287d5059638c42488c3527a21ed428240f7831e1734328807f80f20004347818f0b9a03a441987330e6e1eb407b80250faa0b2c71882d70922138c60b807f1a92096c3b9c6350fd112466778145027a39c207bc7330e6e26f4510830505460b0416880f7196e09cc10440e98b9a063c03c800104c209fc34780e905fe1cdc2488651004a1f541658c170a0a1ed43b940e98d1e4004000873700f209fc9f6868f0b9a302c56580e90596295460b8cb708fe1ef2074c5cd00021cdc01280e88fab3f5476c813b234517362e68079043600043caca7320c11dce03f80fc8b9b063c00086f70df203f43b980010df201e410d93430dde1bdc0c787330e461cdc3ed8025154e172465c93ed0b9a2ae455b851722922aea3b9c0010df21bdc0c780fd000201e435f86f903ee086c9a186ef0dee063c391827927921cdc53985c90b9a1dcc40d8025288e) (q (ReplayFast.packedGroup 6 0xf3437c8a3705be169c8fe886e95a71f9c3d48641144209542398a370b4d0bee1f982fb06092b461f982fb14d70ffc1824a378b36567c39587390d25202e1f982fb0f52190431f863515b206742de855107264a542f1830514d61c861ff87212ed90fce17d9091033a106c0b042fb8b7a5044996860b161a2b44569930514a2190c3208a3706020fcc58986f705f6202c7158db705620a946b082cb1bc9202e5698b0d1626182c56c94433036202c3208643146e2b4418086f705f64c141f98a510aa214dc8a1845305f602541f38ae49627182c9684b0d82fa2b4c982860b14a2190c320863d0c6a2b642a88a3710ca0c0439a8b1308be0becc0d880716321dbc3718b0d1b1a36ac1568d98963337449d28f2095a7182c31a8ad915a6204c40b8577303605f493c8b138f52190c320872b0e721c5c01582552ced2c1e583903905d63e9a583c2f105ca3ea2569c19d15a61a245834ad395a61a340ce8b0695a74cb40ce817d16262c643d48ad1260a182c528819d0c86190456c85bd0aa257542d3869304aa00ac569983d30352b4e3a9881d163a1c5c5694b1d82ae1cfa569cd2b06021cfc0aa8ad296331ea40ce85bd0aa22c64ac685a696330674589c691160f1ea4575c39507760e4a574c09516dd2b9e67f93731d423a4a571cf27211a131c84442fb85f62db45c98b8d172a2e645718b8a95cb2dc45da8bbb17622edc5d78ae38bee14a487d4adf84da3c7a56ece6d1e6a09cc7cd4ad98c160674b0b4ad38c362b4c0fb8a590b0232fcbff80dd044634e2569cad315b10fce52c83f3197d2b6630c861b05f631bc5c68b9517322e4c2fb879329112b561d483ad16fd2b4e6db95b11ac12b463bb92fc959f59449c64acb855a3ea2563cac71e060adc7d94ac785660ac478641af835e3a0415694929113222451e495f81921b7490685f08af30d6c2bc4945a70e5c4218bc609303500a6009802902ce25120d0c55703420c5a4a1d00b12be0cfc1948ff2820f250c083810b16c12b0e9938692956f489c7644ab19d720cc47454a95812a2eea528c5bd14a12a4e04a8af8951b02545554a85a1a6568c7684a83a1a63aa413790489503432c8c0826d1d8d1abe31f86af0f3a5e6a53ec6af2dcd29e672e8e3f0ab6361a53ac0932c7129be04793b494d705f40b44a5f86de059c1b44a5d84c63a6252bd0af231609bc77c4a51941a3722526cfcd1f7a098c7db458f8b1e57e2525c5f7291129166358aa6874f09141d34a41800246ca1d2c3a516f928e6000914c945b1fe477d43a597ee2fd45e18ba5074a2c0a515d0ed04da476a513d7250375212e3c9884b28f923be31c8324882b096412b863f00360c921d2c3a5082a23bc9df4a23864a450225dc79f0975287e1b78a1f06d52886b63962e8af30d645a88578943f0d64c044a1d803637621f9c3f30001286600b922c942b011c022836e941b5f8c42b81b887e70fcc0fb4a0982a206e227fc4ff04b5281696c941d060903f615180fc93f70c0420149dd8b86066430e93350f3e106c53b812302420e54015880103025fa24edc4a50b424eca183c5c303260c1a4e2c6f9060261b24e1c19925a6265c0c981b910b24c8236ac21f04320da20e3c19925a6187436a92dd038d150e007801b0b5112ee40083948353150c0d485a3033e12ea0d4c11f25a606a24dec41b1379269e20f89a6937b072c00b93e2935f3dc43d98fa4935b46c48b843f780020fdc0fb49a78c2631fcbad451990c214621f4c13307d126961338a7c8d9f1b3c965453d8b2e14f2478c01711e1263600b934a827304e4a664989802e4d5a16ec01705b90e8604a83a0841304ec1044505909614124bec131161d257e19e8cd48f4700bc3d1495d8ca655aa22bc5c108ad254600b9658927f005c680493d812a584248cc0172a9523769828e7891af005c999489f802e51e21b6c01706d90dae00b836a86df005c1b74369802e0da21b3c01706cd100e00b8402912b13a44ae4881802e47aa43dc0172f49216600b9618909f005c4c64721843a1c822d4c5a90309200e31b8a2c8fe3176c58e47eb8282574a3f4c3271b951f6e00b981c8ec7005c8f94731802e59ea36ac19d0fd5071eb7b81c68d9f297495c464b84da52ca2f9c0452bb9161e432973c83871fc40e1453d8b161f4a285c59d0da914263ce9362852f0abc14b44ff8f3a38d223ac3eb13b5105e30589dc87fb192c44f43638b36142a1afc26d2b850bd613288dc83f302543b140019092000200bc3fd002d04761d18b88811312cc29e96ad023a3cb200bc0890eb6005c0fc8089114d07e604487e9011202546b3801705ea022436781f907ca26ac562970b29ca4d3c23a81030d1e101427f42f5812a022450a8a13112a07e604a8a8d0113005c044892f05ea02240fc8095123107e6044809505ea2fcc1f281f9158a4adc5f6887b263507e604480951606025404492b703f10bd642782f52122022442c860705ea23b43ec841713664af400b87db0a120f9404a94a717ba2cb45f685ff25821d4c04a86070b86621c3988257084611bc6ee8b7c85eb14242e180890d161a5c18381990fb60a8c0e5861d2c0e216430387d9002e0f949a78ac5281256540de840507760ef41e0846f14c2040c030817f06c60d7c01580a50196161c3e888490b2e1e643ce93bf0be2097c4d989b70be6) (ReplayFast.packedGroup 6 0x41e47d682ed10010b8e36e80571b2a364ca7783bd20e60adc792815102aa052406195191d1641e47d6907f253e41dc0278ada815b1cdc39a954320f2420c7d680890d1a41fc40082f320ea0ef4219907281130c0402b8303209a126c84180ad05d60b8c83f903d0e4e1c8cabb907b0e263a2c04484810c420a6604a8bd0815b126c84181030c420a6483f84fb01590a66180805706061c9c391907b0e26054474584810e0e022464940ad8936420c310904d017204c483f80ad0e6641ec9028985112624c424285330a6a3a2c25f847708f6604c83b40ada0fe126c82680b90602015c18181310a3641f4389873f204a054481e8e8b015a0a6224dd04d01720c0402b872b0e6a126c83f8713130a13ec175815111261214745480182060c0428d86dd0d1a41fc28a84fb012a2e82346c30100ae1c8c07d872b20fa3c9484182b7085a41cc1de90748a831204329864a85db0b9c82682ed05e640f4223907e89371ce4395907b1b1641fa14ccd950d121ccc39395b31c4641f483f800f00de4a7c83b977d2eae1e7c40040ad82aa41e418080890e6602b483e408982aa0544254838b1b26365483c830101120a6483e85b908c50e2e1679242811305240aa81510952490c7d68d951b263a2c83d921508ee0a642c985b90b7e02241c5907f0e5628a49de8b108717490c02784fb0716319c1f6904d0172362c1758985112612121c5c1931b2a364c0278131043612fc26b84e72ef218ec4959389129253bc6c5904c85330a6425640ad82a2355c6c9838b009e126cad9943701590e2e0a48d571f5a05442a08e8a811305240a8964501123a2c7d6838b0a8341dc94f872720fd0e2eb228d930436013c24d854101d628d4056c193043618ecad98e2327120e2c0564541829259147d681511d161b5c0dc8ff5035a1ce439390830a8241fc31084fb169102260aa84a90cea285c90a8089209a52ac614408982aa12a433a8a1700ae0ab483980171b2a364c3708a5d1026203440f91fd0326086c0aa84a90cea013c39f8e2d2aea1a3400d846d169a55642dc94bf18ce0224b3a871e94bb05542548675142e015c156840320e5285e16782791a951aae01982650d551c1e83e904d207a41ec74587071f59283ea5e83bb271527c654189f104d229724f8ced104ca420a1fac9f1054a0fd24f8d09305563cd206fc0df21263cd415b90b481bf27c406f91b893e30acc1588fa093df428c1588f8e93d727ac4f7913f067646324f7c9eb068e0cb48ae49eba0664044197901c93c3025457b49cf868a0d3c80e49c5938a3fc240dc81b20b527167fd82af1e25206e85982af1e650e0e1c18337068654cc15490f887070e0c15490050656400a3dfcda11b4617c23aed067214a0cbc83c46f9a216463c1578f7087c70a9c841438f8df2015a077c5f90b660e3a013c02713de1a2c04a821d043e284c1f183eb0bf202541068db3041e4adc4e789bf13e206644f5847525820bec3ae980b141d009e013820d0d15009e04a8a7b13c2206c077886513de29dc04a868b004e0054011801d139e285cb7b87e70f7e27141cb840b0f2e27ac21b8901259e27444ff94e5060903be53d89ef14ee0254345821d004e008c10f89cf141e27841d6820f137e03bc4ff881b142e1e4c0e5934f2eda27ac20283e529292a6687a82e523d929ee0ff868a94ef1a2c42a8095043a087c1f1ca1707c636ca4e2c21d0432005401183e507ce271402b4a43a96a015a51bc73703ed27d64fa92a91ffd250e4a18cda93df02544f749e9abc6015a4f3c20d15ed27962ec94c4937b064c10e946c927b02545cd4937812a2d62428c851173521bea8691b2901700048cb47bb812a2ed22a1c1930032150a34bc937148508fe20794ca832708fc0c9893c8bf716c4a6f4441ae26015a16fc47b1dcd08fe2fd8696840710cc00041f785be3c8402b415f8f264c7a02bc095308a56d497880571725047643286f72bc9015e08e8b9503ee21bc4f489e702be2e5c11f8b99088208340ff8af316aa5fac02b81c7170e202c1018b88888321bc10681ff15e653945aa415f93ce1104b8e930902bd11063f989e4823b04744f2823f83fe25045aa411d823a2e6422093453085047643789e913ce08340ff8af316aa19245c2811d101507de10681f717322bcc9a2823e83ef21bc4f489e703ee20bc4de81ff16aa083457987bb2fd6576c5ca49bd937a2e124f2c9e510dd26f651b8b89047e21bc4de8793172a071cc2149bd90de07dc53b89bd041a16cc57981c7172929de41787bb10dd28de5c3882f10de1e5c106839715e607fc5aa87bb08ea5a9c5b692db172927963dd823e937b17e4b11411d8b5e17fc1c78b87081e26f408e929a90df390c5c94057971e279c293852302be2a6402b8b8a901702545c84721891e12742d346fd84d629ea358d7830d6242d4156905c8d630a9415991328c8702545ee46418c161bf2182c20f137d0bee04a89e484ab0874a3f416185f611ac32186410c7e18f40b088dd04aa094c05086b105150956b6a830482c32b6417d85510b7a06749d685e114ee05842f187a90c8218fc31a83ff0e420dfc51b416188d61ea4320819d02c20e5412a8689060a0ffc510430588ae0c121f9cef904ca43c217dc2fb15a2202c982860b07e629443d486430c822b640ce85bd0aa21f9c53b8ad306fe))) (q (ReplayFast.packedGroup 6 0x237264dc2a327d1300e1518c0292a3254402b4c99a5b2015a257c2a3095d324e1519878991b52dc02b4c898546374263fc2a32d1531f615197ac98f30a8cbac4c7585465dea637c2a32f6931b61518e5a98d30a8c9444c6385465a62604c2a31811318615193a498bb0a8cb674a618546298262dc2a327b531661518c7498af0a8cc184c5185464be2626c2a329393126aec8056988b0a8cc064c41854660d2478c2a311e130fe1518e7e98770a8caeb4c398546555261bc2a3304d30d61519270984f0a8c9c347db85461f6a3b1c2a30ec53096bfd805698470a8cbd54c21854653ea60fc2a328ad3066bc08056982f0a8cb9b46dd85461b72608c2a32905303e151963298170a8cb2d4c01854657f25ffc2a31a892fe615195ac97d70a8c6ab4be5854654625eec2a31b992f6615193d697930a8ca824bc3854651025d8c2a31eb92ebe15194ec974b0a8ca514989854626225d0c2a325d92e66151921e972f0a8c9454b958546490a3b4c2a30ed121ae151886a97270a8c9064b91854647ea16dc2db00ad0b461688056846b08d402b42d585aa015a166c2cd00ad0b6616c805687ff0ffc02b42cf859e015a169c2d300ad0b5e16b805681eb03d402b42c38586015a15dc2bb00ad0b061608056857f0afc02b429d853a015a15ec2bd00ad03b60768056845f08bc02b423b854608ea11ec2a3047908e6151823886030c0402b42ff85fe015a37dc6fb00ad1c06151870081ff0a8c07f42a185460a8211bc23700ad100e151840285370a6c02b46ff8dfe015a079c0f300ad2e3e9f4888129e618248fe4b8d800245c25c5c00122312e262f485e30bde0304944892703712e1ebc58e3885fb0bf402b41c9839200aa5c2cb310fa12dbe0a8892696db0c541b44b6ba2d61ecc8d64a81950209a413a90e896c7528c33b95a503711f3e92194ed29ee1f3a5afc0f1161902b6056904b20b60cbc8264b5d854e14625acc095152d2d5600091b884ab1b6432741938326095241bc193106d27760c989dc96a7064cb1e4b5183265372510c193144121360c9884c89d7064c2754179832605e24e5c1931395271e0c989c6969b064c9b2420183260802308c1930c212d260c98c408c93064c3244b458326328259cc1931e591bd60c986f48b0f064c2c34b3183264bca285c1930a15267e0c9899e965f064c93245a9832616a2595c193165524860c989209653064c9e148d983262362593c1932f6d2c8e0c98e54931b064c4c64b2183264f1258fc1932ea92c760c993029633064c59341a78326069a58bc19327e12c4e0c992389623064ca6d4b0d83264e2235dc1930d7526860c989a09347064c4d14af383264dfa576c19325bd26c60c989b095cb064c9554adb83264c4a56cc19324352b4e0c9921c8c9f064c327402b832600aa499d76f2d9a0aa449943f587ea44647aa82b120b92b460d9916a95073a1c81c8269209929ee1598a7b1d96098c7524a7b84de09948674a77a7265f6252bca5721520a948944a5785660ab482a49ef93de2bb251ad1a3056e3e324f7c9ef05660adc795492b94ae24ac13882731da124ae9ac90828233064c0a880f102311fbe0a898468f9f092cafe418f8326063a328c1850312014cc264163864e45041bd83dd009607dc1ea859f12565f4c1e6800f23ee19142d285930fde28d40b18a7714f60bfc3288def0b4a164c3e78d0522e2420c1a5919094f7182c0c44a7783ee487c0f64a35833242441bd83dd00960044193914123ee19140fb830105411fbe193914106f60f7402581f723ee0f343f785a5108d24ae1bd83dd00a6164c2eb92e1064e06240cc892b03eb07d402b492b86f60f7402582a30dba07da1eec32706f645040b383dd0309209e15982b71e491d6e9eb81f68e5f1cbc66c90888e5f0cf41a090a48ca30ea458b43dd86f60c9c8a091f702ce1cbc1ee81990b26191431c818d309a0c5c41343dd83261cbc51a8327004e0dec8a091f70fde0f740b3819b005624ac3048593309a57840cc90910ca20c0432180570dca1d6a328d0910602015c0ff86510dca297604a8b5e946b064c193802706f645040b3819b29e600aa50bcd0501bd1cbe0c98327004e0dec8a08167033600ac8fb87ef07ba1cbc926892b8326167c2cc85f11caa033c0fb472f86f60c9c8a0819923ee1fbc1ee86450c72167c2cc8c772c421cbc413c1f50e011cbe0cc872e87bb064c01383cf2472066c1ee472f83260c9c013837b228247dc3f7860b0b26613402988272416168c2cf859929a6066c91c8c77289a4244397845680d3064c2cf859900d248e4912802a9003083457845358a6a3842383c3a9072e2dca346c68d2d7636c2346c32b068a37d22c6ce111b6e0cac6fc45359b6e0d1472f45338b861f4228cc5191ede0ce47ab451986560d147af449ba26e40242ad9120885b42e41538fa485db3e6c85782a72259078ea6189ed03c6480a171c58d0b3a1f3a056c0ad22120cac87e40ad868a0ce487c4089832604c4180830300ae0b8c79280ad209a1c4c15587330e461cdc39a907320f641fc83c9083002e02240138fad02963a2c2408a67207a262c31f84031042207428c934120c10b8e0aa814920f23eb404480ad815a41f418086dd00ae36546c982e320ea0bb479282b720e60f2c1e484030be22064216908285db0c0c18081550292) (q (ReplayFast.packedGroup 6 0x13ca21ac0fd19c6050404a8aa3075a131c5708cbf20d506cec2e81b30fea100c3f390f30d1a2b5421a881918da25a47a14435886a363a56accbf0a870c0c56a41b389a622e43ae8e890fea43cc346985d064e009c201860d0fce25a437b906b1e8606cc8a58543162506ce3708f43029213c47d5906503665f024b4c7f530ba100c3f3868d077a070e1e481c291730c9cc2e90f30fea25a426988b9077a10a6214906292d3055464d80fd29e6378426f831691731cdc7a147f5b0ba1fd41698ce28feb134c5ae80ad117241a45a7906d0cfa617416a906b20de1ecc05a865b21e60c0417f8c1b0eba1cf46c787f5240e25c44ba88c312d2325c947869b207609d46164c1b8cfa1ecc05a865b098e306c4b88975118625a464b97610d3640ec616ce8908ee5f1a5a7c4d320de22e483487b330ba0b545ae80ad20d6196c395872d1b1e1d743fa920712ea25a4bb086fd1d1255dc81d48b989a6617416a906b16ba02b436580b5117230b4393906c917341bc32d90f3118e233492388790dd622e45a74c2da4ea325c7d5927d20752d7615e985c969f12fc2639065185a1d72269cb5d19c6617426982d52ba20cac1a290f30d1a0af405686cb016a33cc7e48cd91d8209bc5a789d699f3230cbb84cd985fe01840a5804506560d14b258dc7036a06dc23b9851218a098c23c973b19b2454435e86a92ed533ce16a95d106560d141d48b15147e0bac8a9872d22bd2d76c2e82d309a70d14195985d21e62d748a58c3f1f921a3419384030fce33ccae882a919f243f440c80c307920b2407d8c3516de17c4269915f22a23b0494f915299f3208c2b98cf58c1631f2679d0f330ba1bdc16e4b5d86560d14346985d19c62d7415a90fd22ba33cc369880f10423182671c51919c533ce8a0840305a9038e0a180e299df19a4b714ced9bd237fc1958d9a99d754d4ba097e499d30b8458a4a0f941e54d2672c5bd303649e4972441586fe1052603c2f906fa0eb46034ce39e460cbc79943db88f600ec32b83da99bf553492743db898a0f6a66ecadb10d9336e1078b7c99b30cac1a2915899af006c00785690f16170c0c54cd39b1e0be260ed0f305f1147e294851f183927d617c881d102e27d2668d05d20120d3c89b494fa732253c0b98b66970f0114ac2951693eb27d48388b8722c1333e8e49099069e40b2664d0a7205e0cdc8aa4bb9a14e478c1a7902e970f0d3c80a4b1d970e2c748484b87995e2c7600b802705a60c0c07e8403039618345c38c3f18b6013c58e4b87a77a06645874af7a20a46241578f6a95af2b5c1078cc895ab025456a437d812a07fc57b8bf306fa2e1c949884903b52e1e04a81ff15ee2fcc83081da95ef07fc57b81dd21220be404a8b7d07520be4180840304462194288808895ef07fc1be96a9033a02540fe980b15512a5639a873326dd278639a908286fb0df40ff8606927b0be41cb83e5170d21460be802a86fb563c18081ff06f917fe111808886fb5aa417c8397012a005c2ff81d306fa02241118b7c8bff02540fe83031551138e2ff96fb09c51eee33a96ef2e1a1c8217cc01705f21eea288c01730a6308c3e642f9802e02542888bb710a2077449e8bb910b60be249ec85103ba144400b8095176e4d1c54a885505f11446428820d002e27840cc8095041e2a7457b8a950f26144442e83e503522ecc9018405292a24f257bccd710a1144600b8511256e21460ff8cce85f3333c04a801719a2334c1ff8bad1772335c54a820d0816201457b89b70332083c46a93bd153a040c08f893d25b62ecc428870905f1335e04a801719ab107c9a789e699a7025400b83e508062eb49a38a950f2e08342058af7041e2a7496d94e516e224f45d992a730b5334695b8ccf802e375a1fcc09507f1332e329867f04da1a7a0e1c1c318c132d6bb683df083654d25e4cb2903d12c5e31e84b5162d2ce6180854906062e5459c8bc92f7638c44c14bc997920c0c5ca854917fa5aca59cc303172a2f242a482190346067c0c78b3917fb28bc0ac4bc986062f22349c6930c9d2f265fe8cb509ca1bc437d86730c1a176408f8549047632845e44cb5860232d41818b94996b152465a4cb78db21c7a5fec30106062ff40098c490a922e5465ac14909ed3126339823d0df52ff6181811f022e046c2a4821900562ce465a8055008e32dc25a8c4909ee1bdc5d78bc9802e1c8c399873517fa2f2441f4bfd8952432404a8bfd17aa2f345eb8b9f07de1c248dd4bfd812a3bfc2c283ef0d1e2ff43848ba8997f1ccc39a87cc906320c45fb4cbb841a2bea65ac21900562ce465a4cb78bd617640268cb580aa13ba5c7c0011c4d287e32b847f0c951b0e52e81ff0c8515e62dd877f143e0dac1b786c30af10a8e1518b8e97130a8c5c44b6f85462dba5b1c2a316c51f3e15187ce8eb70a8c3ad49a78546269a53bc2a329ed257e1518a768c830a8c4af40578c82015a0c9c19300ad2516151894499635bb402b4b5396a6015a50fc2a3143d2886510805686fb0a8c1be4cadab5e015a3b9c2a30ee513c615184f0994b0a8c9ff43f785460fda493c2a3124d111e1518446911f0a8c44743ed85460fb2472c2a311c9320e1518c8292b70a8c4ad4537854614da650c2a32b49327e1518d4a98530a8c61448d38546234a289c2a30a2521c6151887086c30a8c1b048dd8546) (ReplayFast.packedGroup 6 0x8dc1ac83650b2a162c3b184ab145e162c2ca843f046e0d941ac876309560a0c2cb87d1002e0b6c3fb84ef056e0abc70a8e211bf6386400284c90f66225c627826b1b7513be21f823706ca0d643b184ef002e386c53c86df112e00123b1c66d0ec529e621f82371c120d646f88dc106ea165c2cc839306ca16542c584ab0fa2312c7248283194e310a3fbc43f046e0d942f385d5002e20ac277835905b6165c2cc8d5d1a8e35046a18d4f1ab21b7c3fd8005112e0e4c69d8375198a4ecc2618ccd1aa21ecc39d8d5489df0b6c2ca858b210213ba11bc2371a911b7e15682ab1ab108de11b8677187635a421f823706b6179c2f48017267908de11b82db0b2a162c84082cf09df12ac0a880fc846f162c2ca84ef145e025411b41d99ab2386c0ec8d82846f10fc16d80170bce17544158551046e2c6c5f786df1ab2386c72989f30fee1cf472b46df852e132471e87fb1c290a5e6a387fb1ab908de16d843f002e1b9423b8c53052e356c2f385d5087e005c41582db0cd6314c23b86e5052e1fec5f08237043217942cb858b13e60aec396873d0dbe20fc5a68d0514f10a5e71e8d5d1a5a0a5c6b4c2bb00091b962f385d510560254372866b18a635a415b8d5c8dcb154458d8bef0dca0fbc70d4d698cd6314c15b8d5b9a6a156c6a74d579b0a35740ec8e20869b0d346c2833f1c1d0d361a0834d1aed352e69a8d5d067635024bbcd831ca60cec6f8443f8aa2155c4bb843f1a93162c2ca84ef894e1cec255443f8bd216542cc858b008e0a1c14184a502ae57fcb25843e85b715142f285950baa162c27684ef094e12945fc82da960302545804d45850a1f4a102c1d51a8a17a42ee85950b2e16642c589f9040935162c5909128122c3a66fc5e90b32424458781e914c2581405f8c9a97672ecc1558cde9a7b0a9469b4ce381b6120a28ccce30a323c925fdc09517f534e66da8db70be128a65148cf121721ed48564cf18f661ec48574a5f9a4a297c0b38605a282040a0d9d05f1b2206ca294c529179614bc55145298a5a14a455043f799e20fdc5f346038c0a180c5fa4d2b86da3d3c0814d2586de0dec0814d218e5614525d9cbb31ec5345684b8f830562464a684c6dd13c62e4c0f14d07876e3c6c13882751cc232e415b8e969a07120423e8f889a0345ac1578f6299ff11fcb818035302d32ae77b8ed9055a3aca25ec11f0c8a12f2653ce0904d637025cdd16b04d6437259ad0a105664762565c5990b2a155c59a4a83973632aa50dcfc314360acc5654a7b95de329c53d8cfb150609a41569046997b32f467f82ad0566414a67fd125054a428a67dce87055a3a5a565cacb1f850a568d682951db531567c782ab22491e963d28c5499eb19cc028823c99e733cc7a682b7225133ce15682ab1f29209e882916905560a947b58e3120f50ede41383b699bf41347a282b12201336689791b5054a42c266acf9d236a0ac48584cc79c3635641588da898ab3c1478182a51e0d312636e94ee9777295c66349af935e3e647b587b11f3526be4d787af30910ebe1d780df1e361ed4413c8271eda0ac483e43af81be3c6ca7f87b5075d2ed61568f6c97673d141528f24935b26b48d891690f5e45ba563cac718a923be11c823b002623ba5d6c2ad20712e6e5cd82ad054a425a5cdd0510566446a54ec043009606e24f3c4af00225bfa452c8a50d7a14fc2df92bf00924d0c36796c49077215441d4937819212ba42ec13101f9040e04a8bb5126e02545da89e7012a4adc5d68c491776102c3cb885d153a5394b858b9b1766040c38489d1136e2354b8f830316e1312604a8cd517692ede013864890bb02545da809510aa21745dd986f176d2a7604a8a9d041e2ed2616c43100012e169c5802a950301d45404b178c6e2c5a373c2a70dcd214e36a8b8482bf214c0af4029804200a2083c131020d23661d688d8943f00d450f477d84d61df211fc853047d306e04e933890b323c416a4255843a095236ac6d5004d16a642c8026843f087c3a5864e84a7009c2d4407784a601da469c8d3057d1d8e36a8762909719cc336873e8a0b1764bd44425a6521414212884a982317b439a82ff03ce13b40278a4e979b02545e64c0784ce3a7a5e9cb95189213da5e2c73503ed2eae04a8bd296bb02545ea4b4f81224fac0154b3580e600aa47ac8f514ee2ebc27b4aef9c662bbc82682b3220d2bbe15282ad20f928b6b4780051c360aa46cb47f58bce17943fa8b351c31287676f8a1d145a3c0250ec7f70ff63bf234bd20f143a492a208c69727810ece1da83b31609103604a840d08222eaa280c50115dd1036206840f07f52b5e0648c1095ab1bfc27b4ab396260f824b4cdf1065a360a46cc095072e2f1245ccd071a1217c23face4b1c9217c2341d7c52121095634182548ebb06ac31d468d8f3e14ca21accf518d910a615180fc836743cc0d984d3064e10d40a5868d08521d74af8969c8ebb134c0d984350d1a18ec214c429064e009c87981b71642022c04d80450eba5674b8b475d91b21ce466f84228d1b06cc21a985d21e60c9c013868d0eba06dc59083a9180d1d76193864c8d1b0c0c21ad85d0fea100c21a985703a510d6269906f086a2acc1cb92b715ad10d63d887b320e21ce483441b38366134c45c875d1d121fd4879985d064e100c3f384350c1a1bdc1518f430dba)))) (q (q (ReplayFast.packedGroup 6 0xfc0b680350872194c109867f00ba495c06a981905223d1415686cb05c20a3c7b18f6505f20eec1848f56852300fc0b6826d08fe036c665416d8e2605b415782b72206312c880416d8e263d9c7a28c4b055a340206ac8bf129611fc665403f8e26441c7b68215055602d48b582f910f6312c24b917b08fe00bc21c8657007e4634c298ba504c209e480e90cf00ba0a4445b80d5122205b4224429180ba19fc10a9819121a0dc4148886b227e0c26184830b10ed00fe155916b189645ec32b82f9002e1d4c1ca8c57047608e480e89eb0c6a003c01f88ef121e0dc44b1981904b6433a1cac47f055645ac17c8439042a098413c90cf0cfe036c35087610eb211244878963128e0a4448640db88fe259c4b6891111065c0c06d88e8869b030c07f42db935a0a5c1568e4f22561ec4896429784aa523c8c687af2311095612a91ef0f6647a212ac7b50f62479a127c9432015093604a8a12842f018401540a583fe02540ea8b0f0b924adc54f840b100a26ec48580a52f0e040a052c0a5158a2a9a052c095153e20144dc895513661a8c20585f9014a2aac1d1929a814b075470385ab033202544df882f0b864b5cbe79409109a05ac0bf85610abe1d4c22195950a3602544df81d516a20184552952b0b1202944ed42058aa60254102820d151108162a9809503fe172410292b7153d081604a82f9040a2ab40ea83e5100a102cc4542058aa607fc2e492b705f2025454f839708161e5c1ff87e703aa154c0ff85c903960f9454d8437120224249678955107227443818aa513be2a8c2fd858904a2074a0ecc37d0b91075604a8855155106be04a89c0810b08dc1028085050605448098c5e810b075410285e90b3206bc5478084835f081402685510aae062c1ac8cb0810b0814167804d03b2021466681d50aa22c0491081ae840b08dc2a8889903b202142a885e50baa13d458d82050bce165c2c5872d0e7a1cec41f87d3042e09345ed975c849b395c2648e3e842f162c2cb87d30aa2350c6af8d5517b61ed467b420593e6353c6ac84c31aa1021604281d9945e0812042c5510aae02140ec8217010a154411b88990bce17942ea824d049e0d6c415825509ea1b9415d8005045e154411b889906b619ac1938315052e35747078d571c7a132445c42978d96154411b88990ff6196c1fc8b5d11ee23f446188792ee21bb405a84451a9d09561268551046e2264042824f06b619ac10b8219009a0b3c1568005112e030c12a8c3b1596052416242558186225c167804d043218dc5cc8b6f1595093e2a88237113209342ea824f0bce0214b7888290cee1554432878c849f19ac1a68102849b085c0428551046e22642aa85570b2e166400b82cd199a0f0c1dd8325000a0e5415782791a9e34d4610855b1ab9085e0428551046e22642aa85570b2e1664704821718a60d6c192824d15d609e4c29424d9b06386c19f8102842f15442ab81d980a20d640c64085810a38246f881d905f20b344b4832f174a394a0ecc0851be238242a88237113238ec2f285d51a8e13d42cb85991c360a5c0028897072637041ba821703b2153c5de4217912e37041278e0906ea0aec10b8551046e226471d8439174a1b7c330874323fe238c43a88bb11c209343638b991ad5093e2aa86810cfe3944724866d04a909366e0805f046e165c2c5824f049a0bc41308ca71ca2257c3628e48852f17a42f3933c810b351c2f485e7010a09e444b800507c20be41668c5730a60abc6a540858aa2155c2cc858b0736014416d8297002e021214bc5e90bce1fdc16d839b0b2e16641c985e50baa154411b88991a8e13d42f485e71a7635246ad8ba506ea20ac14b82b71c2a388468f84c9065e33046628ca908fe1d8c3fa42978aa208dc44c8d4f052e33142228cc285b70e6c2cb8599072617942ea8551046e22646a384f50bce162c43d82832fc620ac53c8bf91ab6257c27786df056e1fec16d4a7990f629e21cdcd470bd2179c1cd887b189e19dcbfe83e091732ddc1cf8bbe873717942ea8551046e22646a384f50bd2179c1cd82bb059a0f821cdd6050b2e16641c98551046e226445c801705f2308c1cd8e031a8634646bb8e05099211fc0b88b4287372be41cd8b3d1676350259ec32d06ea35ca59dc551046e22646f58d131bda132423f8b4295f3154411b889915f22cf40b8832d167637aa59ec551046e22646be8d811a16132423f8cc095f3154411b88991a9e34d40b88b3a917358142cb8599072617a42f385e50baa34ec6a48d5b06ea2be47fb82b71a6a06c445c4af98aa208dc44c8af9167a2cec06e8d4e9ab7350c15b8dfa9a93379c15b8d409a7736ec15b8d3a9a8f08642f485e7009a0b3c6588d47199a0f8444b80c3187e2b2a658c2cf009a08642f485e70aae16542cc888107c232c444b80c30c6e00ac61d8c3f00e5351e167966506d62ec2666cb1d109d32c62f485e70dc60f82627c5d50bd2154411b88990bce179427a86e50fed08de6278237172a1544a0685e50baa0e2c6584c4f846e1544a0685950b160a1414185450959312e00b8c2705992f86061802a8dbf357415b8e52887f19e461d42db9aba35046aa86df1a7508de21f82db046e0d6400b8a798bd2179c3fbc2bb07c11b7e1ba87b3199913be2cb858b0fa238547108dfb1c32351c6dd84c90f6609ac62742db887e) (q (ReplayFast.packedGroup 6 0x1b9c8bd832f229d1d2e6f088dd29e51b9e0268017172e094c25f81670dce15d409882610356026ca028eca8dcf12fc098826105f20cbc2ba81ab0136501475f4575967218ea170c813102e1ce41708813102e1ce48f382f923120cbc4b4915685c3479c17c9031068e462212ec01718fe315c12e88ef256e019a12ecc57102e204c4f582f882e305c44ed417d802e2eda014c25d0806203440f881d002e19a40c08739004e0bf42b4817d05c2054413f80670c7605ac5cb804b04a6119410080290fd515a60e791fd0be2033c49941818aa25a920bec2f90e720604726825d0806207417e880d103e005c2b4817d2482059461a45698e720b860e1893282fb0be439c81810c76393412e8403103a0bf4406881f0cd2005c013804b164605f43c687471421060639c825d0806207417e880d103e19a400b8027078a0f0c3a589330f1a154461a863b02fb15442ba85bd02fa060459182e085fb0be42c68e591b6e0f0cb8a42e199de152c58f425d87fe091e4b3873905f2005c42d8d0504ba363c0b383bb05c25c940c4830f031a01140298247269e0bf44288e2313e1091e16a873905f2363c1e183bb21220254a61927d13e215a446c8371048e41741a29136848f1b9c84c8e99216a091c82446e7868a43dc8f791c919d23e922b4d1912106442c7b896090cc61b9a170c73910b6341417c825d1b1e0eec1e1896705aa005c2ac856923ee18fc180909129862364841918f221645d4169927d1ee2434cbb982e1118e2c54923826113e22584bb5917e90a30bf4ac545698602039212ec85b1a0a259c00b8669250a5c343c5944921a20dcc3c4856904ba3ba40fa44938302214212ec73905f216342ac825d05fe5e8212ec9670e720be400b84770d820a4412e8a1313e2124c2f98a169427420c991917e90b71ce400b802710b619a4b26872719b9216e39c89670fda284c17c885b1b1d284e00b8167077657dc42049678e720be44b3903707fe216c4b3873905f240dc64c8d0492cf0b5439c82f9002e19a44b38a13103e306250bc301161d284e1b997ec92cf0ffc3348739002e1d2486896f89037206c4b382a7056a44c2508d0c32f412826144892c84d7025413549f38b2e070a4f0c36303d1277e50481d293b300ec32e84c924a90cee8be9019067644ea4e0c9c113b1276e1068bec8fd702543f5491d86fa55f208cc01729e6009c1698c7d0232326a123c05d05c2091a42dc09506fa2474c378b6910b62d920d9c345065e06ca4e0c9c11ebe0cb47b749c1868e0cec7ab49478be234e41a78d8682db503c4a382b502d925a60b38051064e29a40c688dd0805259e7a982a91f3d251e7958f8f05523d2a4a1c02b019a48a20b0c7810ee20584327490f841e2a323f5c37d05f223b42e68b6718d62d6a3edc09516f9195e3f382f9002e382c704907d102620648c689cf067244fc1e18167078a1c4c61a843529d60c5c9334209811208240e98261121e0a243f58e8a841302246ca8d9310921cf40e982090cae2bbc64180fd0dc6030c3068c11162d0826395907f01121cf483c8d951b26202440c87db03863eb4389904d041231bc4938e8a921f02246ca8d93121e005c3f3894303861c4c2148b1c83870ef41e181c29287207c3068a290f9a03f45708f24921f0edc96680fc8fd70224360873b0e721c9c13f87330d6e41e483f903d20fa1b245a58fad0fd61f6c96847eb8c16183422d80fd20ee1fac79247db811236546c987db0e260f2432047db98b603f43ed92088bff17fc0e9490d8b8629f2484c2fd161d23d64248c248497323437f824a91d313ec1788c948bf701c40378c872ca5099613285fa91c710b489b48e196a23482052c20f014922ee1f381028ac333642b082ad0566416245cc24f06ce040a343d31d00e61a1cbab487799ce33ec15982a51d6921d639e873513dd21be7cd8f3504ce3d02435d0a705623e4a3fbca5f1446040a3facb8f1b6a0acc72b46c7820654d412741c590de071414782a50d8d1f3e6b38bf48d0703f49668d048cc31a0c0b7866119f51ec68dc91ab23423f6cbe08ee08f5f426440582b3238d1d660e590908e8726bc1558e4e8ddb463c15b8f708dcb2bbc64f86df8dbe1b9488382b71e891b961558bb48dbf340488046c7a25a09cc75b42658d8e438c1328ee68d8f09cc60346c584e6099c752468385660a941108bbb04e63ad2335cea504ce3bda330c26d175917ee2fd90948caf27841db4601812a336c54b45fba08209b474745ab8002422439e90928a4f19f4293852f0c021c3a052caad014a2aba2b0ce2519b1157e79c8f7d0eaa3dea2adc5d72e35154e68a8553056e0acc7944553985642122a7c73b0e7a1f32277c3590371125e4338a168893327c21cc0c3193634921dcc0c10d050e6e2e18b4c872b2ecc1dc430b83722c3a184c36902050a461d483ad072e310a147d0af209209b474c426b840a2aba11dc60d0f9e1cf447a4239a16e44d41538fa2842709ac13a8e84838b284413982671d3905be82390a904da3a5a0b6d053055e3caa040c71315ee00fc040849710f605b47a282ad1ec505b615782b72201020601f816d0e2600d423f821304720abc69682b72176245c8808279110a005c17c8c570476401431a898b1f7e04cc02d81c502de020211ccf371e8a09e41568f63002e08ec6f182388427) (ReplayFast.packedGroup 6 0xe4419c816c872300fc1cb839105f2363c19c803f2fe643221cbc3390776100c18086e687230ce420182cc86c70df459b83fa867300fc00b80272e2e1f343cc83391362161c16a82bd0e4e156a19cc2df03a600fc9aa85c30382027416f92fd2e2e1f343cc939b008a005c8fb8dc505f2009c3f3841726a631f428c8b212b161b0c2ff80dd0e0d0b7e16f803f285d0b7e19c82df08060bfa19cc03f0f9a4d5450442df802e00fc3bb82df02ca0634022846528410b7e40f87770b86203408c881d007e243400b802715ca0b7c25a84f50c2e014c448972d2bbd0b7e35f803f2402207c2e1880d0eea20744868017004e2b943e985970b3a142c2f884b9007e0c0c2a64115822a3b948df847f2385045608a8ee30902470208ac47d05bd044e18d802a800f044c0038114865f1dc43c0864e864b2a745c48bc32f8908ee30494ee8427124c2de8a6e840f264426297b122f5077e75782af1ccd070e00b8b1d14ed03de2ca85550d2500fe07b803f0806285a0d9c20d10622bd457f93cb152505f67518271042503de04a80f7007e05b620181f481ef00fc0cc80f702da11bc01f8bf505f20f94424817d0c0e0e5c203934f083e349c5fb417d8b86066401f8403002e009c39c868d0f3e071c20d933507222bac1e3806b03660bfc27f416d838605f40b6803f10c602920e1c16d0332070c96d803f260e02920e1d2b702da170c01f8017004e0be41f2884903864d14a72934f080a0eec41b816b03be2dec5d18bc117de11d45f841df8e0e10dc4808903259e1a8c9e98bc71752229c59f868e83874d1405241b3a66a106c3cf85c30396066430e8551182612ec1b189dd0ade081a0b6c199007e03de9838866807f00fc1ff40ad9382401c15789ea807f06cc056816d007e204c39c82f9002e03dc2c585990b2e16542ee85e9010a27e469b8da503d2358c157863b000a0f0c1de8d6f1b365cb42f981df00a634342558d9f08fe16d20b9c37d0b9903de40c80f7077a342431d8173015a0df447680f7079206cc0b6880910321ce40e183390dba166c30c8261261e115c39e8c570d86147c3df417381ee0f0c0b688091032204c17c81c31ae221ecade40f7909202b4192886506fa06cc0b688171032204c39c82f9002e2184395830301ee4adc148808081ef0c0c31d88ed0aee26642e685b5129e1b0cb56823b1036271407b876102e61242192c325077606cc056881710260be41818c5710363d0c1978712864b05ac0d980ad102e202440c881305f22124192881b077e004c029857530364d3c25e837d0b9a1fac3b0809510bd12f60d988131032202440b80ad064a1ce41df80450026134c2ba43bf802e009c0568b0d102e06cc409881910120c947a4886108190c9600b8c2700a21d2c42d96a104a506ce056801703660c0c53b42e7a56e005c01383bb0e9e0c94a618b5f018a12f20d9c0ad02da202440c88130e7205240a8815503660eeca618067078a005c440825d061e30d42b38d651b3a077c17341b3815a05240b682f90366012c1a3970b060602241d4958a868f005c013863b2e1e37845e442e78b36369c68784ad0b6a12046d141b390263072056c0ad10121b9c1df8cdf01fa256c8488b0f24e64aecbe240ad815a21ec39c88170616014400b802705f21d2c8488b0f03664adc5948081125a2362056c1b3102600fc17382af05f2088405642e790260be437383bb0a3108861dd86e683670ef4373416d9026205c01f816d103220240d9822105cd06ce15481b3078600140e98b1d2b2e31a20d9c1b30186326c58e81d283670aa411080ad05f105b617c822303660d1c1dd8149298605b21a3c03f05520be41108813015a0be411183388367205c110881305f206cc1e186508367205c110881305f2088c0d9833990320ef4684816d8606562a01fc8171012206440982f9007e05b41a383c31be60ce40e1434785f205b41a3803f102e204c328c81b068a1c4a2bac0172956062432887d50ace54c219cce53067237c2173c2f90dce0eec1de81b39e860ce440d416d807e05b40d986e682db205c01f801702da52ac1d0907c82db00fc0b681b3877606ca0b6d34f007e205c17c816d0136562c1d4865682db4d3c01f88cf102e0d1c7a490570e7242a474b837d12ce0b9c7d9814f02da48542ba4967812a2d5a467c03f078606ca373d091269e2c3a269c4650a650d1e01f88171026134c373834685730ae44678436868f0be48598ffb068e41f2373c81705f2134c4e786e691bb005c0138b0f0c760eec5af46e79026205c17c84d320660d0c8c644d3807e205c404881910261ce437381b385f2205c4098df30cae134c0d990b290b7005cb87981b245d1b9e0258881002e0c3c12e9269078a0eec2b3934f186a38bc848859b1c9630fc61b81511ada39142568d2f03be15d624085b484bb005c187981b24d100fe12e8303007d0b8600b94ab074100fe848857505c2205c17c8b0f269e4adc1de803f10ca23622bac809103215d466f8c09212218748fe45759026005c40b825d05c215d460f8639009a202440c82f90dce216c07f8c79295618ec192861d12ee47f245ac05d116a606242dc04d01365814ade8c888dcf2ce46574575802e1d2c64d80170e962e5c25f8c270dce47442ba813104c206ac04d94051df51b9e00b804d0e96094c0b38c2705f2))) (q (ReplayFast.packedGroup 6 0x72cbe28c850375091e169803f080603f466f87e70ae61364af79090839f00fc00b82d918c6525c20180fd0fce15ca0a3c007007e0be474c8e83069e3c02003c14705a6001a0a3c87b000e00fc17c80170592051c0a8840316de03f417e81cf0fce0314637860d054634e41a18d86828f21ec01f82f9058621ec0038247028e010c2018347103a208404e889504b9091e00382d52b2e091a16ac87b007e0b0c17c42c990f6001c004803f05f2384488590830552463c0a882470587216481b4247802e100c4078428800f21ec003803f1ee2002417c80171e6a0d141a1832b1f4a3c747b08167078a0eec42c893307fe0e44b4e824726f23e6c848827110a1097601f82f9206e09746c74217808602fc10b42bdaf9a535cbe2420582a2074a003c007212221ec17c803f058608140038e4d0b1a0af400b8027161e04640db81b5109a0ffc31181cb256e0f043c596550ade27842f942c3800e424415e8017256e0d8a15ec00710f600fc17c90371b1e2c3c0db8017004e42441dd884c854f002401f88e2840b00fc069887b001208144788932840b00fc069887b0012001c0e9827d12661c8c11c8737040a0bb465f82c9054e10b436690491452429c32a82e5159a149c64e420590f6034c004803f057a1c9c1448007040a01841618049093e029a161c00905aa21ec39d820524fa001c01f82df2266417489a90c122421b24161973a85bf00fc16a80d31ffa13dc16f838d02862b221c6c2d5007e0e3454c833b816a1b2c19d438da3aa0b94873433b8cba00ec3758979111a039e04a80e685bf477c8f091cd21da0b944bd4205801221ec003803f0e760b7cc17833b040a44d4893947121810cee004803f1f8a3edc7f28fef1f7a02d432f84c70982325a102c87b000e1cec09a80b5007e081419d90a723c200e493a88cb012a560219dc6cb098e0ce485b865f2d5e28f219cc2eb24ea13ecc1f862a85bf0b54004803f226647b47f691df05d649d427d8137119a081447f862a800f0c04003887b01a6002401f82bd8e6624ca003c301057a04c443d80d3001200fc153893305da052c0ab87231f6e429c11c82eb1b1613ec4c2889306fa001a164c009007e417416482f8857b002401f82bd226621ec82e82f910b20b2689b834522150b0e131910a857b21ec00480d30dc200fc49983008013002415e407f807e0be472f8d39069e3622004c00911e201fa004c00900fd060604a8b7281bb530c033400987960f241de803f002e1b740048c450cee00445ec82a11d7a19140b687890f1a207cb1f894480131b741e583c9077a0f0c00b80270806207c1c8963f0586037406186e316de18dc31e8645297e06045a494c70c3a167c07f922130d215c400442c387960ef401f861b13e6210206ec3bd08060e4440f86dd07960f241e1801705865d34a5f82a129e6418406e42c3877a18742068d3e81bb00fc17c966305be15a203fc3bd072201fc161840301ba005c03f82c3079600fc4f3857281bb01fc161801713ce01fc1618017184e0f0c1de82f9059203744f5887b112e06e41c68b33012a0cec2648afc81bb01fc1618403002e0372164c07f219a01fc16184030786005c17c89c101bb2e443a582a080ff01fc1e1833880ff0e8415e807f0c6e0f0c17c90f3079600fc00b840329c653cc150407f807e0ef403f83c305f243cc1e58017004e4d4c4cf82c90b02296406e851880ff005c013803f00fd0e861de8391807e4fcc0b642df807e0be46fb8db5066e361a0c4c9e10b4d05b608c8b0f02da0b7c00b8027007e0ff44fd417182322c3a0b6c171023202540c4847914c60be41d58119007e0be4587816d0bfe0c020c4c09516062154584417182e2005c08c8189007e0e441d0902082e302540b884ab08f3046423c44ab812a04644188b0f15e20e445498af508160be41d4803f127a0cdc0b6808882e305c417c447986062c3a03cc03300f1115e2c8943a8877338c21d441780421b745c981cd0be1101e04a960e87cb323c327437786ee315415b82ad1e950f1e764847d22f10efe539886110490e66540810e805300fc014892a872f55d497d4393a1363a4a1c8d2b705bf046431d416d8a220b3208cc03f0b860b7c08c879f26de067457586892add04660b6801719d604621b1d741141d07d61078b58823305b400b8027023247c44fd8390823304641808390823305b416f801708061ddc40f87750ed607d408c89df110253cc1c9411983ea05b4201880d103e1ddc2e181191b5d07d60b684030ed61dd440e881f002e0b7c61081f50b86009c01f9217072e0f241de934f07322d241b18d3e87330be41b18cec872f0b7c00b816d1842100c40e81f505f21c4c04a87068727170c00b8027007e2e5ca75819702ca142430841f5872205b416f85c3007e005c3cf936f038e06741c981f50d12100cad48e230eee289a1c8c5c3007e485c16f83bf08060e4412c898b266a07d21c8c3bf02da0b7c1cc81b92fc60e5c04a803f113a0e421dfc2df14d50e6684882df03a60b4c1ff8397002e05b442b85c3007e485cad483bf008a5cb40da86f300ea18749de86010ebe01846e384770732181c04a80a487330b5401f82f9073243247b8915b21062a1423c918e877f0e5c16f803f05f239340e983ff21910e5e01f879b27ea42421c8c9f10c010ce601f8cd282db) (q (ReplayFast.packedGroup 6 0x79600382db052e1ed41568e4e83b3001c3588be501bd073e00384810a360afc1608f2715c642340a092a50a6224c44bc41c3806a498ca9c8232837f0c0c0a89081172a12a20c5c19b157e06fa0c1d09110ca02543e78007012a060c3bf87c710ca218c3a98849161e50240cc8a6125ae05ac5d28bc5043a213420280a517da138c5fb4183812a21940c183ef041e2fd20c1c09507de2ab201fc007031606b484881d3007e1ce439e8bbb197a2c3c0cc8a6110ee12040a28182807f001c0c581ad212200fc358975b0d0506b600384390315067e00381fa83171b9c00381f7079a05ca0bec0071a4905e60038cc705660adc69b4173800e45041844171960e0bc417582b3217d04fe0038661177500fe5878007027e349401f81d30096297c36a85c30a6629bc232802b042e0ee209fc00703ee04fc1b490910ffe2c3a09fc007027e2c3c692803f0a661a34bcc413f800e1812056c03f0f9902060f9802680ff42dc15991ec80e7001c101403f8e72001c01f86bf17d634940258a5f0daa1af435386b305c64d5403f85bb253216843cf8b3115b2300c3938c3f02a20964401807317c101fe00386bf007e2fac692804b14be1b5435386b30e4e01fc0568081018600acb5a80070b86621c22440ad800e297c69287f718e2062a040c007145a0b8c69286d501020e6c2ad8ad92de631b2040c00714be5ad4692407f800e349452f92fd2d6900fe00386b30d7e01fc01f808103ee2db408183cd228100fe00386d500fe1a9c35986bf15b200fc0fb83cd131250c43fb4081847a3144028831506d501fe01f80070aa60edc39c842b01bd00fe35986bf047a0144003803f0d4e1acc35f8179172a498462881f3010a074c39c96b3104a1b741b583d52e5500fe003803f03ed005e00b9133056e3d5201fc007050a2e5461181d30af2086439c893f164e153cb5990c913a6005c7fe849b1635005e15582ad1f410026a1b863a800f04fc03f82cd002e21ec01f92930c46001c6058066800f01fc166800905f2005c003884f30a6315c47780ac800f0c0c03f801710f6009c01f80070fda02043398723133e20fc20f8c8a810305c4003807f059a005c6118009007e4a4c0e78080800f01fc16681d3000e00fc0b9928720c105ce03f82cd174a2c3c03f887b037102060409855166505b62de94c7164504fe003816d20c1032e0be813e80ff01fc18080cb028f615458740cb80fe032c00383ff1a0904fe751813f1d363a2a09fc273140104667658ec50992398a065c1190722191c0b6407f801201fc065871305c2046409f8007268a418209fc00900fe032c38982f90c7604642a190908197032c58780cb08061f9c09f81cb028e01fc004803f05f2005cbdd81490c460694a61816d07762ccc1c18208828f187400b92670852067cbdd413f8c76032e003811920c200fc311803f25261fb430d811905f2005c065842906060a442ff958a8197277ca0a822100fe002417c8383163a2714389832d1e8501fe2018007002e009c40e8cbf0f2900a623f912c800f04fc180803f05f2005c2018147000e01fc01480cb103a302c1538d8f068a0eec1c8873319e21022065c03f000e051c004893318ae0c0c09f407f800e051c01f82f90c464adc0b688d90053002401f80170df23dc48858c0b07c5001e0a38009007e005c00383bb072200a40f2934f256e2ccc37c4029800e0eec01494c303c900a62018007078a207441087e7002e00a403f8c0f010a29242f84029827e100c014881d002e143406586d1023e05cc1818bae82e7001c1dd8147001200fc17c8ccf19a208e41be82e912cd001e20187e7027e00fc00b8007104227d41818c00800f00fc0a38009000e06e417086f8828f05cc0e18173005231e4201813f001200fc17c8147044607646689009163a207c19b958b05ce43fa0a3c03f028e04fc0a4815502e600a420187e7000e0be46da8db7216a3a647db8fff214e06b4be0909f009e322440f903683b300fc0a3817305f20aa481a8343231d05ce0a3802918ea100c3f38009002e009c01f8881009610d463e8ba11626174c2ef8de51cb20d841548d38828f00a4201803f05f2005ca4b881d028e14d416e4147828e100c00b949713ea0eec1c8881d104215ec0148c79027e0be4173837d02e61d8404a8b66828f100c00b9497104220744fa857b08c60be401f8147005231e409f800723ae05543998bb905ce12a423e837d0b6901fe01f82f900fe17c44a38e5c81d72ca49de4029827e091c07580f108061f9c0038017007e0be40ec8c63029209747268253068e57c408c80290606247212ec0eb01e2100c30687e7002e009c46e8b230372268c18741d98c1a00fc00b8823292e0762123c403001200fc12386f7126506160c283170319091e09f80071672091c5d28066848f00fc09f8b390806183400b87e71046302c0f2c00700cd0766274825c827f04fc0ec41898e6e3e4a09fd091161e04640c4803f05f24adc46c8f71000e00fc09f8ed083b300fc135862303b106260e78b0f023200fc00b824705464244373861d0332188c95b81cb078209ac0f2888108520ffc3c596550b7a18240c441e587820eec08c8007001200fc17c80172c0a06ec0f298630b7a33243c5814507fe3adc74c82a91df90a8e1238b0f0232001c00b80fd07fe1e2c2de90910332) (ReplayFast.packedGroup 6 0x22cc1b7889b12961a7c23b847b233a012433a846127f626f42ac81ab02b605da041c007211a021c813803d0b5200cc0208edb22d6054c8d2803503ee010c10b815b010646b432c867d2ebe040c45788b306de226c4a5869f08ee11ec9fb919d035619d4230855902ed020e01a81a3051222a40e98082810f001c01980411db601848468035008a021c8d681af11520a2405381d3093e03820d7c007010e46b40208edb008a00cc8b5815300c2068c4de8103008a00cc01a817b0512592a0d1c0071186258c0198035222a49f414490dd03a64472043c0070066010476d916b02a6469484686950cb219f40d188b312961a7434f8b6b010e46da0d1c007211a089c115803918723dea0a9c00700c2423419383210686009c813804502ce26f410b81f6810f001c23b847b0c2e4672041c00722d642341149391044a46748d695e10686127c15c40418472001c84691a5235a196433e827309021a7c4b68883010d00ce00380831fae423401a80331db6010c0d182bf222a49d446388ad10e606c48d281af21ba054cb0f91ad093245ac32c919d04e201048fa41af800e06ba0d8c00703463f5c04182bf222a49d446688ff05d61b340198edb09f6362c8d6870f305e1a0486e41af9e8e559a0d1c00700663b6c04180431fae00d410281a304c209f48d290dd16961b3491091148347001c0198edb01063f5c846803501fa30dc10284bf233a098413e916b0082199486e95672b3622dc193834306422444813830f0ab2112a019c00701063f5c846803500b600cc0d881d318ba03f413084bf042206bc61b91ad233a196433e847f19fe5c0c48a88b112da5d7c0d186a0835f001c130827f21ba559c45b88ab1222496c0d7919d204e1994225804b045615646914211800e3f5c3818035234a5a3409d84fb012a2a920d8c007057e445405c82eb24ea231c46588ad112634448d681b10452467492d91a509f612120d8c00704dd06be003826104fe496c8b590dd233a0d0c6394083800e3f5c84681f7054e1cec003908d235a143c0038083233a46b433e908d0cb23dec0d78edb08fe28c20d7c007235a19f48468f7b007206bc13e916b000e196401a81d30e7a4e448dc88b30f6a4e820d7c007211a46b47bd803921ba559c45b88bf1156252c9c8873d000e45ac84691ad0cb20ebc37e4083800e42348d686591ef600e4058803522d609c41668edb0266016c0d781b1204e0844041847705aa185c8db4211800e42348b582711ef600e4108887d10fe21a4455815b2ebe0c9c92095e0836309c401c834303621f74baf42d5800e46b48b58271258618a445842d388ee185a166c00722d6423401a80490932587c86e959b0686578415cc617204d0a9e003821d1fae3dec0588703006a469409b84fb054e3b6c15c91ad07b64674024916b04e209ac86e827d05931a5c55d42b9800e0a9c76d8fd71ef6469409b80b1305e0ae486e42a7800e3f5c8d28f7b054e196433e8273090228c2161c007000109be137916a85733d1c13542a980be0bc445e426b80be0bc4af5425d85524672119cb9b2359026e48990dc80e30d548c94035800e026c01a825d1db609ac8ce80710546469423e9797095208cc0a48f7b098a35fa119c007006a0c0c0389575236a096c31e826b04ba0a8cbcb84a9235a3b6c8ce91a508fa04c47eb8b2509f60f6c6488f7b05d61b8c88a4071800e094c003825d1db609ac8ce91a508fa00d40358fd700e20c0c09883010466212439c872b235a12a48da898709f60f6c6238c9104e609d417982b884d7001c12e8edb006a0c0c04d813104d608e48d68301071605240aa908d1fae469401982730cb2016c2408083110a252c34f867b18ea096a154c96b281a115c922426b800e0a8c13582a7847246b2151c00704a509ae0038035060609ac7eb8301172a31640fb426b800e097476d91a509023dec0178035060604c402d8301172a42340fb82730cb2111c04191b50e4a221212ec007006a0c0c04d813100ca0544180814b2aee5e5c0ab825b2b463dec7eb91b5235a469431a84fb187607dc3b492b707b6467422f8247813a18ea01ac0070136437401a8edb048e4674a9091ad06060544180814b02ae2e547eb91a5211a07dc13386dd04661cac8da851509f60bc46184247800e437401a8edb047246b40a8814b02ae3dec7eb91a5012a106201ac0071226001c1818035048e08e48d68481234a094e39e8b54806b001c01a8033005e4674846838b1ef5091e003805d060604c40418885129608e48d68a1f0ece192c45a919d211a195402a91b71a625c8211cc0070e722d520d1c3b122d5021e56880868137001c04d908d03463b6c01983010a9246945aa84bf026208e47bd81f706061ce48d6848104e6196432590dd012a31641f48fd68473001c0d18edb013642342a491a516aa1cac18181490e7246d4a328fd7235a13ec139809516f1068e0a8800704720c0c2a493eb013642345aa81e70e561ce40a591b5235a3f5cbe281e90346069405495a308ee294c86e4239800e0c0c04d8301211a2d540a88739235a562c13883b681370c040038b39097e04c404d8edb06062e548ce96b317d618ec8d681ab052a501204dcb390472026c31d4239972a1fba119c00716a908863918735107d082600389a68407615400389a7151507ee00386211979))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6003865f1faa46bc8d186c90672444c15f8f79147a131cb574001800e017c01a803b000200cc8498fdb1dc2074c03c91bb0eae001c0e9865f2a8e22a445888c3111a49d488c82bf1efe02543d14079800e3b8402d90930e4e1cb44fe91b3235601de09d807880bf001c01d800100be026c043886300ed026e003886130fe43843d38065072d021e01d8087000e017c01a803b105e00cc81f8fb9000e000487087390e561cf40e990db21be436433e86c9067213ec85e870b057e25fc4448f38810f186cad195a90f4e18d431f8691010e211c2ec85e7013659fc532838502e6254c3c3409b800e019404d80ab27b23492055c5bd3009026e02281b70145021e003806507120dfc45c81731b8e49143c34077800e000430d8b8f21c255dcad180652b5260bc602873f0f4e1a441c4837f0b4e22e40db8b8680bf026c0038243006a00044178033010e017c8498fdb00ee46cc39681d90cfe46ac51f8f7f01f65f245c5405f800e021c1218035007620bc019872b0e7a074c055867f018e017c7ec91a7147e157c15f97c9222d017e00386c900be3f4cc198f07057e3f041728c33156a14bc4d240c7800e3ebc02f908e8137001c000808701361cac0038001010e026c01a803b105e00cc0e9873d0156099c2d58faf211e0ce4a38904f057e3c9a055c0071faa46bc8d1947106723de415f91128137001c04d4087800e00d401d8001105e00cc39c873b0e4e46ec7ed91ab03a651c419c80f8806b001c01a808704860004055873917bd02ae00382432f71026e84982671481021e003803b0002021caa7872b21c1021e003803500760004043873d0e72026c0fb87ed01ae001c5ef409b800e1ce482280e1182900d6003803b0002026c0e98035010e1cf439c80c7208a038481f90df21b2436c74e84810155038605f8dc3131611544b9952f0bd64fe2063c007006607dc3f680c701af370c9fc88a0818f001c81f90df21b204bc79c4087800e43846e1806b1466595c7b481f6806b001c04d8001105e00cc06380350a361cf439d85ab23763b8452086c913ae0fc445488b3097e25244a5808714fe332a01ac007018e026c01d8001105e00cc0b488630e72056c06b86c900b2078417280350b563a34845904f09020afc0704035800e1b240f082e5006a3ab415f8152806b001c32f86c903c20b9412189d705ea0fc44548371097e2524043817722220afc01a8625022105de290851d0d5505a60039093237646ac77086c911ce60cc07cd119057e3dfa06bc007018e026c417803301f24aec15f84f902b6021c4c0897f10e60d4c88e9111209e444c06b8eac82b7001c84791a7235e035c76e40f9800e031c04d882f006607dc69484f901c603e4454894902a6021c8d380d7235d021e364808682a7001c76e8ed71cca04be364983281f3001c32f97a32a8e3992071c0070b563a3484781cf211503865718cfc818f001c030809b007641140fb86131ed1026e003803b000200cc38e872b0e4e1cb4aa7909303b229048d590e101ae3b8433380611a5207da043c6810e15020e1068abc80ef001c8dd8fdb21c2017e02f883c80e3107c4e3403b84060bfa01ac00716823d8c8638ec322d2459c1368141098e2ae2019c007006646d43958b54806700ec0418033006a09e40e9403b800e4374041803503a6001c04380771db60a8c8d2803b00660a148d6848100e23f5c5a5826b0c4e000c3254071800e0a8c8d280771db600cc14291ad090245ac043803b01363dec017835f14ce22d417780712229026e00380830066021c03b8edb050a46b450f919d00aa30fa043c00700ee3b6c1518be28107001c15191a5010e3dec0a180070066020c76d803b006a0a0c5ac4083800e01d404d90dd000e00cc15d80832229026e003809b010e3dec151803b00661c0c01a82bb04f249f44c59115156a370c34882e9025e464c0d280c708421c2456040c7800e0a8c8d291ad007600cc38180351c3a2aec1ed879104b9026e00380871ef60a8c8d2803b00661c0c01a8fd7016213ec09b82a921ba031c76d805b2846026a063c219008e09ec1644087859e00ca041c007007600cc1679525016a3dea03bc03b006600d414186008077001c13080350106074c01d8fd700660aec88a82eb00ee3dec09a8a9a8107001c01980870106026e15d91148107001c019826100763f5c0418edb1ef604cc01a82eb1535021e130803503a5020e01a80f88077001c01d8edb010649f404d4083800e0a5401dc261006600ec03bc205059d00ee0038261006600d470d8e1d00ee001c7bd80330106098401a81d30576445405a91a5008e018405390dd192e232c4468b9b235a127c8ce803b098a038a041c00704c200cc01a8e1b1c3a020c03bc98b00ee370a041c0070066098401a8061008e029c25182328083013c6524033800e094c019403d86ea0c32019c007006642348b5803d04e2098c8d6927d21b900f6003803300823b6c8b5815300c2423401a8087204e16a401e808301c2031cbb2822b236e19948ce849f2a5a01249fd8565137a065c0de40c7800e010476d8033050243748469027234a1c0c01a88a912c609248c980c702b6085c7bd814303a20a2454b415b806a221c1e6816881c3001c041908d010e409c01e803300823b6c8b5815300c2469401a91ad0cb219f4baf8103115e) (q (ReplayFast.packedGroup 6 0x5ad20d5c1550292134c61e84d902a20e0c21c863b043a030c07d8465172e08040d58421108a10320d5c46503560e0c07d80c3033e0f441e683d310da13c41508423085a4ee445d964906d113660a484c90706087406180ea89a705440dc8449029218ec2648383079a530a264c62321911306075863a897b45dc8c184c9132112ee79d82b721d502b63bf80ac89731f9c16583bb01f90b6e36e80df08721b8c27086da852f0b0c0d141e59e120adc7f041618f9a1f4c3ce8aec82b70d9c0f2829702b605843d982da89571bb423c44a385ce0adc8e9418f831e005c30783d50dba4f72074c7cd0e6602b2003c00701d10efe00383be8937001c51b42db800e0b6a24bc0070dbd121600386e488f3001c5c64473800e2902231c0072bc90a5e003829688a7001c60a444b800e297a224c0071171111e0038874838b001c0e24439800e1fd221ac00708a50e56003839486ef001c1bb442d800e1ec21fbc00707ed10ae00385aa8853001c3634421800e1eba125c0070495107e00384968833001c6954413800e30b2204c0071a0d10160038cd481b3001c06c4403800e28b21ffc00711490ff60038caa87eb001c43b43f1800e28721f4c007158d0f8e00383f487c3001c2a943df800e15821eec00715dd0ede00383b687b7001c53d43d9800e209a1e7c00717750f2e0038cbc8793001c56b43c5800e14121e1c00715650f060038a82877b001c5e243bb800e24a21dcc007171d0ece0038b8a8763001c2c240df800e037a1d7c0070eb50eae0038cb88743001c51a4397800e27ba1c8c00707b9058e0038162871b001c51c4389800e202a1c2c0070e5d0e0e00386b080af001c02b437d800e4cfa1bdc00714410d9e00389ac86c7001c3124361800e144a1afc00726f90d560038f1a86a7001c8a0434f800e1fa21a3c0071b590d1600387108687001c6204339800e534219bc00724150cb60038a86864b001cb704321800e29b218cc007290d0c5e0038d32849f001c1274311800e597a187c00706210c360038a1a8613001c3b74305800e53e217ec0072a150be600392ca85eb001c61742f3800e4d22177c00715a50bb60038d9885d7001c7bc42e9800e3dd2173c00723410b96003910e85c7001c41542e1800e209216fc00710510b760038fd285b3001c8d342d5800e3b72166c0071ef90b2600391ba8573001c7ec42a9800e424a153c007211d0a8e0038f26852b001c84341f7800e07da140c0071d1909f6003914484f7001c715426f800e40aa135c0072045098e00383de84bb001c8d14253800e3b62124c00721b1090e0038f768473001c7324233800e4222115c0071dad08a60038fb8844f001c74e4225800e459a10bc0071fa908460038f0683eb001c1f041e1800e44420e8c0071f81073e0039112839b001c88c41b7800e39c20d8c0071d8506be0038f7e8347001c8d54195800e43820bbc0071dc105a60038fda82cb001c8cb4161855a44da0adc00703ca523a00bc007002e274a097d1c7056e3e1208ed12705563e4a088c6750f9903c63d991368037001c00d86f701c60444358872b0ac21cf465e8a2d03ee047498581f30c1a1f9c46b91fd032a025400381f716de21dc248812f01e205240968a1b09f627fc0758b60825f001c0fb8c5b0632286a088c8492479038e00380e310924b32071c0070222038c00d86f7178a219439e8cbd02a205243958739060621dca328a1b0ac22eec24084fb025e2f3209fc007027e3052097c00715de48543264111800e006c37b86b081c7001c96686f701c503e6003857d02761e92071d091003600fc07180130105038e00381f70c1a006c516803f100e18748fe8a4e81c32c3c1929090800b001c0028503055634f206bc0072eb5031e003930a8157001c1bd4079812a0eca02dc41307f1006e00386ff03ee03cc37380070dfe309430681f701e6016c4f4801b03e61d443c183670b520c6c5a98b0f079e16a40cd95ff037a06e430880650e561ce4bbb401b800e1f9c37f81f701e6183403c8557039a4cc400d909080f3001c4f4808300f1026e003809b20f20cfc844409b800e0d243374083800e1f9c0e58cb480b7001c37f81f701ea016c041861d0136009c0c692672e5a27a40e58b172eda0584ba0409b93d223d400387850dfe07dc02d875308820bfc985808301e6021c5a980ab013607d400380830dfe07dc07980f500b6021c5a980ab007606640638a4303d225cc33389f0818f001c04186ff03ee016c5a980ab01ea00ec0cc835d01da1cf43958739100e5bcc49080c701ae2d3c0f486171305035e00384730dfe07dc07a805b0076496430b89832ed9031e4b986670195026e237809b0fb502ae00384b30d9e11c40918728813702545fb8be717da2fcc3c989d10b5e0ed498a40878d1602541824083800e01e637f81f701e6424203bc007080a0f6202fd6f30c9d006e00d92bb2be1016e003816702ca5db201dd85f030d00d689682ab1f3500064178033007600d402f8001000e1ce4395873d03a6016c2d58faf211e0ce427d80e3209d016e00381d300f2016c76e8e711dae1b2433e833909f63ab438582bf12fe2224732405b800e074c1398d111166252c02d8fd91fa612044ae405b800e09cc0e9805b010601dc8d3408380b6074c68888a9129209cc364867d0e1a1c2c08580831739) (ReplayFast.packedGroup 6 0x2a427995c9161e4244304819901ee1ce40f8800110ce060c2e187c10d5e1eec3c7801f0516075c12f41f1a12203dc39588bb0306107c3c387a125d103de26480de8153024c00481f706060c2426d873d05b60b0c0bc8b0f2122190462481f08127024c2a481d281272e540048491012602a417c80f70e46069e0d3861b1a0a35846db82b104f5069e26a83b918ee23ac68240f78f96037a054c1d30e721cd41de83550dba4c3c0c084090302068434c80ef083e074c04e82090c75024e0048b9501ee1ce439a83bd10c61b7427981810baa18240d380930c6e19d422783ed17320a8411d801901525c2c3468423081a0f820d3c18127d604463b4823a8127060439a8b950e720d5422383bd0e561eb40e98131097e024c23084770222040c45d822300660a9c329867d0d3625b4498977907d2052c62c84528223060439a873903a6044404e8408822306041de821d0e6a0c2439c872b03a6044414f81a7055230a411d42a98296130211dc35508a608ec15986c48477114c1aa816f056e2b7c73041a78f3e0c540d39888822308741508b312a22112418a831d1852589c32740f789220bcc5ca80090966087436e8181055207cc1dc80f709e61824269873f17b20044088846104764322269c21d164e432207bcb950922060415481f30966087400486710de21ccc39184af18ee2cc4008966d01ee273461443b981be139463b8d3907720ac46af42a9820622ec11182c3055112ce004800503ee0f8c63b82c303e622ea248cb9500121c6c37b873509220f8c3f690c88923002438d87350e6619c42f385e10bb2231410e84af00220f5c248871b0ce22b6437b8b9509664f640b944b38e361bdc3388b9502e62e5448c874889232cc43e980938b7e5542004c4e7009e137c26b84e90012024c38b830b172a17842f381491726006c1e584910e721c9c1c180e90a2a18841fb4491879605441fa8181027e0f3c24080ef08ae121c2c985c1151d121e10d9653034e6212212c5a331090c2e181809285db1afc429415b8342056c070cba50615024e27380e0801313a426b84df009e139cb1f82ed0b2a155c2a882370806002410e80c3007e074c01594270126533a004c2ed046e166426b84e72c7e5eec00442378aa208dc44c400989ce13a438b85dd0b2a165c2cc804f080627e40a88303043a2b2c0048c2885db135c27385f103e6040c61395970606060411183e705d9102e18181ac87630b0c1d84351942e0d441c781f70b8621941c782e10eea1dac90b819286a30bfc2208865071e2834170430589360c121a2c6950d7e121c0c0430f861e339217dc30321210bde04e80ee85cf074c15d4299895203ba148c5d70bd60b7a0e3c0a101dd06860d08291012a18cc10781ff041a2aac5b394e5160906860d08095038e2d9c27c89410921071e04a8b670532071c31942998c6602545d380ef1282148c2d88bfb20c2103c14c84fd0b9617146bd4299924624944a689b72a56171ca9b4291812a2fa20e3c1c7121d0776259943901dd068604a81a083b70b0c17341a986060602077c09503522f540778bab0532076c081834517ae2e7c107858903fe08342da8afb256e0664c058bbd08ea06020edc0ef175602544fb8291035203bc5d58299012a27dc0ff820d014a16d41838afa835303bc04a829917560c945e581a90d7232ea0d4c095068a2f5c5cf883b179a083c2c481ff035216d2077c29903fe0a642da80ef012a08349a28afa81df1eb404a829901de083c55040ef85322eac07781db29ca025465d40ef85322eac04a8bcd03b6077407782f717aa0bec5e5883b173d0bee3f3809506fa1d4c17d92b717790bee3c982990b6601cc04a968113264b3c4e88b9e85ef02545eb41db80e6076c2da40ef812a2f442da8cbb012a2f449a282f7177a02545eb80ef02061fcc052938313862f3c0b5842485ef02549a28bd717a227dc3f983a308164a6c0528649179d071e04a8bf3041a07fc58289ab16cd0606ac580950fb6083c54b820d15e20bdc0e382fb060e2dc438384d9170606043cb8ae9081e298c2718b7913a226ec180890b2cf10bde04a87db041a2bc41078a9709b2298c5bf83511372255427182f716f22e042fc952b09a50bde04a8b7f06a226dc46a87db041a2bc41078a9709b22e0c574840f09c62de4384883b16ee2ce400d828d148e0bda271c0950fb6083c54b820d29ca2bc21a8c09509b22e0c3c987db041e2a5c574840f14c6274441c835116f11366ac580950fb64d1440044d393562dd2216c9a10689108609881d28827087c17743db85ce05dc23e81a2868b009c148c29110c61e6c59387d2852361bc2e1863a847720cc72087190e2a2bb2100c73d06ed06ae3d3943c81130c0c0818291011106860ff8bf281d30c341e584fb07bd0376074834502a2052406e838301861f9c1dd8b9700ce07b41e6844881bb03a40a8815502920c0c0d080c317260be45cb8449079a03720d0c3dd07ea006c0fd8c750fb609d41ed8e23079d03a60d580e908260f72074c1ab058622ec0f9830302aa05242698c3d09b2054406180fb05421b745cb873f01d20f340b981a1200223ac11d964883430b0c45d81f31a0a108c05687c92b3a4ee40d096b481d3030c150863702aa03ec39f8b93043a0b0c45d8149187a267c50c8d05005603a405687c9310e))) (q (ReplayFast.packedGroup 6 0x42440438199017e293c39c82cf075502fe00c80bf0079036658780b98302054439e8739000e0e2c1d5407786b201da003c4a9000e03ba035c1ff161501662a580ee807b57c40e44031869618b2006c00d03a62e54018815502a238c425480ef000e00f402c847d239e0ab4709911e80b300345ca81d3006205440aa84a901de001c71891d9055a384c891403d801a074c01881511c62384c1fe403185d610bc7b5400d859e0034175803d006258b4035403d801a040a018c0511e3200c4175400d859e00f479e8301001900f619380b905760b3c7a682d11f2a1b2c01e896f1e16052c02c40b9820608d415d82cf1e9a0b447ca86cb04320394735803d12de0a4cbb88f0b1f0202bc030964b1de600ac0bd8dda80b30384735400d83a60b3c17582e71e9a0b447ca800d1f0203c446488fb00b20fe43f987fb06723e6202cc2eb00b201ae06c8f9880b30bacbf18f1900630cfc7b5400d83a60b3c1738f4d05a23e5436582eb0432024c0188f5b00b600347cc88c72fc65c04bb88f19015e04141998f0b020601ac22a8235170900c60e98415064e08d4074400d91be085436582eb00b63e64bf18f19066605744ab831306e218c4ad18dc304ae39ac7858059006202e400640f1a3f255cc7cb954f1e1503a60e982cf05d60b9c7a682d11f2a34c47cc87fb0cb60fe447e8879240d03960e982cf01c33dac134818081b30d047b5403d918e237c175832701b21fec7cc835b06ca3d6c7b58f1902ba00f206cc327119223ec1fc82ea818f11fc07740c185a213da052c46901dd024e0a380951552029454d8093028e02544df8b2b154e0c945518865155e0754554883b154a0ffc07783110a52120c35291cd0ea61cdc17040938342024c5878147012a2abc54d8aa9137e4c1455385f501ca2a7c0ff83a30b9203040e58aa506420664b038095277a2d440bf96b913aa0604077852921f5024e58780e5028e02540d08103075a2a6c0608aa5155e1e4c3f381d5155207fc2e481cb0642024c55180ef0a524a845258aa70ea6182c18740c1828e02545578793155216cc3f381d51076274455189b514060df2049c147012a2aa40d08a9f03fe17240cc8103155e07544df931928965e140b584931489016e19a865b0ff6016c3744081812a2d82037c209060100ee33a817c805f081c25e401f82a207da00ec6c908010056003837719e611ec24081df1dd5002636982a1126e0044010924a800b0c648f14001800a007402780c1000200bc5ca4001800a0074060804f149e005439c8005003a013c00480010bde178c2f485db02a20c0c00f837d0036312420b83d50302032c2248c292c9e00ea00fc1810bc617a443380cb162601bc2fd892d0f8e16eca87817c802b00740278015000a03740608a4e803b005400281e70a921d6200ac009000200142f785e30bd2176c27486710de21bdc399873518c200546138b9518760c0c00e8d050342038406c401d8ef6058200ac5e30bd217bc2ed8c6121920f8a004c219043a0024274873501ed002610c821d00360054011821b000200142f681f709be43241c187390e56320c61f8b6f06061454074813f1449000600280090432087400f81f709be000439581d903f61a2a000c219043a07dc10d801d018e17bc2f68e0d01021ce4049800102a20c0c054c13f0301024e1f7824c81030f7c0fb8843107e0e0c81482c3194656ec0b8830c803f002410e8219018e00142f784e90e461cd41f18e0d0f95002600285ef001219c43788adb0441002600285ef0bc617a42ed800903ce1cf43968843189207dc33c84ea8013031c26f8009003e1cac38e830b172a074c0ec814903f61324186846f07ee0434476401f800a0304027801f005f0c0c527401f800a17bc706800503a606840c08149040a2e54004804f0bde176c0e5841d162618ec591801f2b66096434883cf18361a64077401f972a1a1c09f4009809e00142f785e30bd2176c07d9221189206ac469815106062c4c4238c290f85001600f8735003e002401780a901260874040800518ed02a6613823703e631da049c01f005e1bdc3788671012600243998723034e14f45988c772842187431d402f803e1bc43388093001200bc05480f1043a03de1f182c308620e52078c3031662508458740a98fda007c004802f0bc2179c27286f71a0a0f8caa18c4903da0bec049402f81260c0c00f867109ba024c017889904321b0413c8c3b0e4602a456c40d9935e0d9c155874301e200d2054d77724d500be613801f09ca19c461d80e101b1007e00f8c27005e151444c854909b602a406cd33b161d02a600f802f0a9219e461d80e0805f024c181801f012602a40178c270d7e1deca0e8d450efe239422b8898805f0024054801f0cf2024c0d08279050a30ec07b80d9058606540bb84730066068c01781410a8103de0548093003e002438d82f9050a1cfc33c8c3b0342309c0f9823703061bb40f8801717b22f7436c93610c1222649ec8457242203dc38f41f1935e0adc12a40f785f2086407b8b188307080c68240f7a4de0d1c84840a9a122002438d801f184e015410c809301520df4ae488d7174a12dc44c8b292d262c3a054c0a91282219a054c01f0cf2309c04980090d7e1dec0c182ed0fa212d42d084f30c1222649d78b0e803f024c004830903ee0c0c20586dd0cea) (q (ReplayFast.packedGroup 6 0x420464f81bf18ea003407f803d017e18d431b80ef128203140d28b110d321c7c0d0884b1092219404a83a503662bf2007c3010606003c63f801591760092007c05d0602003c0a5811b029e2ce40428303172a086430e80150e721c9c01f8013005e24fc056806f0992063c30786dd039653bc1e4402f802a1ce402e800f02960c040288c17005d01460378300805f005439c800f029601440dc805d029e2ce41808303172a4adc5a084ab005e160200ac00f029601440dc805d023e045c08d814f167202141808303172a060430e80e9095218f4077894104b6005465b83990dba2e4c39f92b7039617c407881a116821a641e340f190ca29c4307405d8602003c0a58025029e014459c8303172a086439987352a8619cc25480ef12820174078893f197e1dcc1ad81cb05dd03c60c081a10d3201e41ec405d83020c1c0d0869900ba00d2007c00f0e6e2ff2007c05106060604180800f0c6e328401281590372152c39e873b01de250499a93bd0b2616943e981a116821a64255805da8562962007c3010606003c33b8c93194201ba007c05104320c04181836b01e208f4336800f00b903c61808011142a0a84037c025085e125a02ecb0d007a02fc2c985a5034a1f441e68b41092d003e10c800f00dd01461808303172a08644388cf506b201445d2823d0ec618dc074805d00df0064075405dabe22e940288cf5172a086401e80bf0b2616940d2818712be01bcc26886700b903a60a7814b17320226254801501dd01760fc8d050955010e1cb83e909f610140218267056e3cc2021cfbb09f60adc79f404182a2187439b87350e660c0418180430b2616642d1819900de010402e83e30da61b742578011019a278c4e483d30be21294b43802d2a3e1c0202ec4c920c21de449a4043a5a612bc07b404186020c0c0818041029657c40c0969d04464ef40a595f10206164c2d281a5011210a41a7404187ce009201fc84b047900b60008300804b00fc01680412102001c0aa802503a500fe0168041007e001c0aa873d01e203f201fc03f03a609fc130873901d211e201fc02d007e1ce406e402d805a00fc02e873d0085036e17482b505290176016803f0082001c39c80438586037a01fc041007d00b6020802d007f1cdc086402d808200b4003872d0e7a00cc0828043058600fc08481db08e606bc0ca82c901b62572016c033020a010c020866d050a074c11e8131005a014439d87390586076c0d783db032a09bc696805d122e2214670413785d20abc1724105820a225c13c8033008604dc3368497027609d40c0413b839e0abc17541378086041444b8279026e0604242827517fe1cf4239413780822ffc003410580822ffc082410d8e66001a082c737000d010e02080430e721cf40034043858605da020c10d020a074c0208043004a07da021c2c3021a04140e982610126010401986dd004a037c39e872b088e010c15a813702a5010e1518141050100961308279050a00940214137812606bc39c873d0e5600941758243090204dc077983918c904de09d814104210436000810501f9010e0218478820b01040008303172a0b0c082804f01720d341c14105860606041818b9500820b0c06f8739075503e616682b5054d03b60e5863a8083041439b873500021ccc52d804101f2503407640418e6e1ccc39a8041058611cc0d7827b034605dc240814101de024c22b85b9060610942564105820a1cdc3998a54820b2254236846b091a11a424587352b760104161825b02d2068c0bb83030276024a04fc09517cd01ae04f820d00d503ee2a280ee81e315141d880ee804b1cf40124041804a00fe161847302ee09b40ca40258352060400382ff00020094077896b007e004402780410e6a12bc076c2c3086901060198397075e0d5424080ec807f25aca269397007d009600382ff0002024c012804106c5009600382ff0002024c01280fd281a03c407c839707d204ec09b823881f3267400884ae81e303e4182402588ee024cb1b85b914ea041416180250e6a05dc0d1813b02d1009600382ff0002010c01980250e5611e2012c093000e03c409f80fb0049041600382ff000203f2021c0e90352024c0828007021a1cac39a80330086074c000828b281a25acb1b85b908ee29d409f8145189a03c407d813b057105161b18092827f08ac12482d904ba257432989651fbe258c0f095671a520b72021c1a9020a043404982ff00860d8a086c093058605dc0a281a2820b06a416180e90a361cf439b872d08e605dc0ca80330592017433f8653020a0bfc145810912ba3f7c4b281cd12c655c43be837502ca0f341c6410988ee0ec4000896a820b00cc329867f058605dc0e98105085604241d192c4820b0b0c15d82cf0766557c0d740fb812604ec0a08229042e0844329843d009e507c0e840f1844e0b541158755036d03b60a9828081d31ccc01987390e4e1cec16181a3059205dc0ca86c900ba2d2c0b480e902920c0418181af01be2e540e184a281d31ce4161873b03460514049409f813e2d1a072cadb10cd03660968a5c817302e402140bf833200f2043c46f03fe259a021c0d9017e010c84882bd03322984395804301da021c3dc80ea81c31a640d040bf8302024c06c80bf009603840cc909081c327540dd80ef0b8601ec0d086990e72094a05fc18101b2) (ReplayFast.packedGroup 6 0x37c39e839680fb00340e9860d01fa01cc305940d050609e4142807700fa1cf4736407d804a0f9c08181d304c2183407e80730e7a3e2c7cd80731f42118c2558f410342035433f83a32ae101de7c38e691f1a12a4063406b812a2fd402ec20f006901460cc97cf125a4b5c0228b50808f1cf48e1404380a20d440238779001a0afc16780e32a36010a028c05110ca011c3bc8073001a074c35f805d01be2ec45d284cd161d017663184b90705014602386ef0ef2009c0068587161d011e00688651409010e0419090806b0034049403382624242016c5c101dd007e335816e801f2bb459883e4801b0c0c180800f003e1cd439c873d005a011c00683bd011200cc6798ca10cee31fc0c0863b013a03bc34c81a10a6656749cd807705f900ce006802d0602007c39a87390e7a011c04482012d66003c019813b026e130c23d80ef013a01aa006c00f0c76007c395873d06021b740068025029614540288897005a1cd402396b3001e0274077808700fa0b7416c82f104910036028889706020c0c023802d003e1cf439c872b0e6a003c098800d097600d40a581e500ba0adc0218f9080bb4774021c2f1010d00d625480ef006a0adc03c91d8801b011c00f873d0e72003c00680ef048e12a2006c051112e0c0436e802d003e1cd402396b30e7a1ce439583030086003415b91e5239e017487784c5029614544748fe680870c0436e802d003e1cd402396b30e7a1cac007848108f6010c0a5851500fb1b0c037c477080e147404f4051860200b400f8735008e1cf439c800f072e0d54028863b013a03bc23d806f085e0eda037c0db006501461aa8397004a12a4077848108f6010a023c02d003e1ce439a830106062e540fb80470296316411d8180808f00b4180801f0e6a0c0c5ca8051008e109c1f04051803e1cac39e83010e6a00b41818b9503ee1b7428a83e9072e003c01980f909f602040ff809e808f007c39a802d06020c0c5ca81f70612000439c81791892011c31b867507da0a840088021079a10642b6845d0302061c04e823a808f2e5418481f702f231240008181008e319c2b6856b079a1062023cb9503ee0124088402d803e1cf439c872b0e6a0c0418181490172011c00080510292007c39583010e6a1ce439e8303040a02e40238b95000201bc0778457009e100c0168c670b7212b42d1859b310a02a2016c01f0e6a0c04181872b0e721cf40a480b9008e2e54102802d0c6a19d4054825906fe05ca037c04f08ee117c31b86e307ea0f2c2408a56808f081406984a901de01f40378e13008e003203ec205095203bc069807d1c26003475882ad00f101f625480ef166a01e4159839280f351448e5406f80de120423d8e9105663baa037c05d056642748558e95253e3ec202ecef708fa473a023c48108f63bac1568eae805b007c18180b9084e0c0c1808205003e1cf439c8735008e2e541e0802d00a3013c1a64047822a0a62021ce67056e3baa020cd5105621efa01fc0012dbd00d600680351cd2287c7c340359a0611ec733402f8b6616bc5f6401f803e00d40078301060618ec0398db314e60efc5b180dd01bd007e1808035003e003c211840d07120f9c081802f0c7601cc6d9898d025a0682017c00f081a007c2118095060200d40178303030223b45ad8a5d16ae0fec606824510aa2d841bc90e4806b007c0078301012a00d4211840d007e0e2201ac095003e0c0c0c0800f0602010401282c3006a568c31d821d032a10b40438a91048a12840d04041812a00fe1f78d74803f4a4c00f4035804a0b0c0a88017145e0f8a00fc095003d00be37b80010a9227941dd401f860606040078301005e1ccc39b8035007e2e541638a2f09520094077801f152a18ea01fc301001e00bc3998035007e1cdc391821d001224dc181818102b218ec9b7809d03422964077812d0d322d5c47683fb0102476c30f9800807f18ec1f1936f14b100d60178733001e0c0c0c08301040a38c431d936f14b224aa017c00f06020c0c0178205006a01f41808303040a00940a48155001e068452c812d03b201fc1c18b5707f61cfc38486dd0dc6580c9ea8b60806b0c04181815501a60604b229081037e00343e68040805f003c1808303005e055c01f8b95176232840238bf917a619dc44f87cd111606847fe80d8805f003c180802f01be01f452c402f86020094007840d06062e5404296b3005e00d42318342806b227445d8017025e07cc18f860f189100be0428b95004a103452c8017025e1b74447889707a60f341e881f30be200bc170860f19021d74280402f83022e9456780790955007e0d08a590d3200d2007c3010606010c1028149005e007c39a8733001e00940c0861d266a4ef42c985992ca610cc0e24043805e007c39a800f01ee0c02020c0e101dd00be00f8737001e0c0449b82cb0082056200fc00f06060604180801f005e1cac39c873d2e1201740378397008608ec019814b01f25c2c1f484fb00a101be1818301003e01740178739001e060410280ca80bb316499a8c2880870c04007802f0e720d5439597090e7a0c0c0c0823b02965c2c0218051813e0254258402f8602003c017803f80e6037a017c0dd0601007e0078301003e03740fb401f801e0c0400f83f50606060439c83cf04ea0f72007c30303020c0410c8b39001e034c02681550292)))) (q (q (ReplayFast.packedGroup 6 0x3b1c0d48ecd098e1b2465983270692009c36b8e7a835701cc39c8ed083533b1c7648ec508f60a6204ac0731da100be04a802e834f02544ec4107812a041a0cbc0952e8d05d604a8174831302545f6417b812a2c0a0a0c095141504de04a8a06819b034c0774057859e5302013c0350312061c0218027026604dc0c187bd028204ec0849735020605941208056804f0624099802706fa061c38d4027820606243068133004e03340c3813b026e4ea433a82d3096a087c197816100aa403c01a81658a4a05ea066c027019a038c579873905f103360c4801705fe061c01a813b026e090408280e90bca177c25a84b7019a1d1c013818112fa00b424380d90056065c0b280ca830f005c0c341a5838e25f20cac02d0b7a04b20c7c02d12f906263f38188831b0f3417a41898e7a0be203bc69900ed024604c8090830f0afc167801a801f0c5c0074091812200aa0c1c5d70bd60b8a0bfcfe91f6a09cc73a417b8a5e027a0bcc0d501dd031e00b80c700d505de26e839c82e311bc122860681b3036455f80ee82df0fe447c88f7115a230cb51816d80065dc2018c65f0ff656ac018405b8d96016a0b4c0a5021e517201fc71b007e1bea010c11d004203ba050c0731fba5b740504165957e169c05380fc82bf03dc0af4117822e00aa0b0c6750259057e08780a50239057605285168263034c05280ee814f04c4053415b82621c120acc131149d028e09880a2824f04c40934129826204a20abc13106ad04ae098812a8127056404940ff81fe024a02cc05901250236046809282ab0bdc04940f381e6024a0a9c549012505460aa8092829b0534049411b8236024a08bc1170125022e04580928297052c049414f956206c2004c21d001101c60e58070829310a40be414780e610e20a2c5af02bd0506099832c827f17dc301413d802e092a09dc01715a904deae48133802e1bfa053c477014d04be23b845a825b11dc230411f88ee1172077c4ad01dd047625280ee822b129c07741118a7203ba087c53f01dd043624c80ee82131134077410588a203ba07fc54701dd03f624780ee81f31b0407740f78d7a03ba078c6a901dd03a622780ee81c71ad407740e18d5a03ba06ec49f01dd036e24a80ee811b02340774091812203ba04cc09901dd036623680ee81ab11ac07740d38b7e03ba066c0270c9d031e1f78024818b0ef421a40b9a0f20ca483340ad851e0fcc13985ac815325440c040a180ee01aa006c00d212102763fd806a8137005c168940d12d616e402a86792a3e0864010809b120e0b841718af30d521cf4935409b8136005c484409b804206e4a06930500aa19e4a8f8a5112d616e45378219281a124c36b930500aa19e4a8f8a5112d616e401080170136027416882e2813b1194a04858f0432005c2f585ef0fca1f8c57986bb242a152c15d82791586034204dc017059d00860248079004219e4a06896b2a3e4c140508a5080af026c02b8ff9067a09aa010c0790092005c01086d70cea4e5ca8f8c67093a1f9c1c79305004e02440de85510b3e05b40cb894303ed015e04d901a804301e40109305132a015c2ea85e705c5015e03c802100ae06d41b7405780f20124010930508ba005c4ca809d091e127463386390c6a0d7c0f98721195a11043d58369070207ac8484021802e0e3c01380790092008402b8091089600aa02bc049002e015a010c049004202a40c6860b066d02a60558102810f005c17f405788be4f343f3805680ff005c1c7407d86a60e44a424079801a2c3a03bc043034101068f48efd08fe474a00bc07d001a074c02082850506005c16280fd18be1bdc00080c5008613b439e815a802f00340e980410506009403f8077002e0ddc39a80730239005e03b873d0e6e01cc00b407780fa1f9c03b873d0e6e0b7a03bc7e70dba0104006807f00fa02b417195c90cee01dc61380550f0a319a03bc1d3050a02a41418025010e01dc07782b700f102b603f800d03a60104141810f0fce0a1437b87352a860d840564041801a01fc03e80b90fce031c22382df0e6e010414b40c78dba003403e82cb244212e407e804f0e7a13b205cc01b01fa0c12056c093010e01dc07781331ce502a61d091d8808312bc06687e70dba01f43df80410562354c29b407f815201fc077800d01261494297807d0dee0004904809e815301fc077800d0102024a03fc00d00fd022610c821d003501fe03f851b03a61bdc00086c111e613dc25484b7124d01fe00681d3012601fc04985210a5a027c1288b0e80ff083c321407d801a182c306807f281a01f428d8093010203bc043c1d305060a1425440818a5e14ac321407f80fa01cc306807f102a003404980fd07c6550c09e81431e2101fe039860d001a03f406f81f7102206b203ec07300fa034c03f8081010e1cf406f408780fa01fc04180250102034c0398087102210bc255408780fe0204042c73d05c1020e0ab828303a5020639b807f80fa034c039860b0c1a01fc40a81a310d60474a068a2f112e550c8e6810f0e461ccc876800d1fca28ac8f084a9012a10ea03fc07d01a60e5c03f8283001a074a03fc60b0c1a01f40698397281a009408782b7239601fc25480c723b101fe03e8025056e034c1cb8377112e12ec0878285030209a48c1407d8c1a003407e807300fa20540c4407d8c1a003407e807300fa) (q (ReplayFast.packedGroup 6 0xbfc39e8181014e096c056406580a6136c2b6811e80b7014c02a82d300160cdc035805b023e0e7431c80352ad20bfc39e81f7030201ec1f88157267605cc1eb818d0065016e169805300aa002c26f815303ee087419b806b00e60bfc39e957b030201ec1f88037014e019452680eb020d01563388176809b19d40b0839d0f0a009a01bc0c900630184094400b8482002ca0680790062228c0d04031806a026c035940d158a083c3f0402b96620392005c22f00aa19e411b8219001600c401b8195059e0aec01585d70bb60f143048359062a04b4b0381f32ca60134068808d01221f0c0c5404d837a06643988169025500ae01b9607001607cc11b93610cf201540ca82190056066c0e08091265604b201bc97d0063013400581f300aa19e411b8219006203fc26d84d1006e04b42f881cb162618ec02a8679032a066c909403181e600c4049404d8062002c026805b01e60b4415d81e709de07d202dd6070cf201540ca821901fe136c09680692425013600581f3046e013426d84d101da17c2026c0f3009a002c02a821900b6019c15d826307860c6c08b95c080cf046c15d873080b700c4005806702360aec02d81f480cf002c018805504320aec1e180d700b70d6403340318296002c0f9803700b600c4079800b03e6015433c823704320554b03808b025a0dec015808d0c12033ca77403183e6002c01880f3006e016c02a8679043201c4bfe808d87865b4c089407180aa086400c80710c7500de02a82370432136c268814d26c20232018c00b03e6015411b8219006e18249b0803109a20534046c5f101d62c4c045863a8063016c02a800b0061016e079804d85a2079a01bc00b00aa19e410c812d011a2c4c018c0f30432052c15d87312da603aa005c00b059e00fa005c0fb0bb208bc02a8679025a0604005803100f600dc3bf8003076a068201bd33b12f9002e33c8055025a08dc3f687e704322b64117800b006303cc0a9803e801701cc0c081f302ae029c59685bd033606844338abf0d0a1a648c587a903f1000e0268003059e398c1688ecb05763aac365800b1d9e06c43fd80b5034e3b1432d824100b6481c75c897906b2223473d803701ce12fc04d806a8007002c0018ecb0e661cd465f8ec9244e0682001c0951d5601340d8800b1d9e3a2c33187fb0d96481c0188971000633e204ac1b100163b3c745834b0cc6013416082bf1d96398c3fd8039006208b431786c9115e3b344c787270e562adc3b2404d8362013474582b3054a0ac4765816f1d55013600b800b1d9e06c40d5809d1d95002e01a81b1012a3b2c05d8eab00160acc15b8e8b1cc6013400dc0c302b1002e05d8eab05763a2c0d8801b1cf60d2405e88af11f60afc73180951d960fe400581b10ff23b44263873d1d8d002e0d880bd115e02ec75582bb1d16006c73d83491162223444d82bf1cc600e401a80e70016082c0ba401b817a22c444688a911b602ec75582bb1d160afc7318039043a006c01a8d1d1a3202cc33a80530ae20b4c36b8167097e3ae40a780e7015e002c0588e6f053a0c4c3a087870326034c59880d501c205e493d89cb0222049a059c16b017a22c448a888d115e23ec45488db01763aac15d8e8b057e398c01c80951d96006c3a981b11a2e346c76281191a5a25840738559001602dc05980d902ce3ae40a7831307f21d143fe96313059059e1ae96d881b302ec75582bf017a025408c88b310f23b2c3348ec903524a943968ecc817b02ec75582bb1d160afc7318039012a3b2c32f801b03624864bd1822d1cf60984193814f017a3b3436480d91d8a0464375897512f2491c446896101ce156405896d91cde18d4334898b0195036633a85712db102f6ba082610036347468c87270e5a032c0d49575070e0b4c66b80d88177025476581b10d960ab40d68e8b0cbe06bc05d88c7119a22b443c92191cf648fc36b40bb812a3b2c0d68e8b0cbe06c415680bd029e02ec46d9771115228ea05ec167017a22ba0b3c167012a3b2c0d68e8b0cbe06c4156816d0459065e0dc897c817b059c04a8ecb03620ab4bb88003001602f20b3c1af0cea06b4745801b03620c9c1a496d90ae239ea05ec89b035e0a3404a81ad03ee00d410581751cf6059c1ae857129d502ee0d78443012a3b2c0d68e8b0cbe06c41568753006a345c68d8eb9029e5dc4001800b017602f41168313115e1d1444d88fb07f2082c10787fd032e174473d89390ae2158c0c441af812a3b2c0d8801b00d61fe4768873903620254765801b00d61fe4768873d035106b604a8ecb03620ab416781af1d8a04640d641af835e025476581b1055a0b3c73186770d96015436b8e7b135206cc75c41af897e06b476281af03670d6c12041af897e06b47628055012a3b2c0d882ad059e398c33b82190d960a3400d8eb9135239ec1b285712dd21fc431f82ee835b025476581b1055a0b3c19d8e62812b02540d5c0c705a102560d88e8b012a3aac16082b102df0b2c731409583623a2c15282d71cc600d439b81431d8d006e03f80170fe606c4765801b059e0aec33b8e631d5602d436581a71d8a026c02a802706b60d9475c89a91cf5006e76581ab1d92347468c8e8b035a3aac0fb801b012a201c40891fd002e1fcc01a81b102de0d24ab4804b1cf506b676580951d16005c15f8e63007206ac0d8873d0e56) (ReplayFast.packedGroup 6 0x8c63d87b7127620b4265402380fe1d4c042401f80020174008892f0c86006c207841100d6005c01a89b3136a1a8c4ac891b18f657cc0a284890ea605ac054810280370174237401980e600d400b84cf00d5005617f8180802300d44be93450019003e0008643013e01bc233870900134c440504007827200f2002c0d302bd000600680790002004400382ff0302002439580630df6079c0398005006a5f14aa7805b028621ba004c00900021bec00882ff006a0604019897d001e01ec00c93eb014e5b2400a401980021bec0038011097e3a4c734822b1de23bbc08080390d920cc465940158332000437d80070022018c0fb81e7002a00d2007c011006a002401980010df600144be81990c3a001c17f818100c607dc0f381dd005a003c0778015806e07a2007c0010022001c17f80630df613dc00285a10b2a03f4c428ae6801300d401980010df6001c00882ff03ce13dc01a80092d1a0594082820f08de003c02c81e8801f00d4008968d013e042c000800705fe0604031800530e624bc384817e80130004008800705fe060400a806b0df6001439f806309ee00d4004973503ba1e44a468123131614bc03d85a108de4ba4433892f081e003c33a8459014e114c00f82650ff6106c0b88ea6801f0004008800705fe060400a806b0df6018c0fb81e709ee00fc002812d001e0124229400980021bec003801100c607dc14e80c9000a1cfc10e84f7002a00d40b28037025203a403680cd0055001e01a897d006a00cc003872b00365c2c00082ff03020b3c0028dc30f72032a003c00105fe060416b82cf00e60014008873f001a24acabb8007083600140398181006a0064495807521e241241388a84800f4d3c006400180f2005400083ef00d5000601a8073000210840028011000e0a0c0e3802309ee03143918735001205940d14023802200040028007006a008c5b7401d841605ea002c035006601cc0088035000a1ccc39c872703ba1e44a3285a30b2a11c493e8121003a009417f818113e24fac0534025803a1ce43998073002a00d4210838300760a8435f86b708161824b23401d802200d484082850842018a002c727004e01cc00a8011006a12fc3998739003a0004005806b02ca477c85391e1004a001436482d3106a40ba00ec03502ca004439984f721021ce403984bf0346477c85391e1239a0094159801c804f009c39381cb0bb20c5c07c80e301e200d401886f5084200a2018c0f90302072c18b80e301ee03c40398015002200d432281d704b200ac210873300620aec15f89f101ba13da015c86700564ba2013c72701c603c401a802700a62b62013c0f901c603dc07881cb00e600540088035062e009c43384210e6600a40eb825900620aec15f84f7021254b44f881808063075c32285550e6603e401a842101c603dc07881cb0c3a004420982ef063a1d34191810300ae05240b181f7009635340c240298326017a013c1cb0c3a4ba42cb87a10c21009600a8011064e00940d1822504660e1419586690f8a0dcc13e4025864e00540088027230e41e41a58331230a009489e4027864e0054008833d070a429c05c80258cd21f141b9401580221834099818709e60a4439c8011004e0224099860d030e13cc25b8183096a248400a8079005a581c0488178802b005c17f8133002218340c384f303064ea409d8035009a01240c0816500ee573a008c011002a01e401280f5006a00a407d80a7033601849de80328053004400a8073059e00940c0873d0e7624aa008c0110302009600a82fe803700d495b80328023004407d4019841e05c2008c53b006a014c4be80330036005400980730df62344be28011085a501c0d0820f08de0e9c303401180f609844be8033033200a400c8011014e0092014c07b12fa00cc0cc8031004b24b40d088670d321cec77c401b802a004c39e813c802b00d439b873d00e600541c18147033e037c36e80c309c22e4ca7781e30065005601a8073000203ec39d873d0e6e1084041802500820ab415b8029003608c400a401b806a019c034847f00363e2a034c035003639b2033c03500363e6a014d12100523ada01dc6dd0c3a3124bfa81cb079200ea011cc390045019621f800a80c7002c060400f87d6040c14e800e80b7429c876826723b501660318199014501563a6874702e5013e193807d0155004e02a8013009e043406d940912f90156019804e80a7083c345404f8026016201dc61d29de07ba009c07300260684027803b09ba137c26d81532af61cec17f873d00a6060401b86991fd604d47cd403b806a019401d405385fe1cf4b3081808077014c005803b0739013e02d800b009d004e02d800b0026013e02a804f0935015602a81f702a2137cab4401380a6002c03480710cea0e7409780130efe1db403383d72a6a063496a863a80e3014c005817c80d30a74029800b09b613440a9873b0e7a01a420c8935079a480c0194069843a01cc03481031c9a0f341eb83d513da00ca034c675073625f2033c24f02061dfc1b640658092014c0cb40238046004400c808b12f9016e0088055003201cc005806709be054c0fb873b05fe1cf40648181014e2b7403d81351ced014e005805300aa019402d807109be01a2045c0bf006501c6032805b00a6019a034c29b03ed019e00c8035073a18d497f80730016))) (q (ReplayFast.packedGroup 5 0x174008892f081e003c0c08009076a0062004c001002600d400280810066006c02e8011125e103c0048607083645ca004c001030200d400280810026006c1b882452b46432a002c0010026006c02e8011125e190c34580350012148404f80a5003a01e4002860700160084077806b038e06040fe847511da040c0cc944b2c0e0242005c00100ba00143038079003a190c01a80090a42027c052801327ca1864345801100e603dc07c80e301e206840c0969b0c9e07f40b8855511da06642d38e17001602640068103050e013a005c00100ba1a2c32180350012148404f80a500264f9407180f10c9e00742aa861900f207f447681990b4e031c08a800b00a900360c081a10d2a01d4bb5827719022304017899b024900160008079003a017432180350012148404f80a500264f9430c868b033a001407180f1165e5e3432740058002004c02e8643006a0024290809f003a01e400281a1001a029400d8011125e103c039802101de219c0e38181076a106c8ba4005800206740528619008603dc00281310f3e493c0248c130b9e1eea00ec05d006a00b400e4009806a063c00f805d0012027c0528013006a00cc00d8011125e103c0398023238a009407c80f10e4e06040ae898b083605c487640258002006c02e8011125e103c00980730012027c052801f004647140d180350066047401080ef00ca01ac1f7841b05fe568c02d81808047000443387390041007e02e8009013e0294009803501a603dc002813100920694039803500ba1a2c00980330012027c00f861d030201642d3967f0f3e181c0b8839f2195007e2ab85e511c2391a004c00100360174008892f081e190c03980090069004e000801b00ba0044497840f0c8601cc01a851b0026043c04f80098e1206442c18008802700d44be8001002600d40ad851b003300040d0804300d60174321868b002224bc039803500660664a25801907d6005c2ae83a903124b5c1098180803300d401981990342170c02e868b0022040c49692d72f9e014442680452b2a1e7c5a240178002170c02e8011125e010c03587d90c8604fc00d840f006a01cc1f584371202240c48292cf257a246c40286152546181c2bf85830ea60d149274013800200d40ad801b00ba0044497840f0b6e005c0c4855100264f0411f806b0fae182c0fe88ed12fa06649a785072779004e000851b00360174008892f081e190c0398035136626d448f92bd12b2006400980790b7a00cc0cc801f28aa1d4cc268c8100d657ec081401f875a4cac0814017803e000402e8011125e190c00d840f082201ac00b84450bfa146c0a0813700e608fc05085cb0fbe) (q (ReplayFast.packedGroup 3 0x3ff4a6b97de800700040098035000a0204019801b00ba0044497840f00e6000c081800703020ea400b81a10d320e9c8ed80470836181a003c0010006040c0038035000a020400980730012068c39a82ff050621741cb4009800622ec17f4007800200d400280810026031c91d807b0029000e0008035000a02040098007018e0bfc0c0807b1d263bb41388002800f000401a80050102004c02e801100e60024003860700161eb41d19187010e219a005c001006a0014040801b00ba0044497840f0032003a003c097011e004c01a80050066006c02e8011125e103c007868b132e2d440034009800200d400280810036) (ReplayFast.packedGroup 1 0x1a897d000600040c082ff0512031a000c001006a0014040801300ba190c00d807304c201ec39c8ef50e4e1ccca90949123c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40038 : (runProg 6 (evenMask 217) (s40038,get4 s40038 0) p40038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h78 h87 h88 h92 h93 h96 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s40038 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3181,Z7211,(R u1 Z3 1)⟩,⟨(R u32 (R u16 Z789 16) 32),(R Z4164 u78 78),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨Z1563,Z5196,Z1563,Z1563⟩,⟨(R u45 Z2336 45),(R Z6540 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z163,Z3353,(R Z7451 u92 92),Z163⟩,⟨Z1025,(R Z4708 u112 112),Z1025,Z1025⟩,⟨Z1856,(R Z5501 u112 112),Z1856,Z1856⟩,⟨(R u49 Z2588 49),Z6760,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3614,(R Z7588 u92 92),(R Z299 u78 78)⟩,⟨(R u120 (R u88 Z1243 88) 120),(R Z4915 u78 78),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z2020,(R Z5867 u112 112),Z2020,Z2020⟩,⟨Z2785,Z6883,Z2785,Z2785⟩⟩,⟨⟨Z500,Z3821,(R Z7754 u92 92),Z500⟩,⟨Z1398,(R Z5086 u78 78),Z1398,Z1398⟩,⟨(R u43 Z2214 43),Z6214,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2989,Z7011,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3204,(R Z7256 u92 92),(R u65 Z28 65)⟩,⟨Z883,(R Z4236 u112 112),Z883,Z883⟩,⟨Z1617,(R Z5287 u112 112),Z1617,Z1617⟩,⟨(R u16 Z2455 16),Z6594,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z187,Z3452,Z7474,Z187⟩,⟨(R Z1091 u87 87),(R Z4759 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1881,(R (R Z5580 u87 87) u112 112),Z1881,Z1881⟩,⟨Z2652,Z6800,Z2652,Z2652⟩⟩,⟨⟨Z341,Z3675,Z7617,Z341⟩,⟨(R u93 Z1293 93),Z4949,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2053,Z5996,Z2053,Z2053⟩,⟨(R u120 Z2867 120),Z6933,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u107 Z554 107),Z3866,Z7781,(R u107 Z554 107)⟩,⟨(R u32 Z1419 32),(R (R Z5108 u78 78) u87 87),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u107 Z2238 107),Z6326,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3037 107),Z7033,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3260,Z7403,(R u1 Z45 1)⟩,⟨Z934,(R (R Z4402 u87 87) u112 112),Z934,Z934⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5358 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),Z6654,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3512,Z7500,(R u65 Z225 65)⟩,⟨(R u88 Z1125 88),Z4798,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1953,Z5672,Z1953,Z1953⟩,⟨(R u120 Z2673 120),Z6837,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z366,Z3716,(R Z7695 u92 92),Z366⟩,⟨Z1320,Z4999,Z1320,Z1320⟩,⟨Z2082,Z6058,Z2082,Z2082⟩,⟨Z2893,Z6958,Z2893,Z2893⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z3979 u78 78),Z7798,(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1496 93),(R Z5132 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u107 Z2277 107),Z6386,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3079,Z7098,Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u120 Z3292 120),Z7435,(R u65 Z115 65)⟩,⟨Z989,(R Z4604 u112 112),Z989,Z989⟩,⟨Z1781,(R (R Z5426 u87 87) u112 112),Z1781,Z1781⟩,⟨(R u49 Z2530 49),Z6716,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z269,Z3559,Z7538,Z269⟩,⟨Z1159,Z4880,Z1159,Z1159⟩,⟨Z1984,(R Z5818 u112 112),Z1984,Z1984⟩,⟨Z2734,Z6855,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z420 1),Z3773,Z7732,(R u1 Z420 1)⟩,⟨Z1351,(R Z5066 u78 78),Z1351,Z1351⟩,⟨Z2178,Z6100,Z2178,Z2178⟩,⟨Z2962,Z6991,Z2962,Z2962⟩⟩,⟨⟨Z750,(R Z4122 u78 78),Z7841,Z750⟩,⟨(R u93 Z1517 93),(R Z5170 u78 78),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2320 109),Z6442,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3134 109),Z7159,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3188,Z7226,(R u1 Z9 1)⟩,⟨(R u32 (R u16 Z793 16) 32),(R (R Z4170 u78 78) u112 112),(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R u32 Z1578 32),Z5214,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 Z2360 109),(R Z6554 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z167,Z3373,Z7455,Z167⟩,⟨(R u88 Z1034 88),(R Z4733 u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1863,Z5508,Z1863,Z1863⟩,⟨(R u113 Z2605 113),Z6782,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z309,Z3618,(R Z7595 u92 92),Z309⟩,⟨Z1257,(R Z4920 u78 78),Z1257,Z1257⟩,⟨Z2032,Z5956,Z2032,Z2032⟩,⟨Z2807,Z6895,Z2807,Z2807⟩⟩,⟨⟨(R Z508 u78 78),Z3830,(R Z7759 u92 92),(R Z508 u78 78)⟩,⟨Z1403,(R Z5090 u78 78),Z1403,Z1403⟩,⟨(R u43 Z2225 43),Z6232,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2994,Z7017,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3208,Z7263,(R u65 Z32 65)⟩,⟨Z906,(R Z4296 u112 112),Z906,Z906⟩,⟨(R u32 (R u16 Z1631 16) 32),(R Z5305 u112 112),(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨(R u49 Z2493 49),Z6599,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z191,Z3488,Z7479,Z191⟩,⟨Z1102,(R (R Z4763 u78 78) u112 112),Z1102,Z1102⟩,⟨Z1886,Z5590,Z1886,Z1886⟩,⟨(R u120 Z2660 120),Z6805,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z349 u87 87),Z3688,Z7623,(R Z349 u87 87)⟩,⟨Z1308,(R Z4961 u112 112),Z1308,Z1308⟩,⟨Z2060,Z6010,Z2060,Z2060⟩,⟨(R u120 Z2874 120),Z6938,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z559,Z3875,Z7785,Z559⟩,⟨(R u32 Z1424 32),(R (R Z5113 u78 78) u87 87),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2242,Z6334,Z2242,Z2242⟩,⟨(R u107 Z3045 107),Z7069,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3264,Z7410,(R u65 Z65 65)⟩,⟨Z958,(R Z4416 u87 87),Z958,Z958⟩,⟨Z1755,(R Z5385 u112 112),Z1755,Z1755⟩,⟨(R u113 Z2517 113),Z6674,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3522,(R Z7523 u92 92),(R u65 Z232 65)⟩,⟨Z1129,(R Z4818 u87 87),Z1129,Z1129⟩,⟨Z1962,(R Z5699 u112 112),Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z6843 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3737,Z7702,(R u88 Z382 88)⟩,⟨Z1324,(R Z5037 u112 112),Z1324,Z1324⟩,⟨(R u120 Z2091 120),Z6068,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u113 Z2924 113),Z6963,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4030 u112 112),Z7817,(R u109 Z659 109)⟩,⟨(R u93 Z1500 93),(R Z5137 u78 78),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2307 45),Z6406,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3092,Z7126,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3317,Z7439,(R u65 Z125 65)⟩,⟨Z997,(R Z4632 u112 112),Z997,Z997⟩,⟨(R u107 Z1815 107),Z5446,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2550 113),Z6725,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z273,Z3572,Z7552,Z273⟩,⟨Z1163,(R Z4896 u112 112),Z1163,Z1163⟩,⟨Z1988,(R Z5831 u112 112),Z1988,Z1988⟩,⟨(R Z2756 u56 56),Z6863,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z455,Z3795,(R Z7736 u92 92),Z455⟩,⟨(R Z1355 u92 92),(R Z5071 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2197,Z6134,Z2197,Z2197⟩,⟨Z2972,(R Z6995 u92 92),Z2972,Z2972⟩⟩,⟨⟨(R Z772 u80 80),(R Z4132 u78 78),Z7845,(R Z772 u80 80)⟩,⟨(R u32 Z1531 32),(R Z5175 u78 78),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u109 Z2324 109),Z6502,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3143 109),Z7164,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3196,Z7244,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4180 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1582 32),(R Z5229 u87 87),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6568 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z176,Z3385,Z7459,Z176⟩,⟨Z1046,Z4749,Z1046,Z1046⟩,⟨Z1870,(R Z5552 u87 87),Z1870,Z1870⟩,⟨(R u113 Z2617 113),Z6786,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z323,Z3633,Z7599,Z323⟩,⟨Z1278,Z4934,Z1278,Z1278⟩,⟨Z2043,Z5978,Z2043,Z2043⟩,⟨(R Z2811 u56 56),Z6900,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z512,Z3854,(R Z7768 u92 92),Z512⟩,⟨(R Z1409 u92 92),(R Z5096 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2229 107),Z6308,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2998,Z7024,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3220,Z7283,(R u1 Z37 1)⟩,⟨Z923,(R Z4352 u112 112),Z923,Z923⟩,⟨(R u32 Z1638 32),(R Z5333 u87 87),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u49 Z2502 49),Z6620,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3495,Z7483,(R u1 Z195 1)⟩,⟨Z1112,(R Z4779 u112 112),Z1112,Z1112⟩,⟨(R u45 Z1892 45),Z5629,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2664,Z6812,Z2664,Z2664⟩⟩,⟨⟨Z353,Z3694,Z7628,Z353⟩,⟨Z1312,(R (R Z4974 u87 87) u112 112),Z1312,Z1312⟩,⟨(R Z2072 u56 56),Z6026,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 Z2878 120),Z6943,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z579,Z3881,Z7789,Z579⟩,⟨Z1429,(R Z5119 u78 78),Z1429,Z1429⟩,⟨(R u43 Z2247 43),Z6342,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3065,Z7077,Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3270,Z7415,(R u65 Z69 65)⟩,⟨Z970,Z4484,Z970,Z970⟩,⟨Z1770,(R Z5398 u112 112),Z1770,Z1770⟩,⟨Z2522,Z6690,Z2522,Z2522⟩⟩,⟨⟨Z244,Z3536,(R Z7528 u92 92),Z244⟩,⟨(R u88 Z1134 88),(R Z4825 u87 87),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1970,Z5794,Z1970,Z1970⟩,⟨(R u113 Z2713 113),(R Z6847 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3760,Z7716,(R u88 Z391 88)⟩,⟨Z1333,(R Z5050 u112 112),Z1333,Z1333⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6078,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2942,Z6968,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z682 16),(R Z4052 u78 78),Z7828,(R u16 Z682 16)⟩,⟨(R u93 Z1506 93),(R (R Z5160 u78 78) u112 112),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2312 45),Z6416,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3102 u92 92),Z7138,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3321,Z7443,(R u65 Z130 65)⟩,⟨Z1004,(R Z4656 u112 112),Z1004,Z1004⟩,⟨(R u107 Z1828 107),(R Z5476 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2554 113),Z6739,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z286,Z3581,Z7560,Z286⟩,⟨Z1167,(R Z4905 u78 78),Z1167,Z1167⟩,⟨Z1992,(R Z5845 u112 112),Z1992,Z1992⟩,⟨(R u120 Z2763 120),Z6871,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z475,Z3810,(R Z7740 u92 92),Z475⟩,⟨Z1360,(R Z5075 u78 78),Z1360,Z1360⟩,⟨Z2201,Z6176,Z2201,Z2201⟩,⟨Z2978,(R Z7000 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z776,(R Z4142 u78 78),Z7852,Z776⟩,⟨(R u32 Z1535 32),(R Z5182 u78 78),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u109 Z2328 109),Z6518,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7189,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3200,(R Z7250 u92 92),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4188 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1592,(R Z5253 u112 112),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6582,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z182,Z3413,Z7467,Z182⟩,⟨(R Z1068 u29 29),(R Z4753 u78 78),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1876,(R (R Z5567 u87 87) u112 112),Z1876,Z1876⟩,⟨Z2648,Z6792,Z2648,Z2648⟩⟩,⟨⟨Z330,Z3653,Z7604,Z330⟩,⟨Z1284,Z4943,Z1284,Z1284⟩,⟨Z2048,(R Z5990 u92 92),Z2048,Z2048⟩,⟨(R u120 Z2818 120),Z6912,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u107 Z545 107),Z3861,Z7776,(R u107 Z545 107)⟩,⟨Z1415,(R Z5101 u78 78),Z1415,Z1415⟩,⟨(R u107 Z2234 107),Z6316,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3028 107),Z7029,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3236,Z7398,(R u1 Z41 1)⟩,⟨Z930,Z4368,Z930,Z930⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5339 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),Z6634,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3501,Z7488,(R u1 Z206 1)⟩,⟨(R Z1121 u24 24),Z4791,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1930 109),(R Z5644 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2669,(R Z6829 u92 92),Z2669,Z2669⟩⟩,⟨⟨(R u16 Z358 16),Z3710,(R Z7688 u92 92),(R u16 Z358 16)⟩,⟨Z1316,Z4988,Z1316,Z1316⟩,⟨Z2076,Z6044,Z2076,Z2076⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6950,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3885,Z7793,(R (R Z612 u80 80) u92 92)⟩,⟨Z1437,(R Z5125 u78 78),Z1437,Z1437⟩,⟨(R u107 Z2270 107),Z6350,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3074,Z7086,Z3074,Z3074⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z3277 32),Z7420,Z88⟩,⟨(R Z984 u87 87),Z4589,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1776,(R Z5411 u112 112),Z1776,Z1776⟩,⟨(R u49 Z2526 49),Z6700,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z262,Z3543,Z7533,Z262⟩,⟨Z1138,Z4868,Z1138,Z1138⟩,⟨Z1979,(R Z5809 u112 112),Z1979,Z1979⟩,⟨(R u113 Z2720 113),Z6851,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3765,Z7725,(R Z401 u80 80)⟩,⟨Z1341,(R Z5060 u78 78),Z1341,Z1341⟩,⟨Z2155,Z6086,Z2155,Z2155⟩,⟨Z2950,Z6983,Z2950,Z2950⟩⟩,⟨⟨Z688,Z4092,Z7833,Z688⟩,⟨(R u93 Z1513 93),(R Z5165 u78 78),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2316 109),Z6430,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3108 45),Z7142,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z159,Z3328,(R Z7447 u92 92),Z159⟩,⟨(R u88 Z1016 88),(R Z4700 u112 112),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1847,Z5487,Z1847,Z1847⟩,⟨(R u113 Z2558 113),Z6751,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3601,(R Z7578 u92 92),(R Z295 u78 78)⟩,⟨(R Z1173 u24 24),(R Z4909 u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1996,(R Z5855 u112 112),Z1996,Z1996⟩,⟨(R u120 Z2775 120),Z6877,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z484,Z3816,(R Z7749 u92 92),Z484⟩,⟨Z1381,(R Z5081 u78 78),Z1381,Z1381⟩,⟨Z2205,Z6198,Z2205,Z2205⟩,⟨Z2985,Z7004,Z2985,Z2985⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R Z4156 u78 78),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨(R Z1544 u29 29),(R Z5190 u78 78),(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨(R u45 Z2332 45),Z6532,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3173,Z7196,Z3173,Z3173⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3182,Z7216,(R u1 Z4 1)⟩,⟨(R u16 Z790 16),(R Z4166 u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1571 u78 78) u96 96),Z5202,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u45 Z2337 45),(R Z6542 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z164,Z3357,(R Z7452 u92 92),Z164⟩,⟨(R u88 Z1027 88),Z4724,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1858,(R Z5502 u112 112),Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z6763,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z3615,(R Z7590 u92 92),Z300⟩,⟨(R u120 (R u88 Z1246 88) 120),(R (R Z4916 u78 78) u112 112),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z2021,(R Z5868 u112 112),Z2021,Z2021⟩,⟨Z2787,Z6886,Z2787,Z2787⟩⟩,⟨⟨Z501,Z3823,(R Z7755 u92 92),Z501⟩,⟨Z1399,(R Z5087 u78 78),Z1399,Z1399⟩,⟨(R u43 Z2222 43),Z6218,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2990,Z7012,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3205,Z7259,(R u65 Z29 65)⟩,⟨Z894,(R Z4258 u87 87),Z894,Z894⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z5293 u112 112),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨Z2456,Z6596,Z2456,Z2456⟩⟩,⟨⟨Z188,Z3454,Z7475,Z188⟩,⟨Z1095,(R Z4760 u78 78),Z1095,Z1095⟩,⟨Z1882,(R Z5584 u87 87),Z1882,Z1882⟩,⟨(R Z2653 u56 56),Z6801,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z344,Z3680,Z7618,Z344⟩,⟨(R u93 Z1299 93),Z4951,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2054,Z6002,Z2054,Z2054⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6935,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u107 Z556 107),Z3868,Z7782,(R u107 Z556 107)⟩,⟨(R u32 Z1420 32),(R (R Z5109 u78 78) u87 87),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u107 Z2239 107),Z6328,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3041 107),Z7035,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3261,Z7405,(R u65 Z62 65)⟩,⟨Z936,(R (R Z4404 u87 87) u112 112),Z936,Z936⟩,⟨Z1731,Z5360,Z1731,Z1731⟩,⟨(R u113 Z2514 113),Z6658,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3517,Z7513,(R u65 Z226 65)⟩,⟨Z1126,(R Z4808 u112 112),Z1126,Z1126⟩,⟨Z1955,Z5678,Z1955,Z1955⟩,⟨Z2674,(R Z6839 u92 92),Z2674,Z2674⟩⟩,⟨⟨(R u16 Z368 16),Z3719,(R Z7696 u92 92),(R u16 Z368 16)⟩,⟨Z1321,Z5021,Z1321,Z1321⟩,⟨(R u120 Z2085 120),(R Z6062 u92 92),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u49 Z2902 49),Z6960,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z3980 u78 78),Z7803,(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1497 93),(R (R Z5133 u78 78) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2278 107),Z6388,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3080,Z7103,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u120 Z3295 120),Z7436,(R u65 Z116 65)⟩,⟨Z991,Z4616,Z991,Z991⟩,⟨Z1782,Z5435,Z1782,Z1782⟩,⟨(R u49 Z2531 49),(R Z6721 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z270,Z3561,Z7541,Z270⟩,⟨Z1160,(R Z4884 u112 112),Z1160,Z1160⟩,⟨Z1985,(R Z5823 u112 112),Z1985,Z1985⟩,⟨Z2743,Z6856,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z434 65),Z3774,(R Z7733 u92 92),(R u65 Z434 65)⟩,⟨Z1352,(R Z5067 u78 78),Z1352,Z1352⟩,⟨Z2180,Z6110,Z2180,Z2180⟩,⟨Z2965,(R Z6992 u92 92),Z2965,Z2965⟩⟩,⟨⟨Z761,(R Z4124 u78 78),Z7842,Z761⟩,⟨(R u93 Z1518 93),(R Z5171 u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2321 109),Z6446,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3137 109),Z7160,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3189,(R Z7238 u92 92),(R u1 Z12 1)⟩,⟨(R u32 (R u16 Z794 16) 32),(R (R Z4171 u78 78) u112 112),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R u32 Z1579 32),(R Z5217 u112 112),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u109 Z2361 109),(R Z6556 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z172,Z3375,Z7456,Z172⟩,⟨(R Z1039 u92 92),Z4734,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1864,(R (R Z5516 u87 87) u112 112),Z1864,Z1864⟩,⟨(R u113 Z2613 113),(R Z6783 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z310,Z3619,(R Z7596 u92 92),Z310⟩,⟨Z1258,Z4929,Z1258,Z1258⟩,⟨Z2035,Z5962,Z2035,Z2035⟩,⟨(R Z2808 u56 56),Z6896,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z509,Z3842,(R Z7762 u92 92),Z509⟩,⟨Z1404,(R Z5093 u78 78),Z1404,Z1404⟩,⟨(R u107 Z2226 107),Z6298,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2995,Z7021,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3209,Z7264,(R u65 Z34 65)⟩,⟨Z907,Z4302,Z907,Z907⟩,⟨(R u32 Z1632 32),(R Z5306 u112 112),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u49 Z2495 49),Z6600,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z192,Z3489,Z7480,Z192⟩,⟨Z1103,(R Z4765 u78 78),Z1103,Z1103⟩,⟨Z1887,(R Z5593 u112 112),Z1887,Z1887⟩,⟨(R u120 Z2661 120),(R Z6808 u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z350 u87 87),Z3689,Z7625,(R Z350 u87 87)⟩,⟨Z1309,Z4964,Z1309,Z1309⟩,⟨Z2062,Z6012,Z2062,Z2062⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6940,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z565,Z3876,Z7786,Z565⟩,⟨(R u32 Z1425 32),(R (R Z5114 u78 78) u87 87),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u43 Z2243 43),Z6336,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3047,Z7071,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3265,Z7412,(R u65 Z66 65)⟩,⟨Z959,(R Z4418 u87 87),Z959,Z959⟩,⟨Z1756,Z5387,Z1756,Z1756⟩,⟨(R u113 Z2518 113),Z6676,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3524,(R Z7525 u92 92),(R u65 Z233 65)⟩,⟨Z1131,(R (R Z4821 u87 87) u112 112),Z1131,Z1131⟩,⟨Z1964,(R Z5701 u112 112),Z1964,Z1964⟩,⟨(R u49 Z2688 49),(R Z6844 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3756,Z7703,(R u88 Z385 88)⟩,⟨Z1325,(R Z5042 u112 112),Z1325,Z1325⟩,⟨(R u120 Z2094 120),Z6070,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u113 Z2928 113),Z6965,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4031 u112 112),Z7819,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1501 93),(R Z5157 u78 78),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2309 45),(R Z6410 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3099,(R Z7128 u92 92),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3318,Z7440,(R u65 Z126 65)⟩,⟨Z998,Z4644,Z998,Z998⟩,⟨(R u107 Z1818 107),(R Z5449 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2551 113),Z6726,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z277,Z3575,Z7553,Z277⟩,⟨Z1164,(R Z4897 u112 112),Z1164,Z1164⟩,⟨Z1989,Z5837,Z1989,Z1989⟩,⟨(R Z2757 u56 56),Z6865,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z459,Z3797,(R Z7737 u92 92),Z459⟩,⟨(R Z1356 u92 92),(R Z5072 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2198,Z6154,Z2198,Z2198⟩,⟨Z2973,(R Z6996 u92 92),Z2973,Z2973⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4134 u78 78) u87 87),Z7847,(R Z773 u80 80)⟩,⟨(R u32 Z1532 32),(R Z5176 u78 78),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u109 Z2325 109),Z6506,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3145 109),Z7166,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3197,Z7246,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4182 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1589,(R (R Z5230 u87 87) u112 112),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6572,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z177,Z3388,Z7460,Z177⟩,⟨(R Z1064 u29 29),Z4750,(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1873,(R (R Z5554 u87 87) u112 112),Z1873,Z1873⟩,⟨Z2626,Z6787,Z2626,Z2626⟩⟩,⟨⟨Z324,Z3635,Z7600,Z324⟩,⟨(R Z1279 u29 29),Z4935,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2044,Z5986,Z2044,Z2044⟩,⟨(R Z2812 u56 56),Z6902,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u43 Z522 43),Z3858,Z7772,(R u43 Z522 43)⟩,⟨(R Z1410 u92 92),(R (R Z5097 u78 78) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2230 107),(R Z6310 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3005 43),Z7026,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3232,Z7288,(R u1 Z38 1)⟩,⟨Z924,Z4362,Z924,Z924⟩,⟨(R u32 (R u16 Z1641 16) 32),(R (R Z5335 u87 87) u112 112),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u49 Z2505 49),Z6626,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3496,Z7484,(R u1 Z199 1)⟩,⟨Z1113,Z4781,Z1113,Z1113⟩,⟨(R u109 Z1918 109),Z5630,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2665 120),Z6813,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z354,Z3696,Z7629,Z354⟩,⟨Z1313,Z4979,Z1313,Z1313⟩,⟨(R Z2073 u56 56),Z6028,(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6944,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u16 Z582 16),Z3882,Z7790,(R u16 Z582 16)⟩,⟨(R u32 Z1430 32),(R Z5120 u78 78),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u43 Z2248 43),Z6344,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3067,Z7078,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u32 Z3271 32),Z7417,(R u65 Z70 65)⟩,⟨Z971,(R Z4494 u112 112),Z971,Z971⟩,⟨Z1771,Z5405,Z1771,Z1771⟩,⟨(R u49 Z2523 49),Z6694,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z247,Z3539,(R Z7530 u92 92),Z247⟩,⟨(R u88 Z1135 88),(R Z4833 u112 112),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1973,Z5795,Z1973,Z1973⟩,⟨(R u113 Z2714 113),Z6848,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z392,Z3761,Z7721,Z392⟩,⟨Z1338,(R Z5057 u78 78),Z1338,Z1338⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6080,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2946,Z6969,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z683 16),Z4062,Z7829,(R u16 Z683 16)⟩,⟨(R u93 Z1507 93),(R Z5162 u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2313 109),Z6418,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3103 u92 92),Z7139,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨Z139,Z3322,(R Z7444 u92 92),Z139⟩,⟨Z1005,(R Z4674 u112 112),Z1005,Z1005⟩,⟨(R u107 Z1830 107),Z5481,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2555 113),Z6742,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z289,Z3582,Z7561,Z289⟩,⟨Z1168,(R Z4906 u78 78),Z1168,Z1168⟩,⟨Z1993,(R Z5846 u112 112),Z1993,Z1993⟩,⟨(R u120 Z2771 120),Z6872,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z478,Z3811,(R Z7742 u92 92),Z478⟩,⟨Z1361,(R Z5076 u78 78),Z1361,Z1361⟩,⟨Z2202,Z6178,Z2202,Z2202⟩,⟨Z2979,Z7001,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z778 16),(R Z4143 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1536,(R (R Z5184 u78 78) u112 112),Z1536,Z1536⟩,⟨Z2329,Z6520,Z2329,Z2329⟩,⟨Z3158,Z7191,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3201,(R Z7251 u92 92),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4233 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1610 93),Z5257,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6586,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z184,Z3417,Z7468,Z184⟩,⟨(R u93 Z1076 93),(R (R Z4754 u78 78) u87 87),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1877,(R (R Z5572 u87 87) u112 112),Z1877,Z1877⟩,⟨(R Z2649 u56 56),(R Z6796 u92 92),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z331,Z3654,Z7608,Z331⟩,⟨(R u93 Z1286 93),Z4944,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2049,(R Z5991 u92 92),Z2049,Z2049⟩,⟨(R u120 Z2819 120),Z6915,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u107 Z547 107),Z3862,Z7777,(R u107 Z547 107)⟩,⟨Z1416,(R (R Z5102 u78 78) u87 87),Z1416,Z1416⟩,⟨(R u107 Z2235 107),Z6318,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3031 107),Z7030,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3237,Z7400,(R u1 Z42 1)⟩,⟨Z931,(R Z4376 u87 87),Z931,Z931⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5347 u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2509 113),Z6638,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3503,(R Z7491 u92 92),(R u1 Z211 1)⟩,⟨(R u88 Z1122 88),Z4792,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1931 109),(R Z5645 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2670,Z6830,Z2670,Z2670⟩⟩,⟨⟨Z360,Z3712,(R Z7690 u92 92),Z360⟩,⟨Z1317,Z4993,Z1317,Z1317⟩,⟨(R u120 Z2078 120),Z6046,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6953,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R Z613 u80 80),Z3886,Z7795,(R Z613 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5126 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2271 107),Z6366,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3075,Z7091,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u32 Z3280 32),Z7421,(R u1 Z89 1)⟩,⟨(R Z985 u87 87),Z4592,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1778,Z5415,Z1778,Z1778⟩,⟨(R u49 Z2527 49),Z6706,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z263,Z3553,Z7534,Z263⟩,⟨Z1140,(R Z4871 u112 112),Z1140,Z1140⟩,⟨Z1980,(R Z5810 u112 112),Z1980,Z1980⟩,⟨(R u113 Z2725 113),Z6852,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z406,Z3767,Z7726,Z406⟩,⟨Z1342,(R Z5061 u78 78),Z1342,Z1342⟩,⟨Z2175,Z6088,Z2175,Z2175⟩,⟨Z2958,Z6987,Z2958,Z2958⟩⟩,⟨⟨Z696,(R Z4102 u112 112),Z7836,Z696⟩,⟨(R u93 Z1514 93),(R Z5166 u78 78),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2317 109),Z6434,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3111 45),Z7144,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨Z160,Z3337,(R Z7448 u92 92),Z160⟩,⟨Z1018,(R Z4702 u112 112),Z1018,Z1018⟩,⟨Z1849,(R Z5489 u112 112),Z1849,Z1849⟩,⟨Z2575,(R Z6754 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z296,Z3602,Z7584,Z296⟩,⟨Z1174,(R Z4912 u78 78),Z1174,Z1174⟩,⟨Z2006,(R Z5856 u112 112),Z2006,Z2006⟩,⟨(R u120 Z2776 120),Z6879,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z488,Z3817,(R Z7750 u92 92),Z488⟩,⟨Z1382,(R Z5082 u78 78),Z1382,Z1382⟩,⟨Z2206,Z6204,Z2206,Z2206⟩,⟨Z2986,Z7005,Z2986,Z2986⟩⟩,⟨⟨(R u16 Z784 16),(R Z4157 u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1550 93),(R Z5191 u78 78),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u45 Z2333 45),(R Z6534 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3176,Z7198,Z3176,Z3176⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3184,(R Z7217 u92 92),(R u1 Z5 1)⟩,⟨(R u32 (R u16 Z791 16) 32),(R Z4168 u78 78),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨Z1572,(R Z5203 u112 112),Z1572,Z1572⟩,⟨(R u45 Z2338 45),(R Z6550 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z165,Z3359,Z7453,Z165⟩,⟨(R u88 Z1028 88),Z4728,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1859,Z5506,Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z6779,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z303,Z3616,(R Z7592 u92 92),Z303⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),(R Z4918 u78 78),(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96)⟩,⟨Z2022,Z5872,Z2022,Z2022⟩,⟨Z2802,Z6888,Z2802,Z2802⟩⟩,⟨⟨(R Z506 u78 78),Z3824,(R Z7757 u92 92),(R Z506 u78 78)⟩,⟨Z1400,(R (R Z5088 u78 78) u87 87),Z1400,Z1400⟩,⟨(R u43 Z2223 43),Z6226,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2991,Z7015,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3206,Z7260,(R u65 Z30 65)⟩,⟨Z904,Z4286,Z904,Z904⟩,⟨(R u32 Z1626 32),(R Z5298 u112 112),(R u32 Z1626 32),(R u32 Z1626 32)⟩,⟨(R u49 Z2490 49),Z6597,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z189,Z3458,Z7477,Z189⟩,⟨Z1100,(R Z4761 u78 78),Z1100,Z1100⟩,⟨Z1884,(R Z5585 u87 87),Z1884,Z1884⟩,⟨(R Z2654 u56 56),Z6802,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z347 u87 87),Z3684,Z7619,(R Z347 u87 87)⟩,⟨Z1304,Z4953,Z1304,Z1304⟩,⟨Z2056,Z6006,Z2056,Z2056⟩,⟨(R u120 Z2871 120),(R Z6936 u92 92),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u107 Z557 107),Z3873,Z7783,(R u107 Z557 107)⟩,⟨Z1421,(R (R (R Z5110 u78 78) u87 87) u112 112),Z1421,Z1421⟩,⟨(R u107 Z2240 107),Z6330,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3042 107),Z7036,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3262,Z7406,(R u65 Z63 65)⟩,⟨Z941,(R Z4410 u87 87),Z941,Z941⟩,⟨Z1742,Z5382,Z1742,Z1742⟩,⟨(R u113 Z2515 113),Z6660,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3519,Z7520,(R u65 Z227 65)⟩,⟨Z1127,Z4812,Z1127,Z1127⟩,⟨Z1956,Z5685,Z1956,Z1956⟩,⟨Z2678,(R Z6841 u92 92),Z2678,Z2678⟩⟩,⟨⟨(R u16 Z371 16),Z3722,Z7699,(R u16 Z371 16)⟩,⟨Z1322,(R Z5024 u112 112),Z1322,Z1322⟩,⟨(R u120 Z2087 120),(R Z6064 u92 92),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u49 Z2911 49),(R Z6961 u92 92),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z639 u29 29),Z3984,Z7807,(R Z639 u29 29)⟩,⟨(R u93 Z1498 93),(R Z5135 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2299 45),Z6398,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3089,Z7106,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u120 Z3301 120),Z7437,(R u65 Z117 65)⟩,⟨Z992,Z4624,Z992,Z992⟩,⟨Z1784,(R Z5438 u112 112),Z1784,Z1784⟩,⟨(R u49 Z2532 49),Z6722,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z271,Z3569,Z7545,Z271⟩,⟨Z1161,(R Z4889 u112 112),Z1161,Z1161⟩,⟨Z1986,(R Z5829 u112 112),Z1986,Z1986⟩,⟨Z2754,Z6857,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z437 65),Z3793,(R Z7734 u92 92),(R u65 Z437 65)⟩,⟨Z1353,(R (R Z5068 u78 78) u112 112),Z1353,Z1353⟩,⟨Z2195,Z6112,Z2195,Z2195⟩,⟨Z2968,(R Z6993 u92 92),Z2968,Z2968⟩⟩,⟨⟨Z764,(R Z4126 u78 78),Z7843,Z764⟩,⟨Z1519,(R Z5172 u78 78),Z1519,Z1519⟩,⟨(R u109 Z2322 109),Z6448,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3139 109),Z7162,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3191,Z7239,(R u1 Z18 1)⟩,⟨(R u32 (R u16 Z796 16) 32),(R (R Z4172 u78 78) u112 112),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u32 Z1580 32),Z5221,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u109 Z2363 109),(R Z6560 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z174,Z3378,Z7457,Z174⟩,⟨Z1042,(R Z4746 u112 112),Z1042,Z1042⟩,⟨Z1866,(R (R Z5527 u87 87) u112 112),Z1866,Z1866⟩,⟨(R u113 Z2614 113),Z6784,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z320,Z3620,Z7597,Z320⟩,⟨(R Z1275 u29 29),Z4931,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2038,Z5970,Z2038,Z2038⟩,⟨(R Z2809 u56 56),Z6897,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z510 u78 78),Z3843,(R Z7764 u92 92),(R Z510 u78 78)⟩,⟨(R Z1407 u92 92),(R Z5094 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2227 107),Z6300,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2996,Z7022,Z2996,Z2996⟩⟩⟩,⟨⟨⟨Z35,Z3210,Z7271,Z35⟩,⟨Z908,Z4338,Z908,Z908⟩,⟨(R u32 (R u16 Z1635 16) 32),Z5319,(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨(R u49 Z2496 49),Z6608,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z193,Z3491,Z7481,Z193⟩,⟨Z1104,(R Z4766 u78 78),Z1104,Z1104⟩,⟨Z1888,Z5595,Z1888,Z1888⟩,⟨Z2662,Z6809,Z2662,Z2662⟩⟩,⟨⟨(R Z351 u87 87),Z3690,Z7626,(R Z351 u87 87)⟩,⟨Z1310,Z4965,Z1310,Z1310⟩,⟨Z2064,Z6014,Z2064,Z2064⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6941,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u16 Z576 16),Z3878,Z7787,(R u16 Z576 16)⟩,⟨(R u32 Z1426 32),(R Z5115 u78 78),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u43 Z2244 43),Z6338,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3052,(R Z7072 u92 92),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3267,(R Z7413 u92 92),(R u65 Z67 65)⟩,⟨Z960,(R Z4450 u112 112),Z960,Z960⟩,⟨Z1768,Z5389,Z1768,Z1768⟩,⟨(R u113 Z2519 113),Z6682,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3525,(R Z7526 u92 92),(R u65 Z237 65)⟩,⟨(R u88 Z1132 88),(R Z4823 u87 87),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1965,Z5705,Z1965,Z1965⟩,⟨(R u49 Z2694 49),(R Z6845 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z386,Z3758,Z7704,Z386⟩,⟨Z1326,(R Z5048 u112 112),Z1326,Z1326⟩,⟨(R Z2097 u112 112),Z6072,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u113 Z2934 113),Z6966,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4032 u112 112),Z7822,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1503 93),(R Z5158 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2310 45),(R Z6412 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3100 u92 92),(R Z7136 u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3319,Z7441,(R u65 Z127 65)⟩,⟨Z999,Z4648,Z999,Z999⟩,⟨(R u107 Z1819 107),Z5473,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2552 113),Z6730,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z283,Z3578,Z7556,Z283⟩,⟨Z1165,Z4901,Z1165,Z1165⟩,⟨Z1990,(R Z5838 u112 112),Z1990,Z1990⟩,⟨Z2759,Z6869,Z2759,Z2759⟩⟩,⟨⟨Z469,Z3799,(R Z7738 u92 92),Z469⟩,⟨Z1358,(R Z5073 u78 78),Z1358,Z1358⟩,⟨Z2199,Z6156,Z2199,Z2199⟩,⟨Z2975,(R Z6997 u92 92),Z2975,Z2975⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4136 u78 78) u87 87),Z7850,(R Z774 u80 80)⟩,⟨(R u32 Z1533 32),(R (R Z5178 u78 78) u112 112),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u109 Z2326 109),Z6514,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7169,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3198,Z7247,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4184 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1590,(R Z5234 u87 87),Z1590,Z1590⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6574,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z178,Z3390,Z7463,Z178⟩,⟨Z1065,(R Z4751 u78 78),Z1065,Z1065⟩,⟨Z1874,(R Z5559 u87 87),Z1874,Z1874⟩,⟨Z2628,Z6788,Z2628,Z2628⟩⟩,⟨⟨Z325,Z3639,Z7601,Z325⟩,⟨(R u93 Z1281 93),Z4939,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2046,Z5988,Z2046,Z2046⟩,⟨(R u120 Z2815 120),Z6906,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u43 Z531 43),Z3859,Z7773,(R u43 Z531 43)⟩,⟨(R Z1411 u92 92),(R Z5099 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2232 107),(R Z6312 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3009 43),Z7027,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3234,Z7289,(R u1 Z39 1)⟩,⟨Z926,Z4364,Z926,Z926⟩,⟨(R u32 (R u16 Z1644 16) 32),(R Z5337 u87 87),(R u32 (R u16 Z1644 16) 32),(R u32 (R u16 Z1644 16) 32)⟩,⟨(R u113 Z2506 113),Z6628,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3498,Z7485,(R u1 Z200 1)⟩,⟨Z1114,(R Z4785 u87 87),Z1114,Z1114⟩,⟨(R u109 Z1924 109),(R Z5633 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2666 120),Z6814,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u16 Z355 16),Z3707,Z7631,(R u16 Z355 16)⟩,⟨Z1314,Z4982,Z1314,Z1314⟩,⟨(R Z2074 u56 56),Z6034,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6945,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z593,Z3883,Z7791,Z593⟩,⟨(R u32 Z1431 32),(R (R Z5122 u78 78) u112 112),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u43 Z2249 43),Z6346,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3070,Z7079,Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u32 Z3274 32),Z7418,(R u65 Z71 65)⟩,⟨Z982,(R Z4496 u112 112),Z982,Z982⟩,⟨Z1772,(R Z5409 u112 112),Z1772,Z1772⟩,⟨(R u49 Z2524 49),Z6696,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z251,Z3540,Z7531,Z251⟩,⟨(R u88 Z1136 88),(R Z4844 u112 112),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1975,(R Z5797 u112 112),Z1975,Z1975⟩,⟨(R u113 Z2718 113),Z6849,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u88 Z395 88),Z3762,Z7722,(R u88 Z395 88)⟩,⟨Z1339,(R Z5058 u78 78),Z1339,Z1339⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6082,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2947,Z6970,Z2947,Z2947⟩⟩,⟨⟨(R u16 Z685 16),(R Z4068 u87 87),Z7831,(R u16 Z685 16)⟩,⟨(R u93 Z1509 93),(R Z5163 u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2314 109),Z6422,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3104 u92 92),Z7140,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨Z141,Z3324,(R Z7445 u92 92),Z141⟩,⟨Z1009,(R Z4676 u112 112),Z1009,Z1009⟩,⟨Z1833,(R Z5483 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z6745,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z292,Z3585,Z7563,Z292⟩,⟨(R Z1169 u24 24),(R (R Z4907 u78 78) u87 87),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1994,Z5850,Z1994,Z1994⟩,⟨(R u120 Z2772 120),Z6873,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z480,Z3813,(R Z7747 u92 92),Z480⟩,⟨Z1362,(R Z5079 u78 78),Z1362,Z1362⟩,⟨Z2203,Z6182,Z2203,Z2203⟩,⟨Z2983,Z7002,Z2983,Z2983⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(R Z4144 u78 78),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨Z1538,(R (R Z5185 u78 78) u112 112),Z1538,Z1538⟩,⟨(R u45 Z2330 45),Z6526,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3169,(R Z7192 u92 92),Z3169,Z3169⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3202,(R Z7253 u92 92),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4234 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1611 93),Z5278,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6588,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z185,Z3447,Z7469,Z185⟩,⟨(R u93 Z1077 93),(R Z4755 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1878,(R (R Z5578 u87 87) u112 112),Z1878,Z1878⟩,⟨(R Z2650 u56 56),Z6797,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z333,Z3656,Z7612,Z333⟩,⟨(R u93 Z1287 93),Z4946,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2050,(R Z5992 u92 92),Z2050,Z2050⟩,⟨(R u120 Z2821 120),Z6916,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u107 Z548 107),Z3863,Z7778,(R u107 Z548 107)⟩,⟨Z1417,(R (R Z5103 u78 78) u87 87),Z1417,Z1417⟩,⟨(R u107 Z2236 107),Z6320,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3033 107),Z7031,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3255,(R Z7401 u92 92),(R u1 Z43 1)⟩,⟨Z932,(R Z4388 u87 87),Z932,Z932⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5349,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),Z6646,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3505,Z7492,(R u1 Z213 1)⟩,⟨(R u88 Z1123 88),(R Z4794 u112 112),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1939,(R Z5646 u112 112),Z1939,Z1939⟩,⟨(R u120 Z2671 120),Z6833,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u16 Z362 16),Z3713,(R Z7691 u92 92),(R u16 Z362 16)⟩,⟨Z1318,Z4994,Z1318,Z1318⟩,⟨Z2079,Z6050,Z2079,Z2079⟩,⟨(R u120 (R u88 Z2886 88) 120),Z6954,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3976,Z7796,(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1494 93),(R Z5129 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2272 107),Z6368,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3077,Z7094,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u32 Z3283 32),Z7422,(R u1 Z91 1)⟩,⟨Z986,Z4596,Z986,Z986⟩,⟨Z1779,Z5417,Z1779,Z1779⟩,⟨(R u49 Z2528 49),Z6710,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z267,Z3555,Z7535,Z267⟩,⟨Z1141,Z4875,Z1141,Z1141⟩,⟨Z1981,Z5814,Z1981,Z1981⟩,⟨(R u113 Z2726 113),Z6853,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3769,Z7728,(R u1 Z414 1)⟩,⟨Z1343,(R Z5064 u78 78),Z1343,Z1343⟩,⟨Z2176,Z6094,Z2176,Z2176⟩,⟨Z2959,Z6988,Z2959,Z2959⟩⟩,⟨⟨Z724,(R Z4104 u112 112),Z7837,Z724⟩,⟨(R u93 Z1515 93),(R (R Z5167 u78 78) u112 112),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2318 109),Z6436,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 Z3113 45),Z7152,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨Z161,Z3351,(R Z7449 u92 92),Z161⟩,⟨(R u88 Z1021 88),(R Z4704 u112 112),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1850,(R Z5494 u112 112),Z1850,Z1850⟩,⟨(R u49 Z2576 49),Z6755,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3604,Z7586,(R Z297 u78 78)⟩,⟨(R u88 Z1239 88),(R Z4913 u78 78),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2017,Z5861,Z2017,Z2017⟩,⟨Z2778,Z6880,Z2778,Z2778⟩⟩,⟨⟨Z489,Z3818,(R Z7752 u92 92),Z489⟩,⟨Z1385,(R (R Z5083 u78 78) u112 112),Z1385,Z1385⟩,⟨(R u43 Z2212 43),Z6206,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2987,Z7006,Z2987,Z2987⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R Z4160 u78 78),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨(R u93 Z1552 93),(R Z5192 u78 78),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u45 Z2334 45),(R Z6536 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3178,Z7200,Z3178,Z3178⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3185,Z7225,(R u1 Z8 1)⟩,⟨(R u16 Z792 16),(R (R Z4169 u78 78) u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u32 Z1577 32),Z5205,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u45 Z2339 45),(R Z6552 u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z166,Z3372,Z7454,Z166⟩,⟨Z1031,Z4732,Z1031,Z1031⟩,⟨Z1862,Z5507,Z1862,Z1862⟩,⟨(R u113 Z2604 113),Z6780,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z308,Z3617,(R Z7593 u92 92),Z308⟩,⟨Z1254,(R Z4919 u78 78),Z1254,Z1254⟩,⟨Z2026,Z5954,Z2026,Z2026⟩,⟨Z2805,Z6892,Z2805,Z2805⟩⟩,⟨⟨(R Z507 u78 78),Z3825,(R Z7758 u92 92),(R Z507 u78 78)⟩,⟨Z1401,(R Z5089 u78 78),Z1401,Z1401⟩,⟨(R u43 Z2224 43),Z6230,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2993,Z7016,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3207,Z7261,(R u65 Z31 65)⟩,⟨Z905,(R Z4294 u112 112),Z905,Z905⟩,⟨(R u32 (R u16 Z1628 16) 32),(R Z5304 u112 112),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u49 Z2491 49),Z6598,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z190,Z3460,Z7478,Z190⟩,⟨Z1101,(R Z4762 u78 78),Z1101,Z1101⟩,⟨Z1885,(R Z5586 u87 87),Z1885,Z1885⟩,⟨(R u120 Z2659 120),Z6804,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z348,Z3686,Z7622,Z348⟩,⟨Z1307,Z4958,Z1307,Z1307⟩,⟨Z2058,Z6008,Z2058,Z2058⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6937,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u107 Z558 107),Z3874,Z7784,(R u107 Z558 107)⟩,⟨Z1422,(R (R Z5112 u78 78) u87 87),Z1422,Z1422⟩,⟨(R u107 Z2241 107),Z6332,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3044 107),Z7068,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3263,Z7407,(R u65 Z64 65)⟩,⟨Z957,(R Z4414 u87 87),Z957,Z957⟩,⟨Z1754,Z5383,Z1754,Z1754⟩,⟨(R u113 Z2516 113),Z6670,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3521,(R Z7522 u92 92),(R u65 Z231 65)⟩,⟨Z1128,(R Z4814 u87 87),Z1128,Z1128⟩,⟨Z1959,(R Z5688 u112 112),Z1959,Z1959⟩,⟨Z2681,(R Z6842 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z380,Z3733,Z7701,Z380⟩,⟨Z1323,(R Z5031 u112 112),Z1323,Z1323⟩,⟨Z2088,Z6066,Z2088,Z2088⟩,⟨(R u113 Z2921 113),Z6962,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4029 u112 112),Z7814,(R u109 Z657 109)⟩,⟨(R u93 Z1499 93),(R Z5136 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2300 45),Z6400,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3090,Z7119,Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3313 u96 96) u112 112),Z7438,(R u65 Z118 65)⟩,⟨Z993,(R Z4630 u112 112),Z993,Z993⟩,⟨(R u43 Z1789 43),Z5441,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),Z6724,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z272,Z3570,Z7551,Z272⟩,⟨Z1162,(R Z4895 u112 112),Z1162,Z1162⟩,⟨Z1987,(R Z5830 u112 112),Z1987,Z1987⟩,⟨(R Z2755 u56 56),Z6858,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3794,(R Z7735 u92 92),(R u65 Z440 65)⟩,⟨(R Z1354 u92 92),(R Z5070 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2196,Z6118,Z2196,Z2196⟩,⟨Z2970,(R Z6994 u92 92),Z2970,Z2970⟩⟩,⟨⟨Z767,(R Z4130 u78 78),Z7844,Z767⟩,⟨(R u32 Z1530 32),(R (R Z5173 u78 78) u112 112),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u109 Z2323 109),Z6498,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7163,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3193,Z7242,(R u65 Z19 65)⟩,⟨(R u32 (R u16 Z797 16) 32),(R Z4178 u78 78),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u32 Z1581 32),(R Z5223 u87 87),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6562 u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨Z175,Z3380,Z7458,Z175⟩,⟨Z1045,Z4748,Z1045,Z1045⟩,⟨Z1867,(R Z5531 u87 87),Z1867,Z1867⟩,⟨(R u113 Z2616 113),Z6785,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z321,Z3632,Z7598,Z321⟩,⟨(R Z1276 u29 29),(R Z4932 u112 112),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2041,Z5972,Z2041,Z2041⟩,⟨(R Z2810 u56 56),Z6898,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z511 u78 78),Z3847,(R Z7765 u92 92),(R Z511 u78 78)⟩,⟨(R Z1408 u92 92),(R Z5095 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2228 107),Z6306,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2997,Z7023,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3211,Z7282,(R u1 Z36 1)⟩,⟨Z920,(R Z4350 u112 112),Z920,Z920⟩,⟨(R u32 (R u16 Z1637 16) 32),(R Z5322 u112 112),(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,⟨(R u49 Z2499 49),Z6616,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z194,Z3493,Z7482,Z194⟩,⟨Z1105,(R Z4767 u78 78),Z1105,Z1105⟩,⟨Z1889,Z5622,Z1889,Z1889⟩,⟨Z2663,Z6811,Z2663,Z2663⟩⟩,⟨⟨(R Z352 u87 87),Z3691,Z7627,(R Z352 u87 87)⟩,⟨Z1311,(R Z4967 u87 87),Z1311,Z1311⟩,⟨Z2067,Z6016,Z2067,Z2067⟩,⟨(R u120 Z2877 120),Z6942,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u16 Z577 16),Z3880,Z7788,(R u16 Z577 16)⟩,⟨Z1428,(R Z5118 u78 78),Z1428,Z1428⟩,⟨(R u43 Z2245 43),Z6340,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3063,Z7073,Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u32 Z3268 32),Z7414,(R u65 Z68 65)⟩,⟨Z962,(R Z4452 u112 112),Z962,Z962⟩,⟨Z1769,Z5394,Z1769,Z1769⟩,⟨(R u113 Z2521 113),Z6686,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3531,(R Z7527 u92 92),(R u65 Z239 65)⟩,⟨(R u88 Z1133 88),(R Z4824 u87 87),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1967,(R Z5791 u112 112),Z1967,Z1967⟩,⟨(R u113 Z2712 113),(R Z6846 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u88 Z389 88),Z3759,Z7714,(R u88 Z389 88)⟩,⟨Z1327,(R Z5049 u112 112),Z1327,Z1327⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6074,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2937 113),Z6967,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4050 u78 78),Z7823,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1504 93),(R Z5159 u78 78),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2311 45),Z6414,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3101 u92 92),Z7137,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3320,Z7442,(R u65 Z128 65)⟩,⟨Z1003,(R Z4654 u112 112),Z1003,Z1003⟩,⟨(R u107 Z1827 107),Z5474,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2553 113),(R Z6738 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z285,Z3579,Z7557,Z285⟩,⟨Z1166,(R Z4904 u78 78),Z1166,Z1166⟩,⟨Z1991,(R Z5844 u112 112),Z1991,Z1991⟩,⟨(R u120 Z2762 120),Z6870,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z471,Z3800,(R Z7739 u92 92),Z471⟩,⟨(R Z1359 u92 92),(R (R Z5074 u78 78) u87 87),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2200,Z6174,Z2200,Z2200⟩,⟨Z2976,(R Z6999 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R Z775 u80 80),(R Z4138 u78 78),Z7851,(R Z775 u80 80)⟩,⟨(R u32 Z1534 32),(R Z5181 u78 78),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u109 Z2327 109),Z6516,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7171,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3199,(R Z7248 u92 92),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4186 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1591,(R Z5242 u112 112),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6578,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z181,Z3412,Z7464,Z181⟩,⟨(R Z1067 u29 29),(R Z4752 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1875,(R (R Z5561 u87 87) u112 112),Z1875,Z1875⟩,⟨Z2637,Z6789,Z2637,Z2637⟩⟩,⟨⟨Z328,Z3641,Z7602,Z328⟩,⟨Z1283,Z4940,Z1283,Z1283⟩,⟨Z2047,(R Z5989 u92 92),Z2047,Z2047⟩,⟨(R u120 Z2816 120),(R Z6907 u92 92),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u107 Z542 107),Z3860,Z7775,(R u107 Z542 107)⟩,⟨(R u32 Z1414 32),(R Z5100 u78 78),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u107 Z2233 107),Z6314,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3018 43),Z7028,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3235,Z7292,(R u1 Z40 1)⟩,⟨Z927,Z4366,Z927,Z927⟩,⟨(R u32 (R Z1647 u24 24) 32),(R Z5338 u87 87),(R u32 (R Z1647 u24 24) 32),(R u32 (R Z1647 u24 24) 32)⟩,⟨(R u113 Z2507 113),Z6630,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3500,Z7487,(R u1 Z201 1)⟩,⟨Z1115,Z4790,Z1115,Z1115⟩,⟨(R u109 Z1925 109),(R Z5638 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2667 120),Z6817,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z357,Z3708,Z7632,Z357⟩,⟨Z1315,(R Z4986 u112 112),Z1315,Z1315⟩,⟨(R Z2075 u56 56),Z6042,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u120 (R u88 Z2882 88) 120),(R Z6949 u92 92),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z606,Z3884,Z7792,Z606⟩,⟨(R u32 Z1432 32),(R Z5124 u78 78),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u43 Z2250 43),Z6348,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3073,Z7081,Z3073,Z3073⟩⟩⟩,⟨⟨⟨Z87,Z3276,Z7419,Z87⟩,⟨(R Z983 u87 87),Z4508,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1774,(R Z5410 u112 112),Z1774,Z1774⟩,⟨(R u49 Z2525 49),Z6698,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z261,Z3542,Z7532,Z261⟩,⟨(R u88 Z1137 88),Z4846,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1976,(R Z5808 u112 112),Z1976,Z1976⟩,⟨(R u113 Z2719 113),Z6850,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u88 Z398 88),Z3763,Z7723,(R u88 Z398 88)⟩,⟨Z1340,(R (R Z5059 u78 78) u87 87),Z1340,Z1340⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6084,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2949,(R Z6982 u92 92),Z2949,Z2949⟩⟩,⟨⟨(R u16 Z687 16),Z4076,Z7832,(R u16 Z687 16)⟩,⟨(R u93 Z1510 93),(R Z5164 u78 78),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2315 109),Z6426,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3105,Z7141,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z158,Z3325,(R Z7446 u92 92),Z158⟩,⟨(R Z1014 u24 24),(R Z4698 u112 112),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1837,Z5485,Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6747,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3598,Z7566,(R Z294 u78 78)⟩,⟨(R Z1172 u24 24),(R Z4908 u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1995,(R Z5854 u112 112),Z1995,Z1995⟩,⟨(R u120 Z2774 120),Z6874,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z483,Z3814,(R Z7748 u92 92),Z483⟩,⟨Z1365,(R Z5080 u78 78),Z1365,Z1365⟩,⟨Z2204,(R Z6194 u92 92),Z2204,Z2204⟩,⟨Z2984,Z7003,Z2984,Z2984⟩⟩,⟨⟨(R u16 Z781 16),(R Z4154 u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1539,(R (R Z5186 u78 78) u112 112),Z1539,Z1539⟩,⟨(R u45 Z2331 45),Z6530,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3171,Z7193,Z3171,Z3171⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3203,(R Z7255 u92 92),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4235 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1614 93),(R Z5280 u112 112),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u16 Z2450 16),Z6592,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨Z186,Z3451,Z7473,Z186⟩,⟨(R u93 Z1088 93),(R Z4756 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1879,(R (R Z5579 u87 87) u112 112),Z1879,Z1879⟩,⟨(R Z2651 u56 56),Z6798,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z335,Z3672,Z7613,Z335⟩,⟨(R u93 Z1292 93),(R Z4947 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2051,Z5994,Z2051,Z2051⟩,⟨(R Z2839 u87 87),Z6932,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z551 107),Z3864,Z7779,(R u107 Z551 107)⟩,⟨(R u32 Z1418 32),(R (R Z5106 u78 78) u87 87),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u107 Z2237 107),Z6322,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3035 107),Z7032,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3258,Z7402,(R u1 Z44 1)⟩,⟨Z933,(R Z4392 u87 87),Z933,Z933⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5350,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),Z6650,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3506,Z7497,(R u65 Z221 65)⟩,⟨(R u88 Z1124 88),Z4797,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1943,Z5651,Z1943,Z1943⟩,⟨(R u120 Z2672 120),Z6835,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u16 Z364 16),Z3715,(R Z7693 u92 92),(R u16 Z364 16)⟩,⟨Z1319,(R Z4997 u112 112),Z1319,Z1319⟩,⟨(R u120 Z2081 120),Z6052,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2887 120),Z6956,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z615 u92 92),(R Z3978 u78 78),Z7797,(R Z615 u92 92)⟩,⟨(R u93 Z1495 93),(R Z5130 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2276 107),Z6372,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3078,(R Z7097 u92 92),Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3291,(R Z7434 u92 92),(R u1 Z100 1)⟩,⟨(R Z988 u87 87),Z4600,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1780,(R Z5423 u87 87),Z1780,Z1780⟩,⟨(R u49 Z2529 49),Z6712,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z268,Z3557,Z7536,Z268⟩,⟨Z1146,(R Z4878 u112 112),Z1146,Z1146⟩,⟨Z1982,Z5816,Z1982,Z1982⟩,⟨Z2731,Z6854,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z417 1),Z3771,Z7730,(R u1 Z417 1)⟩,⟨Z1350,(R Z5065 u78 78),Z1350,Z1350⟩,⟨Z2177,Z6098,Z2177,Z2177⟩,⟨Z2960,Z6990,Z2960,Z2960⟩⟩,⟨⟨(R u16 Z732 16),Z4116,Z7839,(R u16 Z732 16)⟩,⟨(R u93 Z1516 93),(R Z5169 u78 78),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2319 109),Z6438,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 Z3117 45),Z7158,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨Z162,Z3352,(R Z7450 u92 92),Z162⟩,⟨(R u88 Z1022 88),(R Z4706 u112 112),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1853,(R Z5500 u112 112),Z1853,Z1853⟩,⟨(R u49 Z2579 49),Z6758,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3613,Z7587,(R Z298 u78 78)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R Z4914 u78 78),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2018,(R Z5866 u112 112),Z2018,Z2018⟩,⟨Z2780,Z6882,Z2780,Z2780⟩⟩,⟨⟨Z499,Z3820,(R Z7753 u92 92),Z499⟩,⟨Z1397,(R Z5085 u78 78),Z1397,Z1397⟩,⟨(R u43 Z2213 43),Z6210,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2988,Z7008,Z2988,Z2988⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R Z4162 u78 78),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R u93 Z1554 93),(R Z5194 u87 87),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2335 45),(R Z6538 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3180,Z7201,Z3180,Z3180⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40038 ok40038)
