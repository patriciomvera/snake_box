import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s21929 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371657637358869921808) (lf 57349) (lf 57349)) (node (lf 31339370061863) (lf 855780691794182192) (lf 31339370061863) (lf 31339370061863)) (lf 132505178595529) (lf 16443662515)) (node (node (lf 92919001391241) (lf 900806791725006878) (lf 92919001391241) (lf 92919001391241)) (node (lf 1369129474381381648) (lf 8560226073697495678984) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 6510288921) (lf 3522833)) (node (node (lf 10035389090457605734408) (lf 123158724870216) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 35738356244511) (lf 9445746397716005191840) (lf 3260747)) (node (node (lf 7969822186296669536392) (lf 140752454778892) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7181295691) (lf 16040943787) (lf 3506559))) (node (node (node (lf 1597587) (lf 139647641436176) (lf 1597587) (lf 1597587)) (node (lf 1342104577679573002) (lf 1004407182856798264) (lf 1342104577679573002) (lf 1342104577679573002)) (lf 8265082710607389065360) (lf 2023655)) (node (node (lf 11476770955) (lf 139648580960286) (lf 11476770955) (lf 11476770955)) (node (lf 1378164161560985618) (lf 828759099197292592) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 1810635) (lf 3522847)) (node (node (lf 3422724115) (lf 131955623329876) (lf 3422724115) (lf 3422724115)) (lf 1614019) (lf 7047258149) (lf 3539285)) (node (node (lf 10551960965571011592206) (lf 1004403881905946644) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 100344237589254090412032012) (lf 69826572574823) (lf 10603749406))) (node (node (node (lf 1105927) (lf 954846692208443416) (lf 1105927) (lf 1105927)) (node (lf 1351821) (lf 1071979320014913604) (lf 1351821) (lf 1351821)) (lf 9003002018649834406084) (lf 14093884496544365527102)) (node (node (lf 918813498284261508) (lf 139649252048936) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 2007205) (lf 1153018272636338212) (lf 2007205) (lf 2007205)) (lf 8389402717) (lf 3326251)) (node (node (lf 14295408773) (lf 1004396184519131144) (lf 14295408773) (lf 14295408773)) (lf 7822338331541218279556) (lf 7449944167) (lf 3260771)) (node (node (lf 123156108132504) (lf 1004399484933111844) (lf 123156108132504) (lf 123156108132504)) (lf 131405532684431) (lf 17114718415) (lf 13423108168))) (node (node (node (lf 22541666230281) (lf 4295442460) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040419495) (lf 140748226887688) (lf 16040419495) (lf 16040419495)) (lf 1827033) (lf 3187075)) (node (node (lf 10671480971) (lf 954873077803057216) (lf 10671480971) (lf 10671480971)) (lf 1107989973884518550) (lf 1827023) (lf 3350935)) (node (node (lf 1253401) (lf 1004393985764278284) (lf 1253401) (lf 1253401)) (lf 99135754527527676485877768) (lf 132506789388457) (lf 3277173)) (node (node (lf 1315106069256880132) (lf 1004417077253636134) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 62127843434513) (lf 132507192074417) (lf 16107724912)))) (node (node (node (node (lf 155655) (lf 92368640737296) (lf 155655) (lf 155655)) (node (lf 31338833158153) (lf 936845485086998576) (lf 31338833158153) (lf 31338833158153)) (lf 132505178595473) (lf 68727329300565)) (node (node (lf 7379382255801213173892) (lf 1008893184392511518) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1450153) (lf 1153035862943596552) (lf 1450153) (lf 1450153)) (lf 14564368537) (lf 3424537)) (node (node (lf 97316511015049) (lf 116561923440716) (lf 97316511015049) (lf 97316511015049)) (lf 1432179870104240158) (lf 876645) (lf 3391821)) (node (node (lf 2080612379) (lf 1004399483456716814) (lf 2080612379) (lf 2080612379)) (lf 13758980235) (lf 13429788193594314408036) (lf 10939924496))) (node (node (node (lf 1409392645) (lf 86871619387416) (lf 1409392645) (lf 1409392645)) (node (lf 1400971) (lf 1062972119954849848) (lf 1400971) (lf 1400971)) (lf 942163) (lf 8389615675)) (node (node (lf 15944059559947) (lf 900812289283194920) (lf 15944059559947) (lf 15944059559947)) (node (lf 1515699) (lf 140749435043890) (lf 1515699) (lf 1515699)) (lf 2056415) (lf 3260709)) (node (node (lf 15944596496403) (lf 15033401440) (lf 15944596496403) (lf 15944596496403)) (lf 46734412161093) (lf 7852564549) (lf 3490139)) (node (node (lf 88521357615247) (lf 122606553661476) (lf 88521357615247) (lf 88521357615247)) (lf 8117504253868195217548) (lf 69826438291535) (lf 13087604776))) (node (node (node (lf 9597689991) (lf 139648178307096) (lf 9597689991) (lf 9597689991)) (node (lf 11879669927) (lf 1071979320820219984) (lf 11879669927) (lf 11879669927)) (lf 9003002017000365523092) (lf 9445881521099734106334)) (node (node (lf 43431850270727) (lf 524346) (lf 43431850270727) (lf 43431850270727)) (node (lf 12416606375) (lf 8560118009296671146032) (lf 12416606375) (lf 12416606375)) (lf 6241820701) (lf 3162419)) (node (node (lf 2080579607) (lf 1004407179635572744) (lf 2080579607) (lf 2080579607)) (lf 1630279) (lf 16577798375) (lf 3178861)) (node (node (lf 319523) (lf 1004410480049553444) (lf 319523) (lf 319523)) (lf 8781650092566125265038) (lf 62129856946225) (lf 13691805772))) (node (node (node (lf 79790579942186610048679940) (lf 8322023452) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040583335) (lf 7674593206973476683784) (lf 16040583335) (lf 16040583335)) (lf 1827015) (lf 3293443)) (node (node (lf 13892837519) (lf 1144026463994478656) (lf 13892837519) (lf 13892837519)) (lf 171528109367336) (lf 12986944728738600517712) (lf 3473729)) (node (node (lf 10330573011789929414664) (lf 1004403881369075724) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 114912455614601) (lf 1080992019110461608) (lf 3219847)) (node (node (lf 1324080283297005574) (lf 140752454991910) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 62128917192781) (lf 141303419347153) (lf 1597564)))) (node (node (node (node (lf 1106053) (lf 9664200720) (lf 1106053) (lf 1106053)) (node (lf 57728185999369) (lf 1071979318672736304) (lf 57728185999369) (lf 57728185999369)) (lf 132506252353741) (lf 16443547861)) (node (node (lf 7379454317793767399556) (lf 10603724830) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16174686377) (lf 7674638249566820237332) (lf 16174686377) (lf 16174686377)) (lf 761931) (lf 3473693)) (node (node (lf 97317584773257) (lf 13691224140) (lf 97317584773257) (lf 97317584773257)) (lf 17114325151) (lf 942187) (lf 3408207)) (node (node (lf 10671579275) (lf 1044957718626762766) (lf 10671579275) (lf 10671579275)) (lf 44535388921925) (lf 15906726093) (lf 10939990040))) (node (node (node (lf 4630814725) (lf 10201022488) (lf 4630814725) (lf 4630814725)) (node (lf 1400997) (lf 1004410481794383934) (lf 1400997) (lf 1400997)) (lf 1990867) (lf 68727732084845)) (node (node (lf 9887797112474035109892) (lf 1144006672785080360) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1466517) (lf 140750240350270) (lf 1466517) (lf 1466517)) (lf 1728667) (lf 3211559)) (node (node (lf 46731190509573) (lf 17046683772) (lf 46731190509573) (lf 46731190509573)) (lf 125907840344261) (lf 16443580645) (lf 3408225)) (node (node (lf 8191210140627843104910) (lf 122608298491966) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 8707854109071898083468) (lf 16175194343) (lf 548922))) (node (node (node (lf 13355835527) (lf 918821190502694940) (lf 13355835527) (lf 13355835527)) (node (lf 12819243175) (lf 140753327874156) (lf 12819243175) (lf 12819243175)) (lf 729111) (lf 9408965512754617893054)) (node (node (lf 9731956875) (lf 13690830906) (lf 9731956875) (lf 9731956875)) (node (lf 12819259559) (lf 1153035865627951152) (lf 12819259559) (lf 12819259559)) (lf 15101305045) (lf 3309875)) (node (node (lf 10671562903) (lf 1071979315988381704) (lf 10671562903) (lf 10671562903)) (lf 13893181639) (lf 16577781927) (lf 3342701)) (node (node (lf 1368227) (lf 1071979317867429924) (lf 1368227) (lf 1368227)) (lf 53331750412365) (lf 62129722499121) (lf 14228414548))) (node (node (node (lf 84122371432583) (lf 13825064988) (lf 84122371432583) (lf 84122371432583)) (node (lf 1071961176731369638) (lf 1153018270757289992) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 1630359) (lf 3227913)) (node (node (lf 26939175854093) (lf 116556554731584) (lf 26939175854093) (lf 26939175854093)) (lf 12416524441) (lf 1585320401457315920) (lf 3178821)) (node (node (lf 88520954929289) (lf 1004410478438940684) (lf 88520954929289) (lf 88520954929289)) (lf 128106595131529) (lf 1925227) (lf 3441021)) (node (node (lf 1324114368157466630) (lf 1004410480452206634) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 53331750363153) (lf 9445818464107210014896) (lf 17047249022)))) (node (node (node (node (lf 1204359) (lf 116557896908816) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034123428) (lf 1004407182454145074) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 123709085524113) (lf 17114783987)) (node (node (lf 5033271307) (lf 116558836432926) (lf 5033271307) (lf 5033271307)) (node (lf 16174686353) (lf 828752502127525924) (lf 16174686353) (lf 16174686353)) (lf 614427) (lf 3408159)) (node (node (lf 7674638247921714299016) (lf 131955220676686) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 175926222979120) (lf 1892547) (lf 3375445)) (node (node (lf 1279072873654468620) (lf 1004392886789505044) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 44535388872717) (lf 15906676941) (lf 1597468))) (node (node (node (lf 10000375941) (lf 109961363914776) (lf 10000375941) (lf 10000375941)) (node (lf 1450149) (lf 140752455188542) (lf 1450149) (lf 1450149)) (lf 102762974726248130400632900) (lf 1711436585663037532)) (node (node (lf 9731940485) (lf 116559507521576) (lf 9731940485) (lf 9731940485)) (node (lf 1515669) (lf 140751448309840) (lf 1515669) (lf 1515669)) (lf 9224371956932425629850) (lf 3195179)) (node (node (lf 14295408787) (lf 1004380791356112904) (lf 14295408787) (lf 14295408787)) (lf 117111747289221) (lf 16443547845) (lf 3514795)) (node (node (lf 123705863954585) (lf 17181179987) (lf 123705863954585) (lf 123705863954585)) (lf 100948774286038799349235726) (lf 140203773485263) (lf 524323))) (node (node (node (lf 22541129293831) (lf 92363272028188) (lf 22541129293831) (lf 22541129293831)) (node (lf 16040583345) (lf 7674485120582419595272) (lf 16040583345) (lf 16040583345)) (lf 778263) (lf 141304291786976)) (node (node (lf 113809185431687) (lf 1144037459110920250) (lf 113809185431687) (lf 113809185431687)) (node (lf 1107989974287270054) (lf 8781587032269226901566) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 778319) (lf 3359035)) (node (node (lf 1237139) (lf 1004384090159480844) (lf 1237139) (lf 1237139)) (lf 8486430125394151096454) (lf 62129454227529) (lf 3441009)) (node (node (lf 1315073083908046852) (lf 1004399485067329574) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 62127843434569) (lf 13577312604388730732592) (lf 15033720928))) (node (node (node (lf 84122371432581) (lf 1015836) (lf 84122371432581) (lf 84122371432581)) (node (lf 1450033) (lf 7674701293364533772296) (lf 1450033) (lf 1450033)) (lf 6510288981) (lf 3293455)) (node (node (lf 44533509398541) (lf 16107044928) (lf 44533509398541) (lf 44533509398541)) (lf 11585104751532957843482) (lf 141302345441441) (lf 3424585)) (node (node (lf 119307817394313) (lf 1062926485121818636) (lf 119307817394313) (lf 119307817394313)) (lf 8560262142083443769480) (lf 7449960523) (lf 3359103)) (node (node (lf 1892519) (lf 1099000916034355242) (lf 1892519) (lf 1892519)) (lf 123709085573325) (lf 9445818463007429755056) (lf 756683904920027152))))) (node (node (node (node (node (lf 90117) (lf 7527028265980833103888) (lf 90117) (lf 90117)) (node (lf 31339370061861) (lf 1004407182319927344) (lf 31339370061861) (lf 31339370061861)) (lf 114912858284177) (lf 9224480056519836713138)) (node (node (lf 110511187435657) (lf 918821190502924318) (lf 110511187435657) (lf 110511187435657)) (node (lf 1369155863667154984) (lf 8707800026287440527368) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 5973286937) (lf 3227925)) (node (node (lf 79724190736521) (lf 131954818023496) (lf 79724190736521) (lf 79724190736521)) (lf 69823350956091) (lf 9445746397716005126304) (lf 3293515)) (node (node (lf 7969822190145161576584) (lf 122606285078542) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 99740291179273090748661770) (lf 1941613) (lf 3539327))) (node (node (node (lf 7158066364012550996100) (lf 10200776728) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342130966965346338) (lf 1004410481391730744) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 8855446076609906966672) (lf 2056315)) (node (node (lf 10403045515) (lf 92363272175656) (lf 10403045515) (lf 10403045515)) (node (lf 11289920815357025861650) (lf 855780696961564720) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 2056413) (lf 3178789)) (node (node (lf 10403094675) (lf 14228095060) (lf 10403094675) (lf 10403094675)) (lf 1630403) (lf 7852630117) (lf 3359067)) (node (node (lf 10551960982613777399830) (lf 1004407180440879124) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 100344827939109294114947084) (lf 62129856897103) (lf 13087522846))) (node (node (node (lf 1006706695) (lf 123155503644696) (lf 1006706695) (lf 1006706695)) (node (lf 1941669) (lf 1099000917779185732) (lf 1941669) (lf 1941669)) (lf 8117540287063797563540) (lf 14093884494345342271550)) (node (node (lf 1171471) (lf 112155286831162) (lf 1171471) (lf 1171471)) (node (lf 2007189) (lf 8560118002699601379364) (lf 2007189) (lf 2007189)) (lf 6510321693) (lf 3178801)) (node (node (lf 954846693886673028) (lf 1004399483054063624) (lf 954846693886673028) (lf 954846693886673028)) (lf 8412634141899923931268) (lf 7047274535) (lf 3309923)) (node (node (lf 123156108132496) (lf 1004400584444756004) (lf 123156108132496) (lf 123156108132496)) (lf 8781650092566125297862) (lf 9372026984762366017742) (lf 13423370312))) (node (node (node (lf 40133852274697) (lf 475164) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040583339) (lf 7010501413119470108680) (lf 16040583339) (lf 16040583339)) (lf 1777863) (lf 3195139)) (node (node (lf 13892706443) (lf 13422362688) (lf 13892706443) (lf 13892706443)) (lf 1515577) (lf 2089183) (lf 3375425)) (node (node (lf 31337759301641) (lf 1004396184787566604) (lf 31337759301641) (lf 31337759301641)) (lf 99135754527527676485861384) (lf 128108474212521) (lf 3252619)) (node (node (lf 1384613) (lf 1044957720237375526) (lf 1384613) (lf 1384613)) (lf 53331750395977) (lf 141303419363505) (lf 1015843)))) (node (node (node (node (lf 155659) (lf 9371702673355143708688) (lf 155659) (lf 155659)) (node (lf 57728185999397) (lf 1004417077924724784) (lf 57728185999397) (lf 57728185999397)) (lf 123709085556937) (lf 1675407238955417700)) (node (node (lf 7379454313395251101828) (lf 10603675678) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1450129) (lf 936836692819181580) (lf 1450129) (lf 1450129)) (lf 15101272265) (lf 3375389)) (node (node (lf 114909770817679) (lf 9371900864724097204300) (lf 114909770817679) (lf 114909770817679)) (lf 1564831) (lf 942181) (lf 3457357)) (node (node (lf 3959660571) (lf 1004400582968360974) (lf 3959660571) (lf 3959660571)) (lf 15772278987) (lf 13429734148749317144652) (lf 9664225296))) (node (node (node (lf 2483134469) (lf 92369177608216) (lf 2483134469) (lf 2483134469)) (node (lf 1925291) (lf 1071979319209607224) (lf 1925291) (lf 1925291)) (lf 679955) (lf 8523833403)) (node (node (lf 15944059559941) (lf 1008898681950699560) (lf 15944059559941) (lf 15944059559941)) (node (lf 12416606357) (lf 1044936279357980728) (lf 12416606357) (lf 12416606357)) (lf 1826971) (lf 3309861)) (node (node (lf 46731190509587) (lf 139653010145376) (lf 46731190509587) (lf 46731190509587)) (lf 97926681079912863791333380) (lf 7852564517) (lf 3539291)) (node (node (lf 105014166282383) (lf 122606687879206) (lf 105014166282383) (lf 105014166282383)) (lf 8707800064226900869260) (lf 13503584177088541573222) (lf 1144021519011135528))) (node (node (node (lf 11208302727) (lf 756691601501437980) (lf 11208302727) (lf 11208302727)) (node (lf 12819243179) (lf 1062977070374420584) (lf 12819243179) (lf 12819243179)) (lf 729171) (lf 9445881521099733975230)) (node (node (lf 43432789811215) (lf 8322023482) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819308711) (lf 1153022671488221232) (lf 12819308711) (lf 12819308711)) (lf 8389369933) (lf 3195187)) (node (node (lf 1677910023) (lf 950373879711924232) (lf 1677910023) (lf 1677910023)) (lf 5302198343) (lf 15638257831) (lf 3195245)) (node (node (lf 352291) (lf 1004417077119418404) (lf 352291) (lf 352291)) (lf 8781650092016033906830) (lf 62129856913457) (lf 13825761358))) (node (node (node (lf 79791760605864921497911300) (lf 139646432968732) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040386703) (lf 7674611221371986198536) (lf 16040386703) (lf 16040386703)) (lf 2023647) (lf 3318163)) (node (node (lf 7600770206283894702214) (lf 13825065024) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 171527639466008) (lf 12986944728738600517712) (lf 3506497)) (node (node (lf 10330573028832560988180) (lf 950363984375562252) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 128106595147913) (lf 1049465172316979368) (lf 3375485)) (node (node (lf 1324114368224616482) (lf 1004399485335765034) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 53331750395921) (lf 141303419314385) (lf 17046683683)))) (node (node (node (node (lf 1138821) (lf 112159850332176) (lf 1138821) (lf 1138821)) (node (lf 128104984289447) (lf 1099000916437008432) (lf 128104984289447) (lf 128104984289447)) (lf 123709085556881) (lf 2023543)) (node (node (lf 1138699) (lf 109961766567966) (lf 1138699) (lf 1138699)) (node (lf 16174686353) (lf 1153018271562596372) (lf 16174686353) (lf 16174686353)) (lf 1007709) (lf 3490077)) (node (node (lf 114909770817673) (lf 139651667968076) (lf 114909770817673) (lf 114909770817673)) (lf 35738356228145) (lf 106994141370981130044981282) (lf 3440975)) (node (node (lf 1279038238836817932) (lf 1062972117136277518) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 59928551710789) (lf 132507057823949) (lf 10201096216))) (node (node (node (lf 9463472261) (lf 10201071640) (lf 9463472261) (lf 9463472261)) (node (lf 1400973) (lf 1044957721847988286) (lf 1400973) (lf 1400973)) (lf 1728659) (lf 1711436586065756268)) (node (node (lf 9731940491) (lf 112161460944936) (lf 9731940491) (lf 9731940491)) (node (lf 2007219) (lf 936856485370658884) (lf 2007219) (lf 2007219)) (lf 2056395) (lf 3227943)) (node (node (lf 10182981044251920580612) (lf 116008409620500) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 112713432342661) (lf 15638241477) (lf 3440993)) (node (node (lf 8191210140627843072142) (lf 122609506451536) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1695823) (lf 140203907735759) (lf 1597498))) (node (node (node (lf 7305658333200028598407) (lf 10603446300) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879637135) (lf 1099009165928333422) (lf 11879637135) (lf 11879637135)) (lf 680007) (lf 141304358904033)) (node (node (lf 113809185431691) (lf 13825065018) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819161239) (lf 8707908134668730171440) (lf 12819161239) (lf 12819161239)) (lf 15101305037) (lf 3178809)) (node (node (lf 10268893319) (lf 140751649439752) (lf 10268893319) (lf 10268893319)) (lf 15503794375) (lf 15503777959) (lf 3285391)) (node (node (lf 1400995) (lf 1099000915631702052) (lf 1400995) (lf 1400995)) (lf 62127843434573) (lf 13577312605488510992464) (lf 14227767363))) (node (node (node (lf 92918464454791) (lf 14227767324) (lf 92918464454791) (lf 92918464454791)) (node (lf 1071953479747289230) (lf 7674647250169005228040) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 2023575) (lf 3293449)) (node (node (lf 26939175854089) (lf 1144030862041055296) (lf 26939175854089) (lf 26939175854089)) (lf 12416524441) (lf 141302345474209) (lf 3260741)) (node (node (lf 88520954912905) (lf 936825693877698572) (lf 88520954912905) (lf 88520954912905)) (lf 128107132035209) (lf 7449976939) (lf 3473789)) (node (node (lf 1384615) (lf 1004417077522071594) (lf 1384615) (lf 1384615)) (lf 62127843385361) (lf 8892402629997261095088) (lf 139651063988348)))) (node (node (node (node (lf 1335431) (lf 123154966773776) (lf 1335431) (lf 1335431)) (node (lf 8560118005452542083208) (lf 1004410480989077554) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 132505178546321) (lf 2023667)) (node (node (lf 2885804043) (lf 123155906297886) (lf 2885804043) (lf 2885804043)) (node (lf 1466419) (lf 855774099891798052) (lf 1466419) (lf 1466419)) (lf 1007643) (lf 3440927)) (node (node (lf 7674638256168252850316) (lf 13825441870) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1597507) (lf 1925315) (lf 3391829)) (node (node (lf 10478164980977407000588) (lf 1004393986301149204) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 59928820162573) (lf 1080994218402152652) (lf 878294296917508126))) (node (node (node (lf 13221601413) (lf 112160387203096) (lf 13221601413) (lf 13221601413)) (node (lf 1450125) (lf 1004417079266902084) (lf 1450125) (lf 1450125)) (lf 102762089264516544363790356) (lf 2089087)) (node (node (lf 112709673787525) (lf 123156577386536) (lf 112709673787525) (lf 112709673787525)) (node (lf 2007225) (lf 140753058922600) (lf 2007225) (lf 2007225)) (lf 1810525) (lf 3244331)) (node (node (lf 10268876933) (lf 666607518017028104) (lf 10268876933) (lf 10268876933)) (lf 125907840311429) (lf 15369543845) (lf 3539297)) (node (node (lf 123705863954577) (lf 17181696160) (lf 123705863954577) (lf 123705863954577)) (lf 100949364644900102929465358) (lf 17114718443) (lf 1335360))) (node (node (node (lf 40133315338247) (lf 11274616860) (lf 40133315338247) (lf 40133315338247)) (node (lf 16040468623) (lf 7674512142180183867400) (lf 16040468623) (lf 16040468623)) (lf 974919) (lf 141304291786976)) (node (node (lf 10671497359) (lf 16107044922) (lf 10671497359) (lf 10671497359)) (node (lf 1107989974287270038) (lf 1153052359242137662) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 1040479) (lf 3391803)) (node (node (lf 10671546503) (lf 87970326142988) (lf 10671546503) (lf 10671546503)) (lf 1646665) (lf 62129453998121) (lf 3457393)) (node (node (lf 1315106069458231330) (lf 1004400584578973734) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 44535523123217) (lf 141303419363565) (lf 15033172035))) (node (node (node (lf 92918464454789) (lf 17046683676) (lf 92918464454789) (lf 92918464454789)) (node (lf 35737416572945) (lf 1153025967338799112) (lf 35737416572945) (lf 35737416572945)) (lf 5973385289) (lf 3375377)) (node (node (lf 10035389073414974177288) (lf 1015872) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 11585104749883086422042) (lf 141302345375905) (lf 3490121)) (node (node (lf 6789122479188201341064) (lf 1062972117002059788) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1663051) (lf 7449960491) (lf 3383707)) (node (node (lf 1384489) (lf 140752455024682) (lf 1384489) (lf 1384489)) (lf 132505178595533) (lf 8255348851) (lf 9663905808))))) (node (node (node (node (node (lf 155653) (lf 7600815242275805528080) (lf 155653) (lf 155653)) (node (lf 26940786647049) (lf 950367285326413872) (lf 26940786647049) (lf 26940786647049)) (lf 132506252353743) (lf 2007157)) (node (node (lf 110512261177481) (lf 927828389891883038) (lf 110512261177481) (lf 110512261177481)) (node (lf 1369155862660448272) (lf 8781587002582412951560) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 15101272277) (lf 3293461)) (node (node (lf 88520417992845) (lf 13422788680) (lf 88520417992845) (lf 88520417992845)) (lf 69823350956063) (lf 9445746397715736690848) (lf 3342667)) (node (node (lf 7969822190145161560200) (lf 1004392886386851854) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 13893214411) (lf 68727060930667) (lf 1597475))) (node (node (node (lf 1089541) (lf 1143997876691763224) (lf 1089541) (lf 1089541)) (node (lf 1342130965958639626) (lf 1004417078461595704) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 8855446076609906933904) (lf 8523849851)) (node (node (lf 7453250302387237781643) (lf 11274764328) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466515) (lf 1044931881311469616) (lf 1466515) (lf 1466515)) (lf 1810587) (lf 3195173)) (node (node (lf 7748434236364146507923) (lf 139652204838996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1663171) (lf 7315693637) (lf 3391835)) (node (node (lf 10551960982613777399822) (lf 1004410478975811604) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 130305886822541) (lf 69826572574799) (lf 918841537642201128))) (node (node (node (lf 2617319431) (lf 131951596797976) (lf 2617319431) (lf 2617319431)) (node (lf 1941645) (lf 1044957723055947856) (lf 1941645) (lf 1941645)) (lf 9003002018649834406036) (lf 115457101795695841518534718)) (node (node (lf 43431850270731) (lf 116553870213178) (lf 43431850270731) (lf 43431850270731)) (node (lf 16443023509) (lf 1153022670682914852) (lf 16443023509) (lf 16443023509)) (lf 6241820749) (lf 3211569)) (node (node (lf 1237015) (lf 1004400582565707784) (lf 1237015) (lf 1237015)) (lf 8412670170696942895236) (lf 7449927719) (lf 3342691)) (node (node (lf 123156108083344) (lf 1004403882979688484) (lf 123156108083344) (lf 123156108083344)) (lf 8191291231262545068174) (lf 1974385) (lf 954875282128011340))) (node (node (node (lf 40134926016521) (lf 116553870213148) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040419471) (lf 7674584199774221926408) (lf 16040419471) (lf 16040419471)) (lf 2023641) (lf 3227907)) (node (node (lf 10671480967) (lf 13690830912) (lf 10671480967) (lf 10671480967)) (lf 35737953443865) (lf 1826975) (lf 3408193)) (node (node (lf 31337759285257) (lf 1004399483322499084) (lf 31337759285257) (lf 31337759285257)) (lf 128106595147973) (lf 132506789159081) (lf 3449251)) (node (node (lf 1351813) (lf 1062972118746890278) (lf 1351813) (lf 1351813)) (lf 62127843418185) (lf 141303419347177) (lf 1335420)))) (node (node (node (node (lf 548883) (lf 9664151568) (lf 548883) (lf 548883)) (node (lf 31339370061833) (lf 1044957720908464176) (lf 31339370061833) (lf 31339370061833)) (lf 132505178579145) (lf 1675403390463279188)) (node (node (lf 7379454317793297612932) (lf 918821190502973470) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1974449) (lf 1153025967607234572) (lf 1974449) (lf 1974449)) (lf 15101272217) (lf 3391773)) (node (node (lf 88520417976457) (lf 123158993305676) (lf 88520417976457) (lf 88520417976457)) (lf 2089151) (lf 876647) (lf 3490125)) (node (node (lf 3959676955) (lf 1004403881503293454) (lf 3959676955) (lf 3959676955)) (lf 13893197963) (lf 132507057873101) (lf 13087408144))) (node (node (node (lf 4630618117) (lf 9371702677753190219800) (lf 4630618117) (lf 4630618117)) (node (lf 1450155) (lf 1099000916973879352) (lf 1450155) (lf 1450155)) (lf 1745107) (lf 17114816755)) (node (node (lf 42333143965709) (lf 11274813480) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443187379) (lf 140749837697080) (lf 16443187379) (lf 16443187379)) (lf 1728715) (lf 3326245)) (node (node (lf 15944596496389) (lf 16107143280) (lf 15944596496389) (lf 15944596496389)) (lf 97926681115943859833552900) (lf 6778560549) (lf 3318163)) (node (node (lf 8191075032088930599054) (lf 122606956314666) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 8707854109071898132620) (lf 132507192090831) (lf 475171))) (node (node (node (lf 13355786375) (lf 86865311154204) (lf 13355786375) (lf 13355786375)) (node (lf 11879669903) (lf 1071986468652433516) (lf 11879669903) (lf 11879669903)) (lf 729159) (lf 9445881521099197104318)) (node (node (lf 9961593089371192508422) (lf 139646432968762) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12416508055) (lf 7674701315354766327856) (lf 12416508055) (lf 12416508055)) (lf 6241755165) (lf 3227955)) (node (node (lf 2080563219) (lf 1004417075240370184) (lf 2080563219) (lf 2080563219)) (lf 6912811079) (lf 16040911047) (lf 3244397)) (node (node (lf 417827) (lf 1044957720103157796) (lf 417827) (lf 417827)) (lf 1712209) (lf 62129856716849) (lf 13826023502))) (node (node (node (lf 79791760605869319544422404) (lf 13422362652) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040583311) (lf 7010555456314998652936) (lf 16040583311) (lf 16040583311)) (lf 1826967) (lf 3326211)) (node (node (lf 1187857) (lf 1080980466318344256) (lf 1187857) (lf 1187857)) (lf 1515689) (lf 1585320401457348696) (lf 3522881)) (node (node (lf 10330573028832560988168) (lf 1004407179904008204) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 114912455598217) (lf 1080992019110232232) (lf 3391869)) (node (node (lf 10847144904496058220550) (lf 1004403883382341674) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 62127843418129) (lf 141303419314353) (lf 17046986878)))) (node (node (node (node (lf 1597573) (lf 9371864802941729341456) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 140752455073840) (lf 128105521160359) (lf 128105521160359)) (lf 132505178579089) (lf 8523800691)) (node (node (lf 1006739467) (lf 112160789856286) (lf 1006739467) (lf 1006739467)) (node (lf 11879653521) (lf 1153025968144105492) (lf 11879653521) (lf 11879653521)) (lf 761883) (lf 3522845)) (node (node (lf 114910844690577) (lf 116562057658446) (lf 114910844690577) (lf 114910844690577)) (lf 175926223028280) (lf 1892581) (lf 3457359)) (node (node (lf 10478164980977407000588) (lf 140752454795278) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 59928551710733) (lf 16175177957) (lf 13087473688))) (node (node (node (lf 10000343173) (lf 83571205734424) (lf 10000343173) (lf 10000343173)) (node (lf 1941675) (lf 1062972120357503038) (lf 1941675) (lf 1941675)) (lf 1744981) (lf 1711436586065756252)) (node (node (lf 112709673787531) (lf 8265069178910537269288) (lf 112709673787531) (lf 112709673787531)) (node (lf 16443138213) (lf 1044942876427747396) (lf 16443138213) (lf 16443138213)) (lf 1663131) (lf 3260711)) (node (node (lf 10268876947) (lf 630578720192692232) (lf 10268876947) (lf 10268876947)) (lf 125908377215173) (lf 16443613413) (lf 3473761)) (node (node (lf 8191210140077751713934) (lf 129757338665068) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 61028331806735) (lf 17114734831) (lf 116559171977280))) (node (node (node (lf 1122313) (lf 1144001175226662940) (lf 1122313) (lf 1122313)) (node (lf 16040468647) (lf 140753462091886) (lf 16040468647) (lf 16040468647)) (lf 974931) (lf 17249059056)) (node (node (lf 87420906365063) (lf 14227767354) (lf 87420906365063) (lf 87420906365063)) (node (lf 16577454247) (lf 1153025970560024632) (lf 16577454247) (lf 16577454247)) (lf 14832804045) (lf 3211577)) (node (node (lf 1253527) (lf 140752454746120) (lf 1253527) (lf 1253527)) (lf 15503843527) (lf 1908841) (lf 3342703)) (node (node (lf 1466531) (lf 140752454975524) (lf 1466531) (lf 1466531)) (lf 44535523155985) (lf 13577312605488510795824) (lf 14228676692))) (node (node (node (lf 92919001325703) (lf 15033171996) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071961176731369614) (lf 7674674271766769500168) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 9076798002143725928598) (lf 3178765)) (node (node (lf 44533509398543) (lf 15033172032) (lf 44533509398543) (lf 44533509398543)) (lf 34638576115755) (lf 141302345441489) (lf 3375433)) (node (node (lf 101715631349909) (lf 1004417075508805644) (lf 101715631349909) (lf 101715631349909)) (lf 8560262142083443769540) (lf 7315742795) (lf 3506557)) (node (node (lf 11342766215) (lf 1062972119015325738) (lf 11342766215) (lf 11342766215)) (lf 62128917192721) (lf 9445818464107209818288) (lf 6198790635077291409424)))) (node (node (node (node (lf 1597575) (lf 131951059927056) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034107016) (lf 1062972119552196658) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 132506252353681) (lf 17114783975)) (node (node (lf 5033517067) (lf 131951999451166) (lf 5033517067) (lf 5033517067)) (node (lf 1378133375235407890) (lf 1044925284241702948) (lf 1378133375235407890) (lf 1378133375235407890)) (lf 104576584825608356753915930) (lf 3473695)) (node (node (lf 7674638256168252850312) (lf 139651802185806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 565315) (lf 8929278100447367282850) (lf 3424597)) (node (node (lf 1279072873654419468) (lf 1004396185324437524) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 59928551661581) (lf 1957999) (lf 10603487262))) (node (node (node (lf 13221666949) (lf 113259898847256) (lf 13221666949) (lf 13221666949)) (node (lf 1941681) (lf 1044957722250641476) (lf 1941681) (lf 1941681)) (lf 102762974726248130400632852) (lf 14093884496544902529118)) (node (node (lf 13758505101) (lf 131952670539816) (lf 13758505101) (lf 13758505101)) (node (lf 16443187349) (lf 140753864228980) (lf 16443187349) (lf 16443187349)) (lf 6510321749) (lf 3260715)) (node (node (lf 117108257235077) (lf 122606285029384) (lf 117108257235077) (lf 117108257235077)) (lf 125908377182341) (lf 9003074085041038983332) (lf 3162467)) (node (node (lf 123705863905425) (lf 1004393987374891044) (lf 123705863905425) (lf 123705863905425)) (lf 100949364644900102929432590) (lf 140203773452495) (lf 548928))) (node (node (node (lf 13745036271621) (lf 92367298560028) (lf 13745036271621) (lf 13745036271621)) (node (lf 12819194023) (lf 792721504474628104) (lf 12819194023) (lf 12819194023)) (lf 581655) (lf 17248944352)) (node (node (lf 113810124972175) (lf 1015866) (lf 113810124972175) (lf 113810124972175)) (node (lf 1107986675349635222) (lf 1153035866970128452) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 778271) (lf 3506491)) (node (node (lf 1302679) (lf 122606285062156) (lf 1302679) (lf 1302679)) (lf 99135754527527676485877828) (lf 108807456308923179341512744) (lf 3482023)) (node (node (lf 10773348921001831055364) (lf 1004403883113906214) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 62128917192783) (lf 132507192107217) (lf 15033983072))) (node (node (node (lf 92919001325701) (lf 756691603112132638) (lf 92919001325701) (lf 92919001325701)) (node (lf 62126769446953) (lf 7674728314962298044424) (lf 62126769446953) (lf 62126769446953)) (lf 5973385241) (lf 3408145)) (node (node (lf 10035389090457605750796) (lf 17046683712) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 94905178124557991190806554) (lf 9445746397716005191888) (lf 3162443)) (node (node (lf 7969714099905612644488) (lf 1071979316256817164) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 5302231115) (lf 7181262891) (lf 3408255)) (node (node (lf 26940786663461) (lf 1004400585250062384) (lf 26940786663461) (lf 26940786663461)) (lf 114912858316945) (lf 7852679219) (lf 7526983229984559317008))))) (node (node (node (node (node (lf 90119) (lf 8264898028930557345808) (lf 90119) (lf 90119)) (node (lf 57727649128485) (lf 1004410480854859824) (lf 57727649128485) (lf 57727649128485)) (lf 123709085573265) (lf 68727329415253)) (node (node (lf 6198790635083801870468) (lf 954849988058759198) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1369155863667154960) (lf 9002947931467330224136) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 14564368585) (lf 3408153)) (node (node (lf 88520417992841) (lf 139651399532616) (lf 88520417992841) (lf 88520417992841)) (lf 69823216705567) (lf 843877) (lf 3375437)) (node (node (lf 1269787) (lf 1004396184921784334) (lf 1269787) (lf 1269787)) (lf 15772262603) (lf 68727060930637) (lf 9663963152))) (node (node (node (lf 2483101701) (lf 711652308303462424) (lf 2483101701) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 1044957721445335096) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 696403) (lf 8389615723)) (node (node (lf 1155085) (lf 92367298707496) (lf 1155085) (lf 1155085)) (node (lf 1990835) (lf 140749300826160) (lf 1990835) (lf 1990835)) (lf 1827019) (lf 3227941)) (node (node (lf 1220629) (lf 131956428636256) (lf 1220629) (lf 1220629)) (lf 1613893) (lf 7315693605) (lf 3473755)) (node (node (lf 10551960982613777367054) (lf 1062972117538930708) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 8707854109071898132676) (lf 69826438324303) (lf 1008913530189774888))) (node (node (node (lf 2617368583) (lf 10201563160) (lf 2617368583) (lf 2617368583)) (node (lf 1062946280492531852) (lf 1062963868517163088) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 9002984002601856041108) (lf 141304358985967)) (node (node (lf 17043571204103) (lf 123151745286202) (lf 17043571204103) (lf 17043571204103)) (node (lf 1098979476094877844) (lf 1153035864822644772) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 8389369941) (lf 3244337)) (node (node (lf 1677910035) (lf 1004403881100640264) (lf 1677910035) (lf 1677910035)) (lf 8412670172895966150788) (lf 16040927463) (lf 3342697)) (node (node (lf 303139) (lf 1004407181514620964) (lf 303139) (lf 303139)) (lf 8781650092566125297806) (lf 62129856946281) (lf 954875284275494988))) (node (node (node (lf 40134926082057) (lf 524316) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819161231) (lf 1153011673687425032) (lf 12819161231) (lf 12819161231)) (lf 1777815) (lf 3252619)) (node (node (lf 13892706439) (lf 112158508154944) (lf 13892706439) (lf 13892706439)) (lf 1405158271937216536) (lf 1843297) (lf 3440961)) (node (node (lf 10330428896601853558792) (lf 1004400582834143244) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 110514274869385) (lf 1080992019110461640) (lf 3187075)) (node (node (lf 1876133) (lf 1099000915765919782) (lf 1876133) (lf 1876133)) (lf 44535388905489) (lf 132507057856721) (lf 1015875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1143993478645497872) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728186064937) (lf 1062972119417978928) (lf 57728186064937) (lf 57728186064937)) (lf 114912724066449) (lf 16443662549)) (node (node (lf 7379454317793767399558) (lf 954849988058808350) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879653521) (lf 140748226986004) (lf 11879653521) (lf 11879653521)) (lf 14564270233) (lf 3440925)) (node (node (lf 114909770817677) (lf 131955086458956) (lf 114909770817677) (lf 114909770817677)) (lf 17114325151) (lf 942183) (lf 3359055)) (node (node (lf 10671579283) (lf 1004417075643023374) (lf 10671579283) (lf 10671579283)) (lf 1679437) (lf 16175177963) (lf 10200834072))) (node (node (node (lf 2483200005) (lf 83567179153432) (lf 2483200005) (lf 2483200005)) (node (lf 15906250923) (lf 140752455139384) (lf 15906250923) (lf 15906250923)) (lf 1728707) (lf 17114816747)) (node (node (lf 9887797105876965343236) (lf 92367298756648) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466533) (lf 1071961175657136190) (lf 1466533) (lf 1466533)) (lf 2056403) (lf 3162407)) (node (node (lf 46731190542357) (lf 139654083887216) (lf 46731190542357) (lf 46731190542357)) (lf 117111747322053) (lf 15906709733) (lf 3375457)) (node (node (lf 8191210140627843104918) (lf 122607358967856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8707854107422429315212) (lf 16175194347) (lf 1335354))) (node (node (node (lf 11208351879) (lf 86865713807388) (lf 11208351879) (lf 11208351879)) (node (lf 16040468651) (lf 1099008066416705644) (lf 16040468651) (lf 16040468651)) (lf 974937) (lf 9445881518900173848766)) (node (node (lf 87420906365067) (lf 13422362682) (lf 87420906365067) (lf 87420906365067)) (node (lf 16577405095) (lf 1153025970023153712) (lf 16577405095) (lf 16577405095)) (lf 8389369885) (lf 3277107)) (node (node (lf 2080563207) (lf 1062972116733624328) (lf 2080563207) (lf 2080563207)) (lf 5302181895) (lf 16040911015) (lf 3309933)) (node (node (lf 1351843) (lf 1062972118612672548) (lf 1351843) (lf 1351843)) (lf 44535523156041) (lf 62129722695729) (lf 14227767331))) (node (node (node (lf 79791760605869320014209028) (lf 13690830876) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 855780697633505422) (lf 7674638242969750470664) (lf 855780697633505422) (lf 855780697633505422)) (lf 2023623) (lf 3350935)) (node (node (lf 9346855575561) (lf 14227767360) (lf 9346855575561) (lf 9346855575561)) (lf 1515673) (lf 1585320401457348688) (lf 3547567)) (node (node (lf 10330573028832560971784) (lf 882782498349154316) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 128107668906181) (lf 1080992018976014504) (lf 3416479)) (node (node (lf 10847144904496058220550) (lf 1004407181917274154) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 62128917192777) (lf 141303419117745) (lf 17046683715)))) (node (node (node (node (lf 1138823) (lf 113259361976336) (lf 1138823) (lf 1138823)) (node (lf 6789194545579406164104) (lf 1004403883919212594) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 132506252353737) (lf 8523800679)) (node (node (lf 2885787659) (lf 113260301500446) (lf 2885787659) (lf 2885787659)) (node (lf 16174686377) (lf 792723705108496420) (lf 16174686377) (lf 16174686377)) (lf 1007691) (lf 3359007)) (node (node (lf 6493974569610265067656) (lf 123159127523406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 175926223028272) (lf 1876163) (lf 3539279)) (node (node (lf 1279072873654468628) (lf 122606285127700) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 59928820162629) (lf 16175177933) (lf 1335324))) (node (node (node (lf 13221568645) (lf 1143997876692058136) (lf 13221568645) (lf 13221568645)) (node (lf 15906201741) (lf 1099000917376532542) (lf 15906201741) (lf 15906201741)) (lf 64327135043605) (lf 1711436586065690716)) (node (node (lf 13758472331) (lf 113260972589096) (lf 13758472331) (lf 13758472331)) (node (lf 1515685) (lf 140750643003460) (lf 1515685) (lf 1515685)) (lf 2056347) (lf 3162411)) (node (node (lf 117108257235091) (lf 1004379691844468744) (lf 117108257235091) (lf 117108257235091)) (lf 125908377247941) (lf 15906676933) (lf 3490145)) (node (node (lf 88521357598865) (lf 130856850292846) (lf 88521357598865) (lf 88521357598865)) (lf 100949364644900102929465414) (lf 16175194319) (lf 116561319460928))) (node (node (node (lf 13745036271623) (lf 92362869375004) (lf 13745036271623) (lf 13745036271623)) (node (lf 12819243151) (lf 7674476113383164837896) (lf 12819243151) (lf 12819243151)) (lf 679959) (lf 17249059040)) (node (node (lf 9731956871) (lf 15033172026) (lf 9731956871) (lf 9731956871)) (node (lf 855785096216887446) (lf 1153035866164822072) (lf 855785096216887446) (lf 855785096216887446)) (lf 794719) (lf 3277113)) (node (node (lf 10671546515) (lf 1004380791624548364) (lf 10671546515) (lf 10671546515)) (lf 13893165191) (lf 62129454243913) (lf 3408241)) (node (node (lf 1351717) (lf 1004396186532397094) (lf 1351717) (lf 1351717)) (lf 53331750412361) (lf 13577312605488242360368) (lf 15033172003))) (node (node (node (lf 110511187370119) (lf 16107044892) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176731336846) (lf 1153022668803866632) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 1777753) (lf 3293453)) (node (node (lf 26939175837705) (lf 1144037459110920256) (lf 26939175837705) (lf 26939175837705)) (lf 11585104751532957909018) (lf 123709622460577) (lf 3408201)) (node (node (lf 101715094446217) (lf 1044957718492545036) (lf 101715094446217) (lf 101715094446217)) (lf 7969930299079227113608) (lf 7315742763) (lf 3539325)) (node (node (lf 1368199) (lf 1071979318270083114) (lf 1368199) (lf 1368199)) (lf 114912858317001) (lf 9445818464106941382832) (lf 83572547584016)))) (node (node (node (node (lf 1597579) (lf 9664692240) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 140752455090226) (lf 1400875) (lf 1400875)) (lf 8855446076609906966728) (lf 2089207)) (node (node (lf 9597722763) (lf 10604216350) (lf 9597722763) (lf 9597722763)) (node (lf 1378164162030886946) (lf 140748495519780) (lf 1378164162030886946) (lf 1378164162030886946)) (lf 1827037) (lf 3490079)) (node (node (lf 7674638256168252833928) (lf 123159530176596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 614467) (lf 1876069) (lf 3473749)) (node (node (lf 1302559) (lf 1004399483859370004) (lf 1302559) (lf 1302559)) (lf 100344827939109294114947140) (lf 69826572574827) (lf 10940039198))) (node (node (node (lf 13221798021) (lf 116558433779736) (lf 13221798021) (lf 13221798021)) (node (lf 15906250893) (lf 1062972120760156228) (lf 15906250893) (lf 15906250893)) (lf 134704470204565) (lf 14093884496544902398014)) (node (node (lf 13758472325) (lf 11275305000) (lf 13758472325) (lf 13758472325)) (node (lf 1351829) (lf 8560081973902582349860) (lf 1351829) (lf 1351829)) (lf 6510321741) (lf 3309867)) (node (node (lf 14295441557) (lf 1004392885984198664) (lf 14295441557) (lf 14295441557)) (lf 8412670172896167502018) (lf 1892455) (lf 3228003)) (node (node (lf 88521290481808) (lf 1004396186398179364) (lf 88521290481808) (lf 88521290481808)) (lf 100949364644899552838074382) (lf 17114718439) (lf 1597504))) (node (node (node (lf 22541129293829) (lf 1144006672784883740) (lf 22541129293829) (lf 22541129293829)) (node (lf 11476983951) (lf 936836692550746120) (lf 11476983951) (lf 11476983951)) (lf 974871) (lf 3162371)) (node (node (lf 13892722831) (lf 17046683706) (lf 13892722831) (lf 13892722831)) (node (lf 1107989974287171734) (lf 1153049061109858372) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 1843423) (lf 3162431)) (node (node (lf 1237127) (lf 1004392886252634124) (lf 1237127) (lf 1237127)) (lf 99135164195684672269221896) (lf 132506789404841) (lf 3178869)) (node (node (lf 10773348921001831055364) (lf 1004410480183771174) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 53331750412305) (lf 141303419363561) (lf 16107462768))) (node (node (node (lf 110511187370117) (lf 92369580261406) (lf 110511187370117) (lf 110511187370117)) (node (lf 62126769446929) (lf 1153029265873731592) (lf 62126769446929) (lf 62126769446929)) (lf 6510288969) (lf 3457297)) (node (node (lf 10035389090457605750792) (lf 8265069196502723313736) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1564735) (lf 8302034753247350751392) (lf 3244363)) (node (node (lf 7969822190145161576596) (lf 1099000914021089292) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 5167996939) (lf 16040960235) (lf 3473791)) (node (node (lf 31338833174565) (lf 1004403883784994864) (lf 31338833174565) (lf 31338833174565)) (lf 123709085573321) (lf 7986896947) (lf 86871082516496))))))
set_option maxRecDepth 524288 in
private def p21929 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1da435186cb0542001409081df14b607fc15c8a7484430b245398213150e17f459b8a65038e0884535822714d2094c2f08b0d14b1089e1108a6b059229cc1098a870bfa2cdc53281c7053e1b3c3a986b50d7a089c52c825b150a15ec2a28666844f026c0238b4d044d08861648a7304262a1c2fe8b3714ca071c1268249049e29645348a85008e151414f8b2103e1084e59b8a650442084c2938a83045e0884109824b14f20b245398b3714ca29ac17a86b30d761d8c13146b3849629e41648a7305ea2cdc5328221038e088a131c50b038e098a110c24b14f20b245398b3714ca071c28685e114d21acc542824f04b629ac52c82f5008e026c0f886b10ed21ae411046b38af615cc535822f150517861248255168629aa109c2130a7e092c53c82c914e62cdc53281c716662a14127825504b629ac5348a5905ea150c023809b1502089c29885e10d761d8c35981e903f615a2599c50f049629e41648a73166e29940e3854514d209241298a6b14b20bd4586c09b044e1aec3b182638d9a0a7a109c23d1506098c1098a8484c7092c53c82c914e62cdc53281c7049e095412d8a6b14d229641d2804704c5084e11e8a83049629e41648a73166e299410987690d720e941168a6a8bdb071c14e800503c10e960e382f51665084e54486b1166e29941d28a810a6217b415d8a7516a2084c53443a58d6208f454183a5049629e41648a73166e29940e38b4f041629ac17a8b330cc2076a333c1f1000e089a131c6bb0ec61acc0f8424b8496199c535424b84c62cdc532824b04ba29bc0fe8a688ccf098c59b8a65038e199c3b186bb16aa29bc0fe8a6904d2099c5ac4667966e29940e386b30cce094412b825914d2296454280470a8a07c2333c263166e2994537820303fa29d41658a68874b0aec53a4263966e29940e3826314d20974134826714d62a1452c8b570d761d8c35380248003071c35386b303ba00040f4426384c629ac59b8a65004a07b43518a590ece09b4333426384c62a142a2868505d31abc3b386a3004b2cdc53281c703b2076c0128031005e00ac293852b14fa296c52b8a83150e0e9458642c985d229a45ad86a30ece1adc35782a914ea2cdc53282c914de080c0e38b4103d607a4535850d16890ba61748a7916b61a8c3b386b7166e29940e3825d04d2099c5ac8a6a85d30aa453a82c914de0c4c59b8a6504062d6c35287690daa0ba25a8c54516a12d6e1548a75166e29941648a6f04062d6a5aac25916862cdc53281c704ae2d525adcb3714ca071c15982b1150e296c295802f03bd084e2a582130ad12d565aa8a5896b32a1452c8b578af62d52164cb5714d208b4535825105912d5e1168a6b055229d459b8a6503fe0b2412b8a5903db011c0e38b5703da141c28681db0cc22d525abc1c70d5e1ac43b387690d461ae40ed850916a90b2659b8a65038e08f411d8a830592295a5aac09b04492d4e268844496a3071c0ff81ea969f2cdc532824914d207fc5a04b4d8a1a07c2330cb230d450b262bb80970cc20b222a4c5490a392d263b186a703c12d1e04d86008ccf2a142a2857b168d18060e382208593025c59b8a65005629e40e386a30c02089411085090aee0bd45708a8314e608f4537820303fa29d41648a688c031a8c59b8a650056071c35d86670d9a180453481e103b2149c0fe8b4915052d2e2438474969308f453746018d462cdc532802b14f22d245408b4b0c0229ca297c52f0ad118062a581d1166e29940e381e103b2147c293852b0a5a07ec5418a8714fa1804190851d0b1e15a25a5c6a3166e299401581c705ea0784285829e96931a8c59b8a650056071c29081e0968f072c35786b703da2d160038224968715ec542465f8cbe003a331c663001d2d060e481eb03d215140238a8504ca296259fc1cd0bfa0a7a59ec7670d912cee25983ac96731b343b186ba868f0c841a347618ea61d8259bc24114ae0afc52d82af14e604841608a870bfa0734118824314d62a0c2bb8097044a1aec33386cd05411d462bb81cb012e0e742c587490cc3198435b82248cdf19bc3a84b358ece1aba3a2c7490b15153633386b28783144c337874480a30c8c02883c10a9a0d62599c57704452cc61898282965f1abc3b386c2965b1ac4595c7690d712ca6090829c8da71b243b386d28ceb2c8c33a4b27864200fc29d8342964b0c8401f853b06891a160e481ea8cd704cc335868496471d9c35b4b218d621da436543b1839a002415043ab876212841d54b1f87120eb233bc72d0ced2c760e481f096371d3458cc7630d4d2c5e293802f03c11cfe333873f0a252c56268848509fd2c4e0e5804703d915be3bd86968adb15bc28a856c940b137c216848508e90dbe26f83f9070a0f121b2c36f06ca11d24b6ca07140a11d24b5c96b12da11d2588cae9036a2c3e0c88022961b0c8421f8539068d2c2e24781809613123c0c14b078e622c163b7871a9607132421d819516031c743b2868e95ff1a3457ec76f0e612bee1be83a095f3117c22c863e95ef13841a8838507ee0f1257ac35107912bce1a884df07fe0f12578c4df0816134c27e4aef89ba063431581a515db18fc575c69f0e721e020c2c18b05ed05ee0c2846702f516262bb858895d3055c0c781b495cf135c23c84bd09d92b9625f83eb07412b8e5428a830b9229ba570c1c703b9) (ReplayFast.packedGroup 6 0x1b9a220c42d08812d0e05683d501f90036216800c8eb71d743ad416b88fa05aa5a0c25f05bd1cde39b87390dd60c6259bc12f032d088626e822083f70bbc0fd4445885a111210ac30102920c5410a82e896670c243724b2f860e2bb626d8aec8a23136c2884b21828204e40114b1588e211bc16d45538b6a197216cc4d7098218942a942d785ae11cc16c4b0d8d261ce43ba4aed95da068a584c15515fb12240bf421384260c5a571c127032d2a1e0aa848d05de05fa542c08316112a0e03c807100451b6e3b786da9503109c19484388c3b16ec30cc6190c3a1472376c6ef0dd929f63bf87158eba1c5219ec33d004529e65728a7589320662539c06302d929be13f831882d704bc0b545538c7e154c2764a6b883a140a222c13f088913a623f83ef09d129a6269841109f91d0636b85130ea61d02532c06302d10a1e0c48625060e02860cb80a1050d296623f83f109d514be261852e94af036c0e246a78b3a09d234bc6e30dd61dec39c86970e6e1a9c0d1494d885a2d4a4a5c52f02921cec0d186a18dde1a8240ac4d3082613fa3fec4c3090214bc0b587330d131d94344474d8ede1db431b42218442068a109c2130ef11c762d983c28bdb17b434b471b8c5e18b428e46df885a135422246cf885a1112220c32f0881174626084d70dc61cbc3b5831709de174431b46cb814e0662364c42d08811af639c87368d73062c0cb46b784461a1a35ac1890292077c0d146b382920ba2358c2ff062d024627183110b6a193a047c08f00220242357c6970ef61aa637183168d4f1144276469f8b7616fc28e46678b6a1922131c12f084e098a300c6290c69179626d85e48bdb1dec397428789b60a1a2f2c4ed0e5e1dec143c6970ef20a1a1b2c4db06c90a76267829c8bc3064406781ac8ad70c5439b87390dd5154e39785518ef61de22a5c0ef03290a76182829c8a5f120427645118c7e1de43bd86e306290d9626081eb05461db4227876f0e6213b2184c76f0ed90ba626e8301031a068a173c363059f1c6c166c76f0ded0b263b2871c8547136c31281eb0c7e1db43b7877c853f1c6c3b78686853b136c31281eb0eda1dbc34c877d050f068c22f863e84c710f4127c71d0eca1a3c0cb424d95fa1db2125c15502fd08de3028634844f1ce434f42238ede1a32110c315042b1a5c109c77b0dc507ee0aa861f05b507ae312863483bf065c0eec69701431dec345403189be2c52012c03103b9003626a832f0885002e2a9855108e9002630f864a800307ac0ef8a6f059229cc59b8a65038e002453481fb1502081c29080250d461d9c35b86c90e7a0004151800d001618045358261150a15042898573046a2a0a000c1df14de2cdc53281fb1502081c01286a70ec61d3435187670d921adc0048a6903d60b2453981c70a22088c5358261150a172c5948a5b001229a400080ed03d6077c5378b3714ca071c1118a6b04be29640788a57007202840608237071e2a0c293858a83f7000407681eb03be29bc1258a79166e29940fd8a7504060c4c01286a30d4a1d9c3b486df0daa0c24173819f02c206fc52f41fb859229cc15d8a870bfa2cdc532852b001229a40f582150a960b245398b3714ca071c4a5894d059a0b3c14f822f0d9e29f43a98031044100060008a690013077c5378b3714ca07f41648a7303d6071c01286a30ece1abc36481e900120a72000c1eb0002077c537824b14f20c4c53a81fb044e2a0454482c914e62cdc53281c70572084c0128a5b0ec61a8c09086bb0d8e1d9c14286c90b960a8c542851104c2088c5354227859229cc59b8a65042a089a0fdc24b14f2077c537831314ea07ac1648a73166e29940fd82071502089e15c8a5b005e04841134249967a1a8a113c54b059229cc59b8a65038e252c4a682cd059e0a7411786cf14fa1d4c29682218d520782000c1eb03be29bc1648a73166e29940e3822714b20004534826b04be2a14535857b04461ae43b486c505020a1c0fd82070b8a0882000c1fd05021b1c3b182630001089e0ef8a6f166e29940e3822714d207f40238281165e07a2113ca89044e1d8c109422783d6077c5378b3714ca1aec3638b4705020a1c53581fb040e1714130822195022b8c2a5852e842707ac0ef8a6f059229cc59b8a65038e1a9c3668025040e2a042a58213004a07ec1648a73166e299429885690bca2a0c29385ec84272a1c29585fd03c2001415141f18a6215a20f5c24b14f20b2453982f514d607ac130825f03be07c45378b3714ca295c52c80f104422a0c2938ae30056071c109828716921b1a109cb3714ca092c0f58a79059229cc17a8a6b04be077c0f8811914de295c52c80f1042607ec1018a75040e2a04110826106020c0c541854b14ae252c4a682cd059e08bc53e83ab073a1ff41138814845f14cc1b2856a844f194425b81b4844329e41648a7305ea08d45354213804a077c537824b14f20b2453982f514d607ac12f8a5903e2295c07882610d4a1da43628285046a2b8a0f8c24b14f20b2453982f5046629aa0f5c24b14f20b2453982f514d6077c5378b3714ca071c53481fd03e229641328a850a8a0ba40f541f183be29bc59b8a6514d207f40e3804705d207a20efc24b14f20b245398b3714ca071c1098a870a5617f411082f514d60934124824f14b229a454280470a8a07c435786b10ece)) (q (ReplayFast.packedGroup 6 0x17de20285b70bed300e25084fc980316d4327406580ca03fa5ffc32707512ff625e84ea97f716cc1e14bf9831a0c1c31585e4843307cc10c45638ac60cc41ba4bf784d60b7a5e2c0cb178a0eea5ddc0cb03412b2e0c68bba8b7b081456545b98b7a16e428e4bf58a6e0d0a5f5c6490c96167417f8beb07792fce0c481a297e30d6423a4bef81962e725f6c6290dc12fae38b86a103492fa6345856f02de2f1e5e381a081cf0d5c073836e97cf1af42764be582aa060a5f1c35107852f8624b83a297bf1dd435e84ee97bb0df43704bdb80760d025ecc65f0e912f5e239817e97ab032c0d24bd386962c425e8c0d900452f3e0da80e181c2039401143fb87f60e1458347458a261d125e6c5750dc12f2e336800e868f14ec1a34bc982a2060a5e3c45d07712f1624c81a0978715440b786250b4a18f422d83bc9783088c0ca42e7865213141738b5a977f032c39e4bbd8b3a18f25ddc30716e52ee60a480cb02d21c4e3448712976705745d94bb78696032c5db8712853f0a7c21e4bb78df20d825dac6f906bd2ece18581ae9763057430f830f05b52ebe1938127088505b622e816c975b187c187865097570e8c5d4c7090d212e9e38a869c974b030c07d4ba385da2c5a5d0c03700660eaa5ccc3a700760d125c4c499074110ce30d82a708651d9e24b863c8b5b12143b3438b8a3a0e2c2d683c28edf1dbc5cc475382b22e22389c69b0e261d4a5cfc45d06bd1d963028764973b0d2c1dc4b9b806e0d025ccc77b01111d760af875c972f037c1e34b95829206240d04b078b6e0f1a21ccb0708711c7e26184ed03121cbc2b781a0873f0ca45ad839f0e121c7a5c9c73109d50b3e2628329059e2d6a166c35d059a0e7a5c8c15700452e3e312863e971b12d41e54b8b8ee218d25c4c2a502492e1e29c834297070e141e1472782ae04922e3c6690e4d092612482a0876f171c1db4b29899e180214fc29f02d109de0f98276962f07cc16f4b1186fa0eda581c4c317092bbe1cf84970c6d29660f982d68ffb16941db433f8a660cfa3bdc035006e110a3b7c15f009a11d23b4c127088d1d9e26884fc8ec7160c31b475d82b2008a3aac3d30b0e0e7c1db870782de1c1a3a9c4d917050a1e26782868e97135c3fe46b589ba1ad2131c4c904c51a5e26b86968e8f13945884743884e2c0a39ec30715dd1c76200871c8e73135c52c40258a5a0092396c1cd165107a60e38b16834b13740d241c9839207a2278c4d709e10a860e682a0844b072c112432b863a0caa196c31d0659076e0e381da83c3071c0f043b989b20ee221ec427087910e6213843889df135c277463f89b618fa0d0c4dd0341069e26e81a68c83136c320463d89b618f2322c4db0c890efe26c83be877b13641de43b789b20eda1ddc4d9077507660e381d88e471ce439146938e721a4a37dc7390df519963b186648d071d8c34146718ec619c2331c7690cc51a963b486a48e171da43a547098eba1c2a33fc75d0cfd1c063b787008e0b1dbc38446e18ef61c1236cc77b0db119b6370866c8e571b843aa47298dc21d1a381c72d0e0519e639686788ce71cb433946d78ea61b5a289c7670a251bf63b386fc8cbf1d9c32f45138e7a144a393c7430a251276395849c8e4b1c9c24e47238e521272382c72309391c06392849c87071c041c146fd8dfa0e0a381c70307051bfe37f83828cdb1c141c1400f8cda003a332c665001d2cbe315818d165d07be0e481ee89d3135c27441a389ba068a5c2c48109d7135c2754441890e13542204b6b82a206ba321c4db0c85205626f881496af123c5b54af588022bd2301c1cb16ad0cfe190833e868b0c841a244338862180a092c4330249140e26f85028a03137c28044ff89be13fa27ec4df09f911262168448888710b42214447885a111a1a0c32106810d0e1908342878b13841e2450589be14121acc32306b10f1e27083c6878713841e143c989c20f221e5c4e10795194627186508c93138c324464d89c619320d9c4e5036506b627281ac835f13940d741b189ca06c2325c4e30c95193e271864e96f7122c5bd4af189162bc2574c4e515d106d627281b486a70d4c23a4b83834212641dc4b81870a0eb25bfc35108e92df636d86988bc313942f04b7b89be134c20584fe96f3133c35c4b778eea1c3639c870c94d3137c53442cd859a1c225bac189032d14be31284cf0c690b3e167835c81ab135c29740cf819e035401144ed89ae13b23b6c76f0eda18d2584c2ef027e2c225b9c4dd0292068a5b8c4c9025e1ae25b7c68902d91d9609386ce8df31d9437c443b884e04bc35c8b0108752db622785108ddf1cec35c86958dde1a525b5c151036e020c0be4af58b6e2bd25b4c0db02391de63bd84db0ef218fa333c4e30ccd1b363b186cc96cf130c3158b6583160c1c2f2c5e508a2113c5764b6382a2139425280db035929ae26f81bb14d52d660a881b709ca0c3c5ac4b5f89ca2d7a5b0c32906c50026272830f00112d7e18881ae95eb139457a4b5d8176008a57ac0e915e92d6e213843a96b3036c0d94b55883a06fa5a9c2230dc92d462648b36969f0d2c1b0467b82de19ea334c00f0e5a19a24a5c4c3031213744a5468d8e621dbc3468198969b055423a471d86a21c72387c2230cf91a06377868082df1dec387416782de11440b34b498936124c0cb4b458d12) (q (ReplayFast.packedGroup 6 0x26c112404184f211a4235846d08c20722013c10508d211ac2368461004e07643518b23008201b44b2822d12c605940e4c96b189e180c12b895682cb01b40208965047a25ec1168963020a009c0ec86a31646015426f846d09ca11841d2896705620aa40c081c112b901b60208105004e07643518b23166a08ec1228233141e27ac51f8a030aee149c01381d90d5a19bc35586730d462c8c27084df044a001c0e4858b071e0e944fe82b10552267c4ff816500da01a41ad80ed11fe108450541c989c6137c2e2865914290106082802703b21a9436286a3166a138c26f853f0a8e09140e4858100820a142e28c47013f196452a89fb14a209b413485770ce22652020c4e109be139407680f30386260c04f826d04ce03ac4db89ab00821b1a2c0c4df09ca0a0414280ed038626c2140c4e309be171432c8a388393009c0ec86a50d8a1a8c5918b3509c6137c0e48281050a0c4c2e2865913f6294451783a50552287a0e4c4e109be139407680f30386260c04f80eb0082013c0e489aa8a8f151c14284e309be171432c89808a8f137c27285468a7f137c2728233046a14fc4be8c47050a151e07681c312b914fe0f7828501e614fa081c4e109ca027c081453f84ca255a0f7c5c509c2138c2c082610b86099429f85471322173c4c981ef13c926464f181ef132114b6293852c92e3138426f842112e2107a4bbc57b044925c62e280ed050923fe27084df07d60f541f388fe8207040c402452d939a292a21fc1d903b614ac4bf852112ee14b44b88027005e24dc21f8958947f28fc508826904da27640f68988947f15ec30182251312001c13386c38d8e2762342c685039215140238a1104ca262211fc1c7004a07640ed8027005e148429585270d86273411f8971126e256421f897e939b253c4d38a4f147e10fe21f83708f4b19644fd41ef808e07ba361ca4b047e25da338c09b03da08944f286bb0a4e2c640ed41058f4a257c6258671020a27445fe825989c6137c4e6410584b2041411d89c0820b167427084e504f209d4138809f009e04140754259937e09644e086c304ce261404d84df09ca311c589850c8d8726fc12c89c109be13944de8545188e1a1459a86c3050a2c4e0768b2c84b3094412c85451379273632c89d492eb0bbc0c146c78a8a07ba338c6710f4a137c2728b128ce31e9426f84e5165a1e944af8c4b02c227344df828b1382314c07685770b9e0a1436386c30ce22c8c1128003000e026c0348975130916462c8851c98a71e944af8245139d314626f84e5165b070c4d44b13838226a210cc2ed04310966128825904ae26f44e8898516262cb43014c4b8f4a08cc4af4bfd8bbe27524bac103127d041608289a88f4b08c45fe82411896078c0f381e5039e12ac25384df08da139424f846104860abc16082bf0382070c4bd81250d9e020c038810702260d140528975075a25c401183970f492ff662584df08da139423082b7057e06040e0480788f22ff2402c04901d5200e27084df100e20141e88802989f11a4235846d08c225944be825912d53136526826913c9312e120895c810f15ec62384e109be11b4272846115c2025c07680f101ee08940e18983127a1aec0248b1901d6004c62489a9056e0afc0f1817f010d312601581d8988f138c26f85c50b9219645288245046a090c4c089fb13aa00ac2bd809703b231163308224944f137c27280ed038626da506ca0d144e27fc10389c48a0312342804a0d988a283410589c0988b080c10789cc96372c6c2c54b2b8a821572570c0970a191576290855d00562b82286c57b050a2cac11245078a0e14342c54c43812e0892620c48d037a20523e3c34b07ae0ee23e2c7c70f8a008a481c47f120515fe2bf859a86e30dc429980370689048e23f83d709d5028e09180a300452df623f8b7c987f11fc278456b898615ac2764c3d806e14cc1b883429877043408983a8982711e46094c39815a040261bc3f909f92e4e1118b92833b134424285008327064c24a819c986b0eec24884ea812311940484bc1897e13aa53cc7310e0a088c2618a7896fb13042754b0f8d3202b42668bc088471adc5bc40fb815a0f9c07d43c9884a003421141b187920f1c23884b503690036243800c807300e401d8442819f055c067815b82ae06cc0d8815b161d186630c864e8c9b034406b802280e701ec03980228c3b192c30e864c8e531204276455d8aba1ca435640d986ae03641e2418f96fa0bda0abc18f02ae06ba393c18f0e4d2e4639880d494eb29d41d147fd82b62e421dbc3e506fa0d2c3fe439f87ca0df41db839e985f134c6174c1d89a63072619c48b08321412618c18916e530be20985029857161c6154c2d815a13340cc4c2b8c5218da614c48b082e141255bc329156d309e391877497730d2c5dc4c258c5e19425dcc06317710b9e1f282e6984720fc240891e98430ca45ad4c1f898e132c4844c1d8822140a595cb2b0d89306e0c584cf033130661fa84ee96eb130c5ba4c178316066260ac6930db9304e2f68bfc8e9704bc3a54c11882a0462607c3090d31152e0098088853f05240c4847d025e132414f843d0e321c842b786950a960682606c0f10bad302e370868a8edb11ec1cf46ff8c5218143b643c18e7e1bfa02bc3c100ae003a604caff01a9301e09784c901aa1cc4602c22316e9) (ReplayFast.packedGroup 6 0x284c0fe89e6808b11ac23682dd056601a4509402d89c6137c32b8044804b12ac253846b08da127c23081cf03ca08c412182af056e0b0415f824105ba009409286cf04d207dc052802306420ebc0168a0f133e284c4b280ef140d00b624f84610d9e00b44bf89f9149e294c52185c90a4a1d42016c49f094e0ebc25580a508da0494016899d13ea258c4f880ef886e0e743e2402d81ee00b44b3895912fa03bc4ab40f7943a29344d3899301df17f4090860316720a82016c0970aee089435d86bf0d9a19dc077802d073a07b2077ca1b134a17f409082a080df000c234846b08da127c230806f138e08e41188243056e0b0415f8241140627bc51a8a21146e1b3c4b5820f041a0a042918a3312921d441b88a3080df000c0378a2105720aa415d89a3143228dc017806d8bfa0484295806c81d72cf415040938aee0892037c2030412280c4a48111136101b612481e080d704d43a94069945a08044f3404593d228540fe89d48087044c4e5403388fe2382003c2290149000e235846d0006001c15782b705b60096235846d04ce0b72001c0070006029c25584a7039e07940f18231055e0adc15f80a5004a11b4255812509c6139402180331096215c42f885d031a0c0431584c10bc9010e23584df08da1e9c021403388da12ac092846b09ca00cc3cd8043804607dc16e403388da12ac092846b00660bfc16d40338312130c012894b0d2e0c5c0ec80330bca2d9c31288a68067138c2368461101620b43d58a830301009627184df09ca22bc43e88b11156228c42c8011899e18a45b24007800e138c26f865713a9001e00180a703ae00ac62486ab0ce6001c0498011004a091c2c1803300d22622012c0110126001c0018c490d5619cc33b802b09c2137c272823d004a025c14581c31306010c077806b015e0d6c1c784210512200c4d9402589c2137c4fa8987012a010c07780af00d60e3c1cd835b13e6108414c841e8023024c003800318921a8c5918b35002208f4129802513ae096c02289f6804b025c12d82250aee15ec52640118126001c0018c490d4a1b140eb80a7048e0044012806c8023015462486ab0ce619dc3518b3d16462cd401584e109be11b4272846113d600440818105012e03ac4d781c1038605840c082f3021601bc50583e3079e22d2049c0070006312435586730d462cd4015822d012603dc508804513b201a412f898880d3137c272804301de01a40b081c1135d011602286c681ef098434289d88127001c0018c49006603dc35286c50d462cd40f78284800f000c62486a50d8a1a8c59a81d7014e138427281090b0605940e38007048e08fc0e4809303de0a14076880503b107be2c184e309be171462381ef0cb2295211fc23f09be139407681c3127908fe35286c50d462cd41428c4703de25420e4c003014e075c084858302ca071c1238007045207220ecc4df09ca07620f6c4df09ca02bc0ecc0ed01e2070c4c141c998921aac33b802b09c2137c27281c9015e03b407881c3100a260a0e4c1d318921a94362849f08c20e3c1cd839d039228ec1908c3d006e29142e781d906b60d041a185390d9e2c84142804901e2263a0eccb2b0aba29242a1826113c107261ce838f12e20d6c1b9836d147a173c595855d1482150c13089de800f000c0158c490d5619dc0848165038e1a8c59a84e108d211ac26f846d08c2250c4f5800701d60e3c1cd839d141625b41b68421022626ba075c4df09ca03ac0574007800e02544c4826504be1b0c50841c7845a250408889ac82cb31243518b230aee310a084c0330212283c4a789b50223137c2728111038504260018033013e025c62486ab0cee00ac234846b09be11b42728461047a250c08180af071e26bc0e081c300f2020c0898a0b07322fd44b6410585860ac450989fd05ea2cfa081c4df09ca03ae07681c3135d027e04f8235047a27aa04fca0f045a27d2019c00318921a9436281d7014e137c2728279004a01b4123803301da021e0e189b480671a9436286a3166a00cc52681ef050901b611a81088067311c142402584f2000c62486a50d8a1aac33b86a3164600ac0eb80a709c6137c272821f012e091c04382250ae2009407680f9144e070c4d985dd004f19644dd402589c2138c26f8285015e17141c786590b3614542e18a548007041401380eb0476091411980250d462cd4591806d0022000c4a789f5146a040c4c981ed0c063132008c9eb147e280a001c245004a1a9436286ad0cde1a8c591823309c6137c0848577044a026c00185c5188e027c14040038126149c142858b01da0e3c06080110066000c49c410989be13940b2406d804a1a9436284df09ca0424036816582ca0a1407681c31359059627184df0b8a1e92036c0250d4a1b143518b2309c6137c0368103129e0e944a282a9128e0c4c14185c50cb22552036c06d09c6137c4c983a513160aa44c683130506171432c8994804b071c01281d903b600bc290852b0a5901b60f684e109c601b43018b470ae214242bb82f503b629344f28a1d0d4a153c15486c50b8628a42e28b308213250c50789eb0206149c2bb898903b6198403640eb926e042421f86a50d8a151c4b2400389c21394049800301d6076407686a50d8a0a12084c4e109ca08b411f823d12c61a8c4bd8b230aee01b44ab80490212089404980ea80db)))) (q (q (ReplayFast.packedGroup 6 0x2332290c5db04e5085e0f982168a2b192c2a986508a1f07cc147826e86f302141bc450b86fa05bc37084531621142628488c7060a2362284c301060e23da230c5b308c112ae1bf850c868f145c28c8566807f00fc1a344a786522ad217ec1cb039a0bf21a1c36d0ef60d0a24fc1f705c1124e31684b888db119423382da88d7187c327426d89ba09b2234c3d11781034e0698bd088c310241e3443f881216dc5cb41d989c20d440ec4439849a1802210c58f0a39107e2b283b583c608621d8c05517490a06200828080df0d4403743a586522b72025c04b01150e7e1f18329087213aa1cec57f184a166a1ccc77b02f90e5e0a48b2e871b132c615838396660c5a1bac27d04fe1fd21b9c37d019606845d383b885eb18dc2498be0808b161c02242e7831a0b4618081ec859f0a240f9875d045209ba10bc2ed03c6085a165c323085e11d2059c0b30172008a160c5eb0bd22b4a128c25504a21942151c46517ad014e0a98052853b07540e882dc850b109c2628700850705544ba42818b6e2f8a136c18d17d909a60aa808105e2060a133c30d0c3e05541788b1684c7057418581b284bb101c27f846308ce0f1425a81ac84b313146104257899630aa124c47b05cd090e18f870284830c7c37e423f863e19b211cc31f070508ce0c4829c8463134c61b420182ba2d7a0ffc4e30e3901a6242806883fb0a6c17d821f055e091a0f7c625060a1792085c2f70dba1b6c113877d021507b635781a483b310b45a541d78ade137431482e9031a115c37041c986fa132c3aa41c786fa1f1a0b2c48509a21b22092c3210646146428b848b08320dd41bb80850ad104461908489027e110a086c47b0fa903ae20d80ea82170634084c3070c7e041622f81a28207138c217832301ef187c5a640ef860e2f52075c3210646020c2478376819b1024192832317f5027e25e868d100d026e60981a2810f057416f406f81a60e341e2406d869613342418329025e2d6c167871902de0e7a034c4d10885011e23e8262808b18cc2498638808713bc2f681a4808316c42d7851c805b07cc16e402b8d061aea013c18d16e5009615882da800b02dc0114003800611ac271846d093e118400282ff004a009c015804105b60acc15886cf02fe00b2020c4e3093e118415c82bb05de1b3c016c02d008223f2016c4e5109e223c016882680830c1c43088c5105e00b6097899680570bfc253846b09c6137c23684e5093e11840e081c305de0b6c15782b305622834367818106e2044c0868c3b005600b4461888d060e23a2016c02d0082080c505839912c901064b48399144900b64af8399139500ae234846b08da11844e4896d0406288a013c2ff09c2129c23584df08da139424f84610056070417782db055e0acc1588a0d0d9e06041b880270386044c0418c3b060a0c0c4448885110e220444183d7065228ea013c46108da137c27281c10302127c36784a709c6009c089810d187601041898969145a2684511802d1449010624f84610d9e138c509899f140e282c4b2802d886e0e64485402b89c6137c32b89ba804f138c26f84e5038626bc13d88010602203a012c4e309be1394145828d0386009a002c00300de00141168239047608f4145825704a200b40158c510a4e00944eb89f903fe0aec4f6402b89be13940e1802b135100b626f84e5010d00ae29584df09ca070c4d680258aee00940158097188a0782012c2790082313c4b089570d761514023854d163900160378003004a010c03489c112ca09141198a0f13d6149c022802d04ce09a41688989142200144fe40458086259411989eb048a283c01289c100060114509826704d20b0c4c48a11133e026c301406980de010c012800300d2080c036804504ce097413482cb13da28b44b4898d14560b0c1228603134228a404dc6bb163207a2036c00304060094016852b04ce097413482d1059627b450b898d145600162fe86030d762c6436681e1000a0a82034c06f00860094001895f048a08cc4e789bf04b215dc2e280690a4600b41338269059626144e88a0d138a180c10686c1127e19bc2c5838f13aa30f42f589c9072e272a034c06f004a010c4af8245139e09642e28233137e15dc001804513a6099c13482d1058626144e889c31332180c09086bb0d821b34337872b0542142c28785ff0b12162c2d584cb0545010e01284e50006137c034806d008a099c12e826905a20b2c506809f019a27144e98985137e274410682c30136180c49f89990d7e00a433b81ed071e30f44d489c903860e6402140cd800600ac1018a17145a263451589ed0586180c06689a0813f27044fe8a13013e2624508802b0586180c4cf80cd8d76048458c86cd03c2142c150406d804a139400184df019a0ae415482cb05de070407589c1133e27f4015806c81d7000c4d4802b0a5607f40f089db13361a8c2fe812101d5033605384e109be2834077826704ba09a4168824701ee0764081898513a2270c4e289bf013617f41068603127e1aec35f86cd0cee19e41d882a1019a00141da81ed13960e3c2f38373083d040e015852b040607844f6898d14561a8c591860281ef27044f58989142200ac29586030cc20782077c0ef13fe27040ff89d881df03bc4de820313b903be10081fd138901a605380250006160c123825d0059011602282bb13a6) (ReplayFast.packedGroup 6 0xcbc1d34997862203a432884b3096e0f2c23881b4932b049c2b4438386020e0a07bc4e301ed0da61b4804d06b1264e18281890c4a144422f822084d312340de8268932305540c082df00e2020c3b3498f87c21c5a4c6c1b912e11b4e17586d312d1262e26780ad11b21dd4349870d14e920b60b785511622116c31e467389a619ca126c24d1781042e315818d060e042a0c2c62903091d7e41683168c1b113c5f345bf8ebe18322ddc6050a5d039607282db05be16ec2df82a7054a07dc130825512fe14724c4c72f0ade063418082e9028a2532072c30d0c3e19440ae896505b60b7c07282a503f2097c129897f0e35261e594812705361814163498585ca08524c1c0e911130fe444442bf857e091a0d7c1b9091a24fc02481ae9303087c1234643860a190c35445938b261472091c47f0696048a417c77b105d25fe0f38599048e02dc05f802292fb05744ba497b87a22f0424a872e92eb06bc52b81b4868b14cc1a24971891a14124b6c597075525ae23f88e28267048409949698bfa0a824b3cad9155e13ec56d496582ba0eec4b1c4b7036925860dd8c3292bf106424584fc92bb06f42804959890629ca230c0c308c1255e07481c504c525262c384cf0c4a0edc3a68710874313342b48165024e0c9c1d0819281bb101c06e434382f60d0c01842378b4a2522021c1890085082e11b8568840f081c10540a395fe2de2024c18302fe012401a80a28733122409e839892ab132c0568b93183525461ef85ee929f2c842b4445d88a211741b04163890611740b18360888b1224222494d8e5e1cec36c86ed05ee0c5414d88b08ef3189418281890d5a0c5c22f8778929305bc2a8825c928f0c14312864115d62dca4a2c4c71101250e267822306122de429a860092831a2c3b58b79165214d6093853490fb2b4456b8203158d082e54b8a99041e2a72103c20b040e080c555420b954a082c550476780162fc233dc16f0ade21f2322c4bf07d613ba24ac4d9097e2f72248c67b16850eee30f865084bb0ef41dd845b0ecd037606e825d0376128425283c508e206b206fc5b701bd0efe1ef87170e5e125424841a7834e069422e845f0932126c1df8a7d0c8924fe0a881b9036524f60c486ac8e6f09fc39b8c18910304bc35a4861831a0c040d2471782de15bc440406584f60192226c69d10c21c5422683bc892313bc27884910e2d17be26084ee858317bc160425d8376097212cc47b04b107be26081ee80db0f4c036493988b6191249bc4c1087219b2485c34908b62ef41e54109831a15442b7862b02111c5e2288716892b1254277471781961c5c1dd46c58d8a1cea47fc3f1187d23de00689048ef31de437146438ade1544320864309360412474c32506420eba46cc6250c6d23362e080de918f1d7c30548c38526230a462c4c1097a248a461c64d0231171e30386090b8d100e30f830d10161532037c40300dd22d6176821c91630b8c16d48af8b2e0eb2455c3af07560e1421248a782aa0bc4016459b80ea166a451c4c103d5223603f8b0a87fb01dc58540df81be0ff4444c385078d221e02a8180910b05bc2b7849b092e2f1a441c339088522060658bc508ba0ef21fbc38507ee2f8a43ec0cb178d218634e856f0e2a1cbc61a467186620e9a0ffc38503fd048e1eb86710245014e0fb805286ab0d5423a443d825e10f2403c0a7100d217e3678449090e2c9a42ec29b05b9216634b8316909709942f9482f88862e1c367482d97ce1baa2f6c3010bda009a407cae30d9d202e0ea81d105c1201e08b811f01860f341dc45378d2e0c5229ac6050ad1127e0af849e842f14dc29a86c8810b0a5404282168e2f1c5c35081a0900b0a2c08b46678bba140c23284a30ccd200e586863680f70a2c346821700f60b3a400c4a30a291fd66048c1a881f103c19783a88f8b0bb434647ab85620b5a3d3c31716a606623d2c0ad06521d0a3afc5130ebd1e6e2508af28ad70c042b54755896e14523a8c0710166046a38ec18d02151c0e20a83aa8cd7048433546fd8aea162a28ac61f061a1452363c38507fa0eb2362c6ed062d1b0e13f83168d5f134c20884fe84970bbc125466b8cd61b42077c18d01dd0b9e065827f05cd0b4613f80cb05a100e601c80c08d5b1abc0d146ab8b0e133c05683ed03320bd634886950e121ddc17a46a5879e2f4a2a6c69f0a991a360f9861f061a0b7a1d0c37d17520e82342c65d061a2ac2341c629070618d233cc27f019607b2339c3f909fd0cde19b81648ce32ed4399466d898213b2330c5b50a9919663298c1c893f187c24f46398e5e1cc411183090332132c3708633872a18da301c4cb15dd17fe58681988bd3032c1be8be90331179e5a983188bcb09f418c45dd883a194c28245b3815a2eac61645b184be091a2d7c5830be90d4e31083528aef032c1be85768b37055417881808b1f132c300458989160ffc27e4577834e2e9c2bb45818c3e0c342a3457f87aa2bea1b9c0cb06fa132c26e818d060218a40d283730d32115c380438d86020e322bbc3d5077115c61f3837d17dd15a6242894c8abb122c1a883ff06ed154e1768a588a9b187c18686508a8f194c60043b585120ed22a2c289042d150e144855507690dce26e837d01960f541b981a108a61c0434c441f852e107a29fc3270c0a059229cc61f061a193a296c6250c52)) (q (ReplayFast.packedGroup 6 0x62c00a801f01d60e043c687e90f92030431481b912b504463cc818b0b8a04943c6811103720b443d141118f32062c5bd87c9021a1fa2062c01d0f9a00843ea87e90f32131c314842709b20c84192818b16e21a2c34a86e10eee0df43e484d308161d8c1d34021864200843ee806902ca049c30287e90f32015e2678b790d2a1ddc300402180421e640c587e9022218a43e4849507a2112c2f789550e621e3418480eb04ae1f82010c7950042049c24087e9098219b437787988043121c1908443088e1e6425d860501aa10e43f4401d803a015c1a387cd0636197401087e10fba1e143e188c50fd21f541ee8b7d0c521cc411183090c0218dc30486070b0a03142ad85570b9e1ea428981e30d46076c1448ac0818b0c8456f843716f21e62010c7e10f9a0c8419287dd0f861fa41ee8b7d0c521304398830904ae18dc3e4858309aa23a41d380bd0849007602b87bf0f9a03143f08a1b0f860f643cc87950f860054010801d0fd2187c0e381430faa273409787a30596273c3c6808900c6296c27a84f714c1071e242894305961a6435987a2821b18a426c837d13ed031602b87e10a36015c28c85c30f7e1f343e187990fe20f640c58303143e16943bf8715076e1f2406287a30616259a062ca1f0f02089c1818acb0cf21e54620878c80af1efc3e681c70f86015c3cc40c18f921e343f483730f45015e02b8a2d00ae03140b08321018201a41618164818b13341e7837d018a1fcc0c5834b09b21e540de8a19021a1f542138329050a1c9437b87110e120a64403835e818b194c20e85ad12e203143ca87d5139a1f243d181bb185d03162d689710183133408687950faa0ca421d40578b020e042348015003e03040c5834b09b20c8418d801d0f0a1f243c687f106fa0f3c26680ad185a17a4315868b0f46256c0b786e10a1606e41dc8429085625e44b785a90b4e02243ca80c50a4a015c49a44698702062c2c18469079a1f243c6837d099a16ca234c38103161fcc00a801f01821f243c684cd06fa13641ed8c2d015a1a2c4b986e087030c841928a22838f1f0c3df87cd0fba11fc1c0837d097e11a4397816f038e1a94061859d0f32062c51787f109e225943d14a2f88d21cbc2a8862b060618fc22a897a89e3075c3f443818f921f343ee8a2d07ae11fc2e284d906361e640c584c309e21cc411183090d72066401480a70f1a02a43c287e90c5218d431b85970a4623a426a87d5084e10dc095870102460e0402d8bd90b1528b619087c91457105405e896c822313540884a25877216745124a29881a165c4cc442f885e0c8c24780f6944f10740dd8030944b030c4b2c30f12c9288e26984110b2e0e9a4b1c30f001205744b14a2184d606d21cfc479073d1a76065862b07c21a7249cc6050c011a7635087830d3a1c542d2830712720ef233ac69904461b6c18482f9012718a42678c1b16f218dc0148097015e19d4049495b81da13641c7837d099a30b405680c10d16256c37047f38c5618a43f94a1f8606287a24ac3d1092a1cbc2f74a1f8c56169432045e585ca179250ec5c911b1286e24681029433134408849fb891227ea165c4e502ba0b2a50bc189161e2fca254c4af095211d250ac8a11226278c48e49e989a613f22cac14913d110862ca842083930d2c19481c8869b0d2c1a683c094270df4370868b18591d0e0c58483065202b40978742942304fc57e4a0f8db20612506c66d089e2e3a505c613171d281e07483fa940718ac38e48c7887a271429488c693ff18ac1094755861e05743aa897493cf279c32249fd815a191457f819293f704fc22349f989da114417441a787c20c140d3482d87a6161c31288d90b4a20b43b549f7984e095a4fac15113e7036c0d6425d84fe29bc18b82e305fe06ba0d3c5a504ba032c0d3498b8b0e0fb44c549f18b822742109c2130c81201e02a880693df120c532499b8696266a4f6c30f08d51c4e06583db06960524389895893d7101c4b849e98906018c5db41dd83122dd40ee81a293cf2bfc61649e58d6e05a2275cb710d6e05aa230c37b08c106860d0872f08a213aa1a0c051036900f601e834092e306f44b84881899222024f1c4cd0bd127860ce8b550b591d9e0fb8766939f06ec4e749df8dce1be4344845d12b12776070874693b719dc05749d9836e273a12ec6a10f061a7438a80cb0b4a09724ebc48b07fe300c5f149d58efa1a643158af905d125360c5894c80bb0c0c1858ab080af017402b49d38b0626024e8c201096e2eb24e7c0db04c52736264812f06021ad24e5c7fd08e91aa618281090d5127260c686ac900f0d2c1be880715f5271e1a583db077927160978b5a93870c144a549c1829206241828aec937f2ddc31b443d899210f24dec2c909362e2a4ddc3190de32d140b3432d8152197c378832c936f049c0c949b5899a02b42bf49b389b61324213818b16e218ac60541ef831207ba4d8c68b04461544398863f089e13b24d7c14d0da526b60c4830503321a2c2b7855117e6117c5c7435b86b60ca41f38a8b17b62aca4d5c5ff03d526a603e8180910f0c6407f82e3110d1ac606180f10d6206d24d3c0c3134b170444445e9831202b41ea85e8934710dc31a49a1810206024cfc0c304e50dde2378376835f05440d7499d83aa074416b499b860a05242bb449186fa12441dc499989aa) (q (ReplayFast.packedGroup 6 0x64c387810085b3169421742bd81f221ca0eec5830be505de18182d881f323542c680f902ee139c0ee861f061e054432e89ed001212dc0da82ef17ed07962a482f683bb23bc26189d91032249418180cf124102ee06680ba82ef163407c81511212165c0bb830f0c3e202c3308a07051a16d425b801512ca01ac177871705be02fc0f285b082ef235447789090b1a03e40bb881902a2281c18584c3124a24542c983df09dd05de20a8299017a06dc0ee811f02ee0af234bc15701c206ca274c4c318310af62cb8415053228ac0db8b570da107762cb8151082a28ac05e81b70dd103e644c890911aa16340ee80f90a56062c26183010d2e0c5c490827d0579077607c852b0c3e055427387b50f6e223c47888ed0cba0bbc0ee82ff03f60b7c325864f054a07dc0fc871b08a30984201c25512fd09460fb861f07760944201826112fd07760b084c3065a13b427784e908a20fd447081dd1032049c07542bd84ce22e207cc52b057a206447788990087062c26183010d2e0c5c199819901f203c402143338d16088c2b7873113f10af651580bd019a105430f815505de0a7415e808301d60ccc09a88c2857b28ac05e829905de165c30f8155164a091c2da830d16820af2374c299150a1b46368811f02360dc442546d1964a091a2dfc4150b2e28ac1b885f88b1b139c2c6875511aa20fc06a872f0ade16fa362c7c50a8a01ec351c15901a201ca2f1c1fd058d16fe47786b31131163646a883f01aa163444c830b02ba23bc49285938e5e154431583030c7e184c4a6458d81aa1cbc2b78b670d6623ca2acc9db0da114ae4928b6711310cb639787310db2088c132c30902410786090884082db0994123407d94b21514152807d00ea2772067c27f0d8a306205dc1b7082a033c5b58079017612dc2f1811e829716342c9402f86262ab415b82b905762a7c5478abd0a5600bc3968b3d0d46078205ac0b516b9051e25b8a20825b29bc374867f0dce1a2413f80630e8a25640b3810102da15640a3814b025a0cb2282c1bb14d61074252850508ce27ca2b9cc3106cb2bac0824121830a2ca45bc812118350b6631284c109020d9433682d90e5e1cc430a86170aa20c2432088d90a4615cc2df474580c6277c18c42d585a60b543b345bd8906019c062417d891a06e40a8817c84e312240bb882e814b128425280a480830104138420984122b14560820d14cd08261048a77040629c2104c2090b7917d6191832507860052020c5b7002a0102132c11904ca17d21fec0e102b50d160748014831f18ac0c68307031e2b2a01dc03b0689007e30f815d003e0b7a0a9c15307f908161028209041a2afa102cac9040a2b0a2bac5230e8904161828b8f0c2a185c22a862509b6133c0c48233020a26b434c83090e0212542ba8523072a1d12082c18902091f0e260825707d22f7a1d1c3ed0b0e0e8a313c627179a18da3d4c0ff062e030c17f87468f0b268c572470d815a1a4c3868b8918591db618b86e30dd6154435e8a0c8ecb133c1f680ad0b0e0e8c616474d91ae2b9c46a473f84fa09ec40e472585e626a229bc18d060214da38bc15d06162f3a328cb0104b105b624186f90d1205b41af45e38ca2178c32546ef89aa2e02364c3f515710e8e24c849b137e0e8a353c18b0d5519ae30886ce8cd3101c5cb4619984611e423e88428c1b18b4317869f0c3117fe0c584cf0bfe2ca22f9c0a7130109361f4824d04ad17a62e4874c8a7716cc5c84533839e14ec59283530a390bd62678c2d0b0e02b417a45318a6614c43644579839a062c26084d704461b6c1848701185a0be431a8637063e15e404e82250bfa148c35d86bf0d821cfc121866f0b46162a280c1b90a01048609080290cd625a22eec91f037222622e7cb79182a06122e1ca8302f916ce26786230946088c18481970eca18d22d3c6e5062d152636c86e28a4f057406d81b48a4b0fe41c28b991701146e18581ae820b0c140828b8e8a33172424a45138c560c0c18a85110c1a1baa058c0950cee02bc05880c9025619a20f4c527163607a2285c2ef030113c62e28654835706ac08381be898f11ec54044c5831207b21d2c3e7074912fe30d8548897b2a6c54b83131531127e1f58954892b133c46c41c78906071a234c47d13890e7e25f839e887b11f421e444d861a127a066c0cd002901ee176807a889713642854439898a1db2207c4d5081d10be31e8a7d138d10ae266842b0932125c4018c2c8857133405683a30b661c2424d87730c6d10a618089c8884b06342608858881b087c35343b789aa220a021c4c300850db62e08996868f095c049431b875e0eb4212836d16150b162e08151062203a44cb81b508de2e3215ec0bd0b2e105451585f306e204620cac1bd091a1772055c4c9015604c40ca41db85e626820e3c3db1771068603482bd02c9050e36482c5088504960c481a48223132c41640eb81062c2a062c55b169d005600a87b28183130c0c483df0196113438b81a08043130c59b401f93a209ac0d9401d824e181402b4015803a1efc3e680210faa00543ee84bd0f32007c3f083dd09de1cbc39885510446287c5b887f1085e1e5200fc18b00421f54190801f0f1a0f7c04f80a7015a1f24206896c803f03ac3ca8c0916e100563e687bf003a00843ea80c50f2a109c3cc84c9002a04443f040158f32) (ReplayFast.packedGroup 6 0x1b64111830901260bea1bac18b0c52136450941b384461b6c25840e58b32164204fc46508e6076a04dc3eb015a027a017c13b0e4900260048831005e062c30f830d0a8e211c422809b10520c0407287f704fe19e435384c5107a269c41d40e5861a1e443ca80ed0b9209f4362882a8137211c314830d0c3e151c422818b0f221e540ae89cf06da1f143fb8375107a1a9c1f084d91076014426981b314de0b8c0724009805e160400481670d1e1a24097847d01360b9420488a5139a21fa204c7c5028a05a4107c0550a89059e09784c916e2065c0c4888a8137026c0a281490f8a2274445887f16e209f42f3409b825e13240b584eb0d0e30144454009805e0574004892d11ba2dc411186e5139e207c13f831905c60b9434688be80130574187809b041e00244f684b7036a05743e2826b010e0b8c0b3420f841e026c017815d061e04bc23e861f0992109c1b687c502ce0b8c172801f114a22f445b880909e613ec0c58b71087618a413f86a709b20f843458327116610bc370823b06f60ea20a3c009028e27b2155c15d061e187c04382ab05c1083e0ae87c50c3e026c187816705c600920b3c12f041e0c4c18c86e50dce088c3448b7102ce0184452431384fe1cfc45e420f901a20245b8873f0bcd026e4e7802e812b0fe45c0402f886a1864264802f04f21d5404d8843105220c4180875e805f1d5404d878f0f2620a442181c1005e10d430c84c909da1cbc39887330e7615bc11186f90dda20c418080430ad60ba443086b9182e0c5c3fb814d029e030c04a8131014e198c08b811b0daa01541e6840908360bac41e8839041e2d3a04dc7550135087646b89cd1135026e21a86190ce2132444d888b09ce13b2017c61f0eaa0c3432785c1005e095410e82e305be05141898843108a20a441e883103120f74180809a86270b9414483128ce3273460388d6843b10d430c86710da208740a2869c8ce310d430c82df028a1b4410ec74b0ce100be1868755038200bc32e821c8da3210c414856b10610c4e45d8c0710fd00be1868755038219745588aa7155a0ae41548a8f155204bc0178301105108765538313156101ce40582ed05b601cc10e46b18622187c0ae80870d3b0aa417040878c3e0c3c0434675862227c40ab801507f9193e32e864e8ce313ac46b46698992064c60b812f1061190e2e080150d3d17e62c185e289630c2425845f3894a1ac20d6c4a503590e3631386d9031213242138629071a09b417e831f17950d1e0c583470c520bea2eec3010b9318a40c583170dc61b9436c822306120d1c17c41df83be2eea0b1c9ef07e6058a2e3c5c70c6916f61ec85bc80af0c040c4819700ae173c34582230ade1b941748315062e053413e86d28b73104c4f4452b86f6170433444e795fe2dc2258c185130e2de215ec411115d08ae03183db01fd07860d381e10b0223bc0d385c5045620fc3e987cf113224940a4830517e61a843c18105124508ae49284db11de078446a83030c560c2c4e7881911de23540c587d50fa207840d38923099e0a3415e827b117201060f9828d05da0ed452c855f0ac20a9c28e822b00810af63d38317159e2a8c50080a7015a1b8c27984fb0dc224241bd88ae83c323bc30c891f098613b415e892503c205742f942bd8eaa0786477883f123e22644a5830111a9069e49081e1057a123427388ef034e22642ee88d5031614ac492862b0606276440c827f04260c5c2d286e5122a088c33984b08a57078415e81a71132235427385dd091a2d6440c89230d4e16c448441a791de14ac49283050b92206413f81a70b7224522e4c269117209f43bc89228a5723bc1338923117209f4295881911aa1a9c18089090312131433c80c3134a2452295c267117209f44918c4112120e3446a42bd83c2055448f84c311de0af41f484ef0e761bb439882230b92249429585f38616164c46a452b923e14ac46a45c984ce22e413e88d503160c5c61683011032276444c45b98312190c18b81ed0b3a1b940618223111212c22d8c4d300a213fa2c6c18906021e9a2b1c65d13d913d62058670896330b4484442f952613ec548436f8dce117c5b7435181d20dba1a0c2ed0a1d08061fb83510ac616e20f0c92303c20af449087c311a9078610088ef123e2354491862512420c0c0f08899139e20644c5827f1212084c2ce85a5130624520f0c4cf0ef2078408485c90ed62362132c6db04c904b61f9812c8403080446a425b89f60462100c20111de248c490883f123e095c3b586a70ade2064359842e84032354491818b121218a42c688ef124220fc48f89251132134c30f8051139e2064100827f02ba187c1b6891509b206cc53782e305ca1a3445c4201903224841f0836d122906ce187815d099e1b8c37282230612066431b80a70b060eb41bd84b3096a1b845d681b504b62822028c30f02ba187c271840b068208044e881b3096212dc028800909ea11d21a0c30f02ba187c20584fb09ee00244f684b7068212a22c6c58d11de248441f830104fe052449e458d8c52062c477883f060219d43594107861a1514083807a8857161c1f6842a8a1f143c52c8545045201ce152807287a30f4448a40ef8d3a03ba2a4c0cb06960f6c5f541e18c560c1c08486410d161dac3be87810db6089c56581e0807717e41d3803b075910be4e788988203))))) (q (q (q (ReplayFast.packedGroup 6 0x64a129c253136507960c5862b060607921dec5a513fd0ebe0a8839f86160b6c16f82a503ee27721c6c3170c820be413c840c84a7011c345868f0db2154416482f904a60bda121c62704850bf64c5827f0c4a136c264842703160c0c4ff86830f4e0c5c2cf85a10b4a181c30480a90dc61b6437082fd063e0f020b1c3030316189436d830905f2274c24a40bb8c4a1a2c34a80ba818f15540b14057831609fc264842709ba015c180858d026204ac18b84c50cf202a437186e5018e0c241c6439389a614921b4c79b0b110d8e1fc8b8286631324198434f85ca01843788a6e8663011c4de843c85f70b9403089ba85830c0c06742698dca1b0a12fc47915ce0934201873084a715f42fe847d099218fc127c617118d092637d83628487185c1c98574829b0c2c4be40bf8c4a2dc4181868b0d2a172405dc5510eee1464320409b849e096202fc8d313c62342004c00905de026c26480bb00be053407680bf0c3e0554133830d05b6151c14d8313032a0c042c68317015a1b8c5078910832b227c44a86a71139053602f80bb0012026c26480fd891a03340c580ed02060554177861f053a099c186831305b60b7c14d82a7054a03f418083170dc61b6417b862304a103f630f82ef02aa0c3416f81f703f20b6c15282a705361234269818b017e040c14e84e3113e18a40728251095e12cc254871b01fa1a2c36c82fb043e25fc12a8253111213d43b340fd89a6123435c8c17024e029c0ca818080bf02ec00482ef013602fc30f88dd11160624186854711b6017c35588d080bf002404d861f05de02fc445830d0a8e236c13388a504f606243d687b10992072c348867f00be234c1c283f90b820fdc1e388cf01860fcc032405f8d16137421386950eee189c348867f0ade032c4c78bbb07c219ec07f88850b46053c0a680fd0132017c2e341cb89a6187c1778155061a0b7c0fc82db054a0a9c05f888b03121234081829d0332065c053812701ca09440c084b3095206561d683f906d102fe246810302aa187c14e830f035d02ee00482ef013602ec24681550c3e0c3416d8195037a02fa0cac2b102fd02fe05f881e819b194c53440bf891a040c0aa861f053a099c186851b1012151c3ff873f0bba207205dc48d02aa20340ca8c4104d206f446d88d1114a05fc0c18a85024e0154467855b0491026e00480bf0176187c1778155099203240c580cd15ce026c021872f0e62244420486d904460c243148c1b010e0c3c31b80a705b6160c0fe8255051a193a066c009017602fc064818b0c3e13244868929185a02b43538691124e19fc13385b5117609ec2c6840906da259448b80c316850326264843511ae1d3446888dd01361cc44fe80ad0932126c38283090f0902fe00480bb0992109c05f818b019a11e4276872f0e62088c18486b9182e02ac09580a70152097c2e2816f0db2135c1c7815505de187c14e863b061a099c28a8c0103f60b7c2518623096618b414d81f90dc20bec18f81cb0afa089435d86bf0d821994121866f0e560d3c1d983df01920ef400a85ab0296141c2a083ad0c6e0b04136c27b117d097e0aa82ef0c3e0a74186851503f60b7c327862d054a07dc321825504c2145c4bf40cd831603344948629061a099c0fd88bb053609ec12f889b060207960f2831684bf14540aa82ef0c3e0a743ee830d05be07e438d81f703f60a942da896504a6097c4bf40cd8fba19740aa82ef0c3e0a7418685150c1a07ec16f864f054a07dc22840bf819a1714004843501761d34398830904461cbc46b84d711ba1ecc1c780ed02aa0bbc30f829d0992109c186851503f60b7c2518623096612dc31682a503f218dc38d814b017e070c445818916ea189c0f4828d03ce12f205fc7b30e2e02fc19d83ae819b002421a80bb0e9a1cd43ad8731061223743d987b10f5a235c0aa82ef0c3e0a740b084c90cba236c06783f50e6e09fc17f81fb05be11ac32582a70a9e1674311871b01ca175c2ea86350a3e079c2aa85850c0a181c29e8331119e156c2ab874105d502ee05d80cd07d609b400482ef02aa132420484dd03120e7c180815505de187c14e830d0a2a0f8c0fd82df08d618b454682a503ee190c28b80b284db03341368008880718a40c484dd0992109c36d83090e02061430080990ab225a2136c15505de187c14e830d0a2a23340fd82df08d618b400a82a503ee0984201869e819b02ec00482ef02aa1324213865d07d6033420484dd03120e7c217868b066624a4486841b04da0df448b442f8012055417784dd03120e7c26483e30331106e2b7826d08c221821f1c30109ba187c213830d0a2a07ec311829b13120bdc57386dd0db224a448687230ed618ca1cfc4c9086a109c46b874d11ba234439882230e0a0c240cc8197024e03ac467839f07c60ca430183950c621c02204c4c9084e226c44f888b112a135c23c84ed0c52062c31c43eb8176002430f81550992206c40f87ff101a11e4276862906020c344a640cd8cba0334004414781860492066c0cd082a0554177861f053a0c3428a81fb05be128c259862d054a07dc0fc814b016a0eb205dc00905de05541878087028e002421380bb16b2206c40f880d102611e40c5862912f60b1440b40bb8cba002418781fb05360554177861f053a13241c780bb1036207c406847909da062c314872f0e62) (ReplayFast.packedGroup 6 0x1c02b84db0992109c18580090b8a024c0c5830316e210ec4d985cf0d161a5418e81cd00d5024e3d787b3071a010417d88a480130c2c0ae812f000e015c004865501260c0c5b885cf152a1a2c14d82b90aa2282c16d409391b60e341a788a5051207cc17687ab152501c6345869500d715443bb8b8f04862362003c093000e01ac3c5878700ae0c140c484db0992109c063880c80d7003c0de8c4100ae12340c484c905de05541258a85024e065c345868f02120b244688259119d001e0078093000e1ffc3c4878d006b0bbc28d4007800e276444f4007801e06f4246805700121324079841d09fe128425289f50f461e7c141806b049601c401a8a830166193400340f3837a19540798b6312b903ce6208895113a195441689eb112d024e0498057060a22043c9878f0312136c26484271062031e315810913aa1c7434586db0e02065c0cc82f9013204c4095857d044a1aec36686650542053c30a8b2e8127015c04987ff0fee20340c5862b06062dc434582230db21544372815d0616031617b80af8c7e0c5404ec29b0c2622c2049c0af001e024c4e788288127171402b809304be222c10e81670c5626cc34582230db2154437282f90c820c5c18a809d017f0b9428640af80ae02bc3c3878b0fee2074406818b0c560c0c5b880bf04a502be02b80931052222c44e80bf113d015e00480af1142031442481890992031c41088df0602015c49781e5122602b4616858d0d161a3c13d856f0df223040d28bf3076a107c07a80f30aaa117448341e5801202bc4508301001e1fb43f884c9086a1044269859700ea230413d858d098a029c0658b81123901d62cb84d30822055424684df076a151420f85610abe0dc403a839306b20e9c2568387097e11d202bc009015e2284063882111be031402b8930820316dc1b140c7801e002405788a1018a21242468189099231040de89130506092c04181270136241a062c009139a237a057c00f0012132421a842711be062c0498821015e212424681b9018a24bc3578913126230b405686290d16032448e840506b62bd448340c5801e00240578849037212340a880931042237c0c587ed0fe2132412e86e50dce088c37c86b9185a049c489817d02fe134c3398b7b00aa0bcc27f891d120e23041e6847b018902be00480931042237c0c5800f0992109c097847d16e210ec3458695064e1ddc05780c712261e944838af51262247431480c989b22f72063ca070822134c48e84d9126218a431b86e10b0602c61bd83a6815f00240498821025e24bc1a7827f118202bc48980ad07da083c08040af8012237c5b882230dca024c410892f14de04bc1a788c10d1e1a2437c800f125e19545788907018e0ed2049c9cf001f02c40578093001e2b9c398872f0aa21b64264842705462fe43ff83e3113d003e0ae8093015e02c4573873b0dda1ccc37c87310612088c397855102de11e426d84c9084e0c2c2c9880d0f621eb446e80c90c4a18d431b838f0c0e160c0f28021032e066438080ab0c4e20c4093812b086e02a4177838d0632003c2e28a070aea234c30b80598b5218f2007c37b10620e3c31287ad0f6220342a888db07ea0c6c1d980e915ee08e411f890b119e1b5c007835f00b20baa18dc8db014e2034469831b0be62f0a1c6c7b30f5e09fc13d88db008222920f2c7b30f5e0c2c0ae8187093205340da82ef00d6030c07480e111a604ec3e3888d119d024e0f280ed015e02c457387310612088c39786d90992087412f82a30c562fe417c889f08120e3c04942a3911607bc46e425f86060c14445421d8312062c44541e5815e02c40ae8ae70e62088c4ec830b029a164c0c38021106102be05884c9015e206c46b818b0c560c0c0f2889b0386087408486a90e3a210c345827b05360bbc0cb88bb024e0a8c45341e5815e206c05888d7060618ac0ae830b01fe079418b829b0dc61b942a882230c7e2dc4309884305de0b6a07fc7d90fba09fc13d8927008222ea057c0b109b6132421380ed01fe226c0c483051102210c0aa82ef11ae18ac08489d50e3a1c0434587190db6065c60b82f9024e04c409580990afa03ac48082250d761afc366867712d2131c05740ff8162235c181862b0316276406d830b10862dc434582230db21544372838c8163097c2e280091256135c3f687ef0fd61fc42648435084e24c4573872f0e621cec36c822306121a0446f818b16e218a435c8c170c02189c42486e10c6e049c098812b014e181430480990b060e5448984031042010c450858b0616281c02087490e9e2474460865f07be02c413d805901fd100e177815501d61c0c59282990bc5097e004892b0806228412f88210086237a12fc0091256100c450892f12620024573873104462dd40958131031213240cc80ed11be0c0412f4403801224c42018151001224ac573873b0d021bb439986f90e620c24111872f125e11e426b87ed0fe21324213840d104209fc1fa87370eca0b8c46f818b18361ae431486010c4e02a409386e1086e181c304841b120e2c2c0a9805500fe1ea220dc7ef0fd60d341ae85550ab60ed4460440d93b2100e004892b15ce1cc4111884916e2237a1fbc18b0c4a136c26484270dea1bdc370822306120fae60d839511b10f0605683c087c718940c5830305ee15e432043c78c0a0c2429743c18ca2)) (q (ReplayFast.packedGroup 6 0xac418882900861fda015c4b3043a0354397873b0ade1a040ed853b00ea118c233848707860f2c3e283cd01862e54449887f00ca1ffa014c093000e07843aa821d0382031c26181dd106220a442385b5061a08e40c78333060206640c281b3155e00a40998097005625da0eec0d50e5e15bc0ed8661096610fc03a41db91ba1acc44f40758c46128c261821d01aa1cc41118197024e0c24397856f0a7618d423384870c0a1f142248327039a1acc44b889300ea21fa0e6c8d3119e01d445241b3831618a417c818f8c52130c00381e10dba1b6435e86930ed6035427684ef182e2de4300863708ee0e6c09386050dbe20ea09ec8471296227a063c7551136210c46b8929042a1acc18082e305ca1a640d981e3117503060c584cf0c52306c17c81dd0c6d024e0c78093124e24bc060889d03de24b2060c093124e130c0c7892f0182001c0d3815113b20c2c40e88db0316031c2c989e7024e13b4487800d1205024e00381a70182063c049815509120584003813f1612070c07681db027a130c0e682a317f202c444f41cd9142237c49881cd118104f649588d7113622ec13e86a88127063c00381a701820c2c4ec81510912058409f813d0986024c0c5817509d2279c398859312260c2449889390dbd05d600388210162207a049c8df11ba203404984e911a21cc41e386de827b24ac40d892911ae09fc35384cf06061a0c09bc1371219049618681550c3e202c2448103027a04943a3867503ee05d4043418f8cba001c0d380c1091204fc0aa861f02061454186880b094619ac0b1c60d0c390306060826302c6130c0c7882910922fe4418418f82c6030406a872f0ade063c4e186b311bd063e0b180c104c6001c3d0879d114205de4458177113d058e06082630fba1f6449388431136235c4958509031e0e5c354821513aa0a6c309827904fe09f4171881b117600b40fa81e302b202cc0b189288183098c0e080c1105220c4180868481830a7c24080d50e5e1cec2b786ed054205244a5871f0d660bfc06187af0f66236c30f864f0b3a170446980c1101a179403d88a485430a7c06a873b0dda1cc411184c304c6001c0d387a30f3e222c35c8269024e07cc3e282ed0c3e0c3416b84670c9e0a9c34f88010cd50a7e13189271086226c46b86b30ade1b8c18087d90fba085436185e505c6206c45d830d0f8a1514351850e84d322742f2887e84c71d5432d8263038a09bc13484c310921fdc42282c1106109a613181c50eaa196c13784c3000e069c06a873104460574185895704d21ae42c98127125e20841e486c884d3098c0e287550cb609a4137c8d700ba24aa131c75504c6001c1378849108e02c4418426f84c61d5407680d50e5e1cc439d86d904460c24376826902ba0c2c2c98931125e0d1c2f2829b0aa62302134c0d50e761bb439883090446130c00381a711b6237446f85e502ba0c2c45188a50c0a0bb40f982df04cb119423980ab12e9098e18580db11ae249c3aa892b0606235c3ec87dd01da24a42e4827d068222ea129c4550c7d093e29f80448117134403481810ef60d9c04541f582be07d416e40bb860a02ec3bc42438b9a0d8211fc6250bd2251a11cc4c306661ae2112c81913ce03e2107c3cf1739024e261809283cb04f41db41d38602252a0e6c27d0bb9069630283a082df0c0c4a1826882cf11545c7414f8c8a053c4fe8731064e049c18485bb088d053e0568a790c8904de30286de824b04dc09e80e081eb130c277872f0e6205bc1dc842d09320dec2d984b881e702b41d186aa81e30c0c4a189410dca1b6418a818505c62172063c303098618ac4d886b8816318942618303065a26c450682650ef902ae2528187101d024e1f484ef0e62088c3828309008a18142c380930c6d026e1e280148127180c5a483270ed10076006801d088101d6033812280e307440e9826e80af132404d404991be2084489893106ea2472023c3270161003e20e897080130c144d6877901e209fc1b28124800f011c007800700ae01240c48009086a23743f287e902121aa4345827f04f630b449688bf00ea2442024c057008e0c140c4800902c2001c26d84c9084e18944d6899304661de405680f10c1209fc13d812505d61a6436a83090e021c2c37e88d8808f0124023889e80930024003805709b6003c26484270c4a011c12f821d11160bf444e804910fe09ec18b87a70dc6029c05686e1112a0dec035404985fa22743cf87a3001e10d41da854500ea107c2aa8055112a224c1fb83e708f62d82023c00f001212340a881b905de0c2c5d98263133a03a400a80488013001c02b84db001e1324213800903120c1402388310c56042435489d50d1609fc3808669185a21141bd80a7107601ae26982bc808f015c1828189000e1324097829f029230c44a28a170d321a6c1118b050d1202ac23489ef0a520cac37987610c1617ec30a89c08013001c02b84db001e132421380090f221e544148847106218940c5830305fa2114185828d008220ac13d83170f4e2a8c56786e3014e02b427986e110760dec15e4009801211f402b84c911ba1f8c3f3818b0c560c0c5b880470d161a3c36c855105920be417b863f0c8215ec2fe824e801311f4003805709b6132421383310c0e00243ce87a104be08744458167087626cc17e807080130cc4303847d025e) (q (ReplayFast.packedGroup 6 0x2be018815d061600a44e7858100be0214039c0ad0616057401480af030e126c0c581b511ba234c06180730cfa0e345a140af899a30b43458551015e237448d862b0606094c06440af8d2a1ddc11186e50d221c2434585510db202b4266830b02ba00a4312852f0c0a0594193857f11a60c0c0578184810b03a42db84050361017e01484d110261e243c6880d1042017c3fb81b907321a5a02fc5c50052207c181862b0316250c4a081210dca1df436c837f062e0c5432080bf05f1011605683ed099a29bc37286eb04460212018c05f008a02ec058803104ce03dc18981251222237426680ad0b19049601484cf01fe236c07988d081ef00a440f880d103a202413e80fe806300a40df8031079a03dc0928911107603d44684125843a30b4345856f024a076c423412585ea04ca07bc029103e203407a87f68163011402f80bb043a02c402f8029008a06fc32a819c81771ffc0ca888a80bf00a42c0805e8143133c0c48305046618943028569024e0282042c70d175e064a02fc04500be021402f821d016302c440f891111ba24c4616830104462752058c1610052024c41088df12260c0407f89430c522504056827b0d321b9436c85ff05d20c5404bc9af05ed024e01484d101ee08ca042c155043a22543ff888b11421334056825f0c56305c3d3868b04f61b642a8887f05ee18fc178829b0c2600b202fc5c5005227840df865300621014042805f103e24444f1891a80bf00a40928a1500be097c4a189d4810b087401488951116227c450889704be0df409040458052024c0228847008a02142668910810b011404b802909a2121446e8301042a1ad41728127010a22fa04bc89f008b00a40228093837a2c22022c21d099e024c01480b1017604cc022883b109220c43148941012e075c295883c808b133c014848501ea234446f8587008a0c3401486990dca1c443ab8b950bca030c452828f04ee16742e088d307a61a9458885d3119e0d242aa841906f104ce01488db01ea211205dc21d099e024c01484d1090a2254414888b113a095c4a187750dca1a4c1348197024e0216042882f0a8902c610e84cf01da00a426884850c7602c432a84fd080e04cc11980bb0c0a26540cb4133912a20b444b409381da00a42e2841d006216b40de86530266244444f8847126213341828c310d421e0c34c86db044605240c488dd04421ab40cc82e5012504ce014841d0b5a194c01881bd0b8a03b4092c0290162228442480f511bd02c610e802904be1894091894312820484372877d13aa1b6418b83150c82225441480b105ca12aa091c25f111620c43d687b10ae5048631284db099e250c4a0877d02ce1b8207fc3011286169a07ac9430d321aca063c8210caa06ec0ce404584460c240cb8535008902c610e82f91115024e31582f915c21902004c4cf001101ce267807280eb18144a7407384460c244db820a80bf017c445402980e6235c03a87db0fae24a426780b112560c0c004802911360c2c07f4029812601cc49484cf11ae062c0148007123e122403a87a70d0602b409b40b189c6024c0398029000e247c244842d00ea03b43ee87d902aa187c1778b090302070c04382c5075e01fc3b3409380e6001c090891e80e7001c039809311aa062c1124093818e00a42448073012602c446e880d01ea237c0a788d109aa281c46989510e620c2429780f78c0a111207ac0730162203446e80930052031c2728489085a03dc1a48515058a16d425184b711a625941ef80c301e902c601480c702a2122405881030c3e0c3c40581230a2a128c22182ef075e00dc0c04123818e02c409280288163062c0498029018e0544244807309860584003817513ce0484177818100aa0c2c09180b10b26244439c88f68247244c26a800d140e110c483891d064e048a090c13f0051031e03981c3161200a2039c0930052031c03989d902aa130c0b08007024204cc5fc83010a6e08e4498832d0cda0b8c093847f01d6241a099c007113e02c445041218546237a063c02913b2130c0b08093000e03e446a889917f20c044928661124612cc196843f07a217ba060c415163d01d603a881a812f15bc064845705d101d646b80930052001c48f89d911360c040b08073125604244ea868b0ed61b6c090892880e7122421684e30c3e0c3433084b3087e04fc177899080931384310835480870df4107402b82a206dc2f085c2805300a40158043108620a442481ef060a04f2021c02b000e010c02489c30f421e740bb404981261714021802b11361f6c3eb88d70d661a843c181051251010e0158029125622840e988de805700a40158843109220c400380b1108d00ae01580d50e620c2411184c302ba00a400381e101260c2c0a684a5030e12d40cb81270086164c46e852f0c0a1b3c1328449090e0c9c5d181cd087e255a021c4c301aa1cc4111814d030e06640538197024e064425a84a506161ccc37c83090cae05743f887ed11be24c4594860504ca112402181c512ae26e434b83390091010e3678487120e112419387f1061612040ae829301b610fc48e83d70696048c1ae805500ce155460888c110be01ca015c8d7005224ac18189290fb21f7432b8093061609bc0e28293008222ec172831515aa1b8c37282b70db2088c18480c080531d54063800703c2024c2da86610052) (ReplayFast.packedGroup 6 0x13341828923020a26b43c080a7044e051c08d400d80521214018801301260c2c0ae842d09be01cc043808508220e0400e808b01620c0c3f2891b013a0f6c482800d08820d4c09c860f02961c5c25a8998813b1f94146804104da2b32045c0290026273c018808707021044185808500e6022c46980af119e0f6c04e40af8062028600682c30881027641887af119e018c0008041011d00760188029010e1044009830b010a01cc045809d139e134424288df126224744a186f7003a241c1ed8849120e018c1a5848300020d7c5a7808f064e155414881430431021e009830b02ba00a4050808711b602c449640878062004c014808b00e602840438485013a1954118830b02ba09fc05780b106060ef448d40af80521214018809d0caa08c400a84d115e2024c0ae838f000e1eb43d887af119e04b417182e5073e229431083b50a62159a050c029090a134401880130116027432a84fd079a08c45788073071e001c49788df0fd61fbc4988849123a241c4a1812d00c6120c37b82e5169e150c460409d890a024c185815d085a137c30f80af0596202c1cf81a1065e1d9c17082ab055a15a2049c141076d01ce01480310026022c4e7815d090a20343fb881f00e6250c06687c50dca20742f288088117273c185815d090a06e40f2893f0d5e2dec33981570b62030c00a80e10f5e1e243ef87ed10161f2c3e0862b0c260b62043c029108a20c413f830313fe16742d28983107901ce0148013139e0c2c0ae880d103e02c4410405f82aa187c186876705de0b7a022c2b9057615a201cc28b0231004e0188029008a004c039805f02aa00e446d888b101a234c46e809301960f8426788df010e088c0e5408784fe00a424286e50cfa04fc443403980e6004c022821d0116017c0398013008a00c401484cf0072099c04380f7062603fa043c02901fa1ffa01cc02912861df410e8039010e024c180892f0cf22472043c8a1113a287c44b405f80e6004c0228015043a00c401481bf033a2dec32a805f11b6222c406883111a62374467827f0196021c33e822a80bf01cc0098045043a017c045c89f125a207c168891a80bf004c0148073037e067432a830d0c3e00c45bd8045002a087426884851286250431486990dca19f436c805f06021e7c3ff889d112e20a4449827f04d2018c11582890f8a2974061877b059d01ce0098045002a08740188029090a205462085b90caa01cc46d87af1062237404386e50bca041c4524087899e1ebc2688485044616cc0cb81270ad219ac307854c80e7004c0148485006216e432a8c41102a011400a8073113e1f94423821505ca041c45f4073802600a424280310b721954186861f188220540228015043a250c4a086290d321b9436c805f06021e7c414810704d1017e18a82f705c60a6c16d8a59028a0ba41348828802701140188029090a16043578013037e00e402f88a111be24c448e894301961a64430405f806200a424286af002606fc043825f002600a42c08031090a1abc0df803902aa011410e842d09be18ac04e82f70536017c058894302421df41bd8a29171e0b54309807280bf227c48d86a9177e09ec309805e802700a42c080311882004c45088df126203d44244013852600c40148c41090a29a42e28045002a0874268825f017618ac063808b02be056405a809d05f2087c00980c505a6034429080c0813b00a436d86d913aa250444f408b84be022c44f8847140608541cb829b05c60b94309802d117d022e315825f043a00a40508943128220a4372877d0db20c545c782f705c60b94309829b005a21fa009c0c7052600c40148c41090a29a420884d1011602740af8159018a02d400980c1071204642ed840f04ee023204ec0290162227c4238a03042a02741cb408b818e00c40148c41090a030c06880d7018a022a063c0290f3e02843f240c596420edc3ae40bb82462372045c0290162227c423873d14060854309829b05c62c545024045806200a424282310ce6039c0228655119a17040df836302aa099c177813f0115011601880450051021e445809311b901ce12f802901e2227c3548a0304f60a6c02fc8a7117d011607380df0202121433981bf07020fec071846f08e21214177813f053a0edc0458023054a229a01cc7ff103e024c410403180be00c4185815d005200e400a80bb00e6187c405804511a2243c488894304fe1b9418c825d05c620ec34682e5116501160ae80290c3e28141a4830b09a2121426680ad018a2374496891b182e09fc02283ed07421a4424882e30cfe030c043868d05b622fc61c896503f209540f882b504220812062c0ad099a03cc46d8919017f17fc1ea81a480e702ec01c805f006200a40638073125e031446f40bb8072017c0148031139e204c406881d102e207c05d84cd0316250c4a083d306fa043431487110896114c512403980be00a401889cf06160574268848501d206d40c38191007202bc05d80bf018f2344487891302de244205fc655015a2a3405f8303125e03163538930817f236c35588dc817700a44e7830b02ba203440f80b1018d02be30f836c80bf00c40ae830b0052273c2c0805f010a02bc46f8913123a062c05683d5185a0e8434a86050eee163c49840af806205741858029015e234448880b1860618ac0c5894312821b943be86d90189)))) (q (q (ReplayFast.packedGroup 6 0x15bc5ca80c30071002e0048655000a002c0b6883280170014408800b00e2058402881bf11222dec471813d07e6018c1fc8a5e80a304cc0048655001601c4002815b11c6018c1f980510001056e269840b0142069c4648629008e11640ad415f829213740c9812f02d61adc5a4415b825e108c0b540478316133c097804716f104ce00288668173061459b407180e2002c00288e510ce045c41988e5085602e44084117800a10ac40881890996232412b876b0eea15bc3498b950332030c053828b04b6045a06fc89102e620ca038c00b01be001400488910caa06ec3df828b00e1037e002809b91ca219c21588108017002447c8005800e026c429800501be002c0038c41104604960038863009209f40be40df800e21bc04d88530016001403980070172036e0998822817312340c3409b939e0012038c31101b6037c03880b902b50016002812500121954005804f800e1fec431885304fe063418081ed0cf2030c4d28870801700240af4005824a002432a86b10c3e0c3c0ae8025000a09ac30f815d061e1ac401280050c8e013c0e880510136002a002c1d100a217d400241c3800e1e5c3cc861f036b1ac40ae830f004a0014323800b009f10cc15382bb05b5002e187815d04d62ba4128400582ba014426984df13a22eb44b284f9095e12cc25b862d0c5e013c005875301ca14740a783a706760012092c0730012049432a414b90de095c43141258c3e04940d6848d029506b60038822824b06b40af80070a8a04940d881b3800e214a0d8c04910c506be4288257109906b60af800702e6208c00381ad0bca05f20d6c00710c606463728309000e095c437416d891a059630f814b82aa00740a0c30d004b0ae40124125800e09f413f87f881eb09fc003858701ea0fb43b987770eb61bb42ec83170bca155418183b510ad03f62c38309049e1c14184860281eb161c06940e98d86161c372830901a5037e06d88048167001c43d409381d221c203ac9cf0ff501ce003887880af0f8411b4049829210a2004c653028223ec47e8867001205cc448848d003a049c14388c8801323ec47e800900ae00c6242842d11ca20cc43388fb0f7e1eec464818b034a289c40880ad185a00c42ff868f11d618142b48165024e0c9c0ae804900e6238c0b680fc80e70cd407a405791ca20cc43388fd0c4a23bc464812f084e133c0c58b7900ae1a2c34788e301920b2447580df016900a605988c8801320cc47e81a10142238c0d28a271022018c5138811082202844718009090a024c216886711f61efc3dd88c90b2e06440c587fd00e623ac37780490052029c0a5812506ae01d20d2c11910cd068647e84db11f618940cac86711de04bc269841111f6133c4648597031606145bc4193825e133c0c48197008f1a3c34a82c90eee1d8c0234191871202dc035418f90d2132409784db1196165c315818b032e061634786950592011a0a0c14102e60504246800710a606143fd8187837a0a0a0c2c653000e21ec00388630d5209ec0be4141800e0a344118141083a061442981bb16d10616003854510c6261442d417d8a8a216a030c061083e216a0a0c00710f2194c43d81750ff60a340038823028205e6003830b0a8a216c030827b14d905d600388230ff6214c0df817510de05e4436806307ce266c52f840510e105e60038417091613fc250828110e205de1b9886282eb10443578b7b08c621b4080806310e20f6c52f4173837212340be82b9179105c623384fe82df0784432416d9022238c1f388e482cf23e40afc00710ed056647a800710e9026e19183250135005e00b854a829b0d640a6414f89462cea0a6c17902e211d20a5c4e51395051e1b18463046103160dc80c4828709842f841418606218a062c151018904f640888e30e2623aa09cc8770b4a21c209bc11110e104ce43180d984ae303c35940d389962362059c007060e02cc35a40cd800e02ce26684cf11cd01b600388e511f2238c03688ea814b128406c80d3004602cc066822d014903f603184830df21a2407e4047884e02d4023849c825b001c60d868b02122242092c4cf1355046600388fb11920464448406980d2121426883428247273c4484121800e204208ec00711f5046e00388f8823304244a0409589a608f411d8094820b018c03088a881ff23ac2d2844a81fb2e7c4f740f78c4a18a446f40f5880200a40ec40f1800e23d2073c0071065030647c858711c9014e3ae81d8805f05441858ba308ca00bc177899d01c2014c06040e1826a0a9439340c18b362772029c2ef0616054409d8135075e030407089dd08de05cc029407d85de0c2c0a8807c81c70aa439340df864e1572068c30b133a034201ecb9b007a05f206bc12f00ad034649f8345035d03363a8811c8197165c2df80bd02d9031e0938055003903160d68500818305441858696817f0c04212401f861e007a05dc30b0a4d02d6264846880f70c3403d40b1863e0d32057c30713a902761ed859481170c2c020408780c601ce1ed8000806302b405f402988de186c1c5401d82aa142a009c2170739003615882b30ad100263088336800f0024003800d005207843e887d5006a2262004c00d000e004c40c8029034e160449287d30f9e00244914013800e003401481a70b0224942e281e10fa61f3c62089d9037a107414989091132) (q (ReplayFast.packedGroup 6 0x20cc433812f1022238c47581c71121006e00480178002005a00cc5c1028d002e00480010016059c027801793da258c13586b080170024000865914d202440df400989a60004005800911fa005c004800115e223ec433881111f220cc46488e311d60fcc2418063007215542ad83b51159005e00488fd0012000420885ad02de136c00b852d032a20ca004c4d300020024005c3f90462140c2318351037d0026005800710f202cc312800702ce218c3fd813906060022005c00114d2118c080800b000210440038af11046001c43687fb010e21c2005c001183a06fc20885ad0702134c578808f0b2e0a5c5d0803b011212d400c801b0e2d002613f82128003002c00388790002002c02b80090046001c41188630ca621ec18180f70f321e5c02a802d00832db402540358606001c3cc879700aa21cc23e804b005b0b94045885a8047001c41188630ca621ec18180f700aa214c0c686b3042a05244a386990d360b8c172839702161aa42ce86db06121a2442d8613089e0a6c13c82f902d2078c016821f024e119c16381f314b2086413986050bd606ac0f584bb09fd002600580070f321e5c01a848d00ae194c07b800b000e218c3cc87970002214c0c68023083a01e40418c41037a0024436886f049613fc4398c1f024e04d4052842704b221c406487188047001c4318853031a0bbc0aa887b060603dc3fd810b0d5202bc14d827904f61b6c42d82f903e600b41da821f0c26177c4cf873c802f1044269818f1069002e47d88670016014c03380231066015c47e801711ca010401881e08083000402a88c9025e109c31284cf031601a404e8b790efa117c3458b8f01920bfc04288ea802f002c0298057004620cc0d087bb0f7e019c269848500021dec51380a1002e1ff4044804d140a184c04788fd119225042a88b8f05fe0102011c02300cd01a60c5862509b6133c111830907d60a12033c8670016014c000805500d200040058067099e014c419889111fa12341778155010631040de800909ba0624312817f11c62394477812708f60ca42138b5b0e321c8416486e10d2a1dc40cd839501a5019e005805300020154033806982c2224447e81890292009c0d281e080cf015c408800b00a623f4312889110660554177848d0f7e133c26f88c902320a1c084812d0216049c3b580a7015a0a6c125852f0c6e239427d86050b0601ac163814f075612b41c384330a65015e005816680a7194c0b3404b862a0dbc288400b801613c2009c86d014221ca005c04b000e21e4431800b1046004c42981c302ba06442f280518f8a216a025c8fb0096004c091404b802613c430f87bb11221efc0da809a807316945a786f50dee1be402b82230eb2303460d40138096004c00384f10f321e5c43c803910c6085406c82e510de216c2698413020e05c43e2404b8026001c01c87fb04fe06c200fc007033e007c0c6823f015d00e600980070016208a013c47d16a204bc4f2401390ce000400580390b8a01540c484f111f620cc40887bf0f7623242678149013a078424284d1001a1dec4a0856f004e2e5417f80c30c3e113403d808d0832014c05088eb11ca03041e9810d0026291a01cc867033e03b40df805509be13c447d88330136232430f814909a62dec04e81e1085a12143b7400b801601cc00588fa80471efc3dd80348017000402a800b0102020c6208009173606f46208023000e052c439885b10da21bc3ba832908f60f942ad8248804717142b688e5115a238c477855b094d00260de8c4101061344138800880170bbc06885c50caa002c003804f0ff6218c429814b04fe0e0a005c48d0b8a195408181550002026c2698039049613ec025830d00ee01fc0aa82ef0c3e0a7408181fb05be0a941538023071202dc00583ad06ce0394254854f0775012e186815505de187c14e81fb05be0a9c3e281f9009603945d040398c3e050200fc6a9062e2ccc0d7400b874e09141d44009891a134409f866b00d10016265825908720b2424b87710c6d00060028867000a23ec0048005003e002c00084fb09e600e400f80010376002c0048050807306ec47d88910072011e0c484dd034e011c31488c88003007c4e7801f0016001400488fb000201460b380051122045c4724001882602f45bd811f012a00040b3400b803e002c002805105c604cc4194051837a20ca00fc005003e219a023c427099204bc05c8197048a1a2c34786e105920dec5ff80b4803f014400288110012001400580670caa23e4267801f01e613cc27c84fb05c60c3c0ae8bb10c3e009400681a7033e137c06f88c911ca04bc314804709b2116449d893311d601bc5bf810480df18a43dd87bf013a011c03184d911c623ac57b81a90279007e171801e80cf00144338051000a2044002889100ce05840df8005001201ba04ec47d025e27945bc406f82ce026c5bd88e300c60fcc52f83f90a8a23ac456855b0139019e03381bf09f200240b2865480cf001447d800b05c6001400484cf1066059c4488811085601bc472400191c623ac1ec828f0002019c456413d84020e142188492826712345f2406f831212340bd81830ce6049c0a281df11d5014e037805280e3055c1fe400b8016014600288fa801701c400280090266002c62088330826134c4e7889102be069c01ccc411066104c46480bd1282) (ReplayFast.packedGroup 6 0xdac0c0401788f200ca007c00100521ac2006c00111ea13043df87bb091204fc00b881101e613a447287310dfe1b7a004c00111ea232441988fb0982006c26b8867001a23bc21380210d161a3c111801f05921cc405a8b03064e0e444728a2b00122042006c8670f76006c00788910292120426080010b6a0c3428a828d01aa1c7c397873101861b6418482750c0208d4302800c8037006c000800f038200aa018c3ef0ab602c41ae402b800223ec41988ad10ce23e432e84810032093447280a111c615b42ad8aba8053197401a85628033120406a87310446008400c402783aa073c1634019803209344764019804203e200ac019007a005200dc00111ea0bb40f1828911f620cc464801b10cd00860c58020803718a40c584c301aa1cbc39886d904460c245bc8c1b165218dc09380a70c0a17e200bc1b702a2122409f8a1101c600aa009c1e3052a0bb42f1400f80021d52006c18d096e188c251830d0c3e088c2608b75033216cc09380a708ce1d4c22481fd0642113416d82e1056e07e4123871b04520cf2004cb850e720f7c004400b800221d457388ff0025002647581ff11c500163a48a9f167a0abc4b48aa8800300c4002800f001200040058017037a25744f5801b12e2067425183cd019a001c47c88e50046030447588e3034e0df41a5832908f6072421c82cd0b3a049c2ad8649013e22b2005c017001600140188007001e00043df81a70b5a067424284d1001a011408a810f0085002e0028029002e002400780010312001c47288331102009c0058b5105fe238c02a868f0916257c20c82c9094602d4325832706ed00a600b8005000e048a00bc005000e204400b80290046002400280cd01e500a600280070012239200bc03102cd00160238001007e00ec619819d005221e4439816710da161c1f28005024e2a1c00b804710f2219c0208028808f000401f803b001e1074333403f806200ec0078001051600fc2d6848509a20034022810f080e0054021c30d0a720b5c4ce816304c2085c15f866a807f00a40078001007d010606d8166807f187c18685390c9616742e084a312be21e4439816710da0724438403b8076003c000803d8b8214e201dc017005221e443388630ff60dcc438403985de055409d807f0301005e01c8017109d00e600b81b2806b09ac4b140318b02003a00bc017001d00a6004886e804f062406b401f8c52062c370401b883225c2007c01f000e23f400488e50036204400088fb001e23bc2d68419083a101c014400f803e001c000801b1022002447288fd11f6003c0138832801f001c0de800f13d630cc014c16711d625244714027803e001c47e800900362044000812f0052224406e89610a0a01b200fc01b0012000443387fb10f621bc01388530046132c431801f1046003c4f5813702cd007e0c68305003e251c354810902ce167413c876b083a16bc46c402780ea006e00480010036009c43388e501da23ec01885ad033a06e444889e311d6101401c403191fa23ec31284db10ce239426680ed11de109c018889113c606244758c2d0d161a44370867f06f600d401cc09b02cd00d647788e5091a10141408b0711c6030c1e080c701f500c647d8867099a263406280c3006203cc0b34031882e101447188eb0652010c38389b4804f000400d8009000e21bc43d8023004e16b40ce83cd0372214c182803102ce09fc07e85a68063105c202886d10e20d2c2b885770e2a117c3bf8b8e804f008c004800710de009c4298305006203a40b34031800e0004439800910de0a340188871080a16dc2fb89d7067e0e944364031800e05da013c00100460024003886f018a009c0b381110125009e00081b9131a21cc004886f082e21b401e8ab68037006c47e88c90c5620cc00488e501da0004433818b185a1a2c34786910d2a0b2433f802711c61d0c0b7800911fa23ec04d803111f1009e43384cd09b620cc013816f0b5a0f3420b83ff01fe059a013c0ad099a109c05a849d01920c9c1c888eb06d20ec42ae401b800e21ec431800910de208c0768001004603d40b3801b037e27840ba8c29004e2e6c55b886c8037001c43d80ed06061e5c3cc8823003616b420b828d0116023c0bc401b800e21ec315830310de208c26f8027006a006c436806307ce0ca40208a6114f6254c5448a7f05c60b9427b8405007e0cfc42d82d50435006e003801b05ca216c0f182970aca22d200dc00710f6018402040098002134c004895d0036048401c401b8072001c0008009091a08c4475803b0072001c269800100121234118850115e2137c10e88e30036224201dc039000e000400484d312ba204401c800700020024246823111d6000400484d30a02123453480390236001c46488fd01de224201cc86700020024269895d0ff60004004848d046221c401c803b05ce218a01dc0010012123453481668073000400484d30a02214a00dc61f00be12bc2a440098012039c4114009800200242dc847708ce30bc0dd84130b5a134c57880230036059c01d886710c6214c01c804904fa014201dc007008e224201cc16710ce21b4431885310f60634024812502120e5c4a380550dea116c2e58242804f07844394023823a21e200dc29914562c940654019861a058a005c1890292009a004c00100120064005800115e2006c0df819d02de))) (q (ReplayFast.packedGroup 5 0x4c41b800310d600040e08629098200342e280d50e620c2400286368027000c2608bf903661304000800317f2070400685c50012213c41380d50e620c2446c80058cae0012001c003001202cc00a80038012000432b8003038a01740008003038a002432b84c1001a171441984810cda1cc418488d910ce001624089370a4619b439883090e5e26e426084d703161fd4005801f0c4e04a41ca858b03d20012001c4c1001a000c00385130f32208c3cb802c8007219c0ae800d0012000432b8833090224dc260866d0e620c2446c858304461cbc36c86050532000c314818b00321fd4005816f014e049c216801303fa02ec18584a501561124232846d05c20adc0fc8247045e050a00cc479003100360008159004600340b3401b806e1c5a00cc12f0015003600688c9001f001c431400d80361304006800f0606033c5fc800710a627643fd400f8c4a0c0c00781ac801b006400d84c117f22244070815505de130426b87bb0f7e1ee4433800d031623bc213847915ce093449b800b0e5e1cc439986090c0e049c21b801f04460c2437c81990c4e0264185802f115a00c4471848f02a600e44ee40199066006c00c84c117f2008444840198032219a010c4c1090219b4398830911b2160c12680010042071400087bb0f7e219c47287f5014213541858071014e0ce44554021898212043368731061223642c1872f0e661be436c8625090224dc302824d10ce23940c5800b0142135405e812711c61b1c00988eb0b7a22b200dc0090166005600488fc801f1304240866d0ebe1744398855106122874320400b814619b2004c00b0012001c0008874801700540b08009000e008c26088630c52006c3fd800b0e5e1cc42b786d9061218040078853017e0c040c68537034609ec04b400b80161914437400f802a0544004800700361fec0118311058a21c44a883df0e761bb4340800f0b6a187c133802512ca216c061827b110e0194247886c8037002400388630046130400a84e300022d641458853017e0c0429b82e30c3e0554133830d0a2a216c0fd802505be12bc259827d0406083415780eb03f207dc0b384bd14c610fc0a640158012001c00088230046120433688630e5e15bc359875510a5002600088f50012005443388c9031623ec31484c10f7e0554177861f053a00041868515051a07ec16f84a30c5a0acc0fc8445084223bc573872f0e621b6411186cb03f9005600088f500120554177800f000223e432e889104ce22b400d861f053a0c3400a803d0a720b7c0f388eb0b3a09541df83dd040e21f410481131021006e004856d091e0554177861f00020c3428a80250952) (q (ReplayFast.packedGroup 3 0x1c3fd80070eda1e643cb827b00fa216a005c86700222244001800d0b8a00140c58013044a002c050881113ce2392009c18b0c52130426b842708f22b9c49b872f0e621ef43dc88110c0e18242a8801f04460c2424f819911b2189c2c5857501521d2430b80590481002e005896b027e122400e80e105de130433689370e62181411189fb004e02ac190801a8017062c26084d7044a005c2138ae7126e002c39787310e661ef43dc881111c6181c3048437025604c400f822306121be424f83f103322364313858b013202c43a4835f00b6197a002c9d900071304004800300260014003882510aa17b439440058012) (ReplayFast.packedGroup 1 0x8c000800310ea000407880038006003c4648003800a000c00480b2800b002447e80038982002c0038bf910a6000c002800b0606))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21929 : (runProg 6 (evenMask 217) (s21929,get4 s21929 0) p21929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [40, 46] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h60 h64 h78 h86 h87 h90 h91 h94 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u93 := (R u94 (R u90 (R u86 Z1550 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1556 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1563 86) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21929 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4783,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z994,Z6461,Z994,Z994⟩,Z2081,(R u113 Z2928 113)⟩,⟨⟨Z184,(R Z5259 u93 93),Z184,Z184⟩,⟨(R (R Z1222 u22 22) u23 23),Z6869,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,(R u43 Z2249 43),Z3399⟩,⟨⟨(R Z379 u16 16),(R (R Z5808 u60 60) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1575,Z2484,Z3666⟩,⟨⟨Z615,(R Z6100 u64 64),Z615,Z615⟩,(R u45 Z1904 45),(R u113 Z2720 113),Z3885⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4902 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1063 u22 22) u23 23),Z6540,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,Z2097,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨(R u65 Z226 65),(R (R Z5311 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z7333 u16 16),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,(R u109 Z2315 109),Z3467⟩,⟨⟨(R u1 Z414 1),(R (R Z5857 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u113 (R u65 Z1714 65) 113),(R u49 Z2526 49),Z3715⟩,⟨⟨(R Z746 u16 16),Z6196,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1965,Z2792,(R (R Z4243 u60 60) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z5045 u126 126),Z88,Z88⟩,⟨(R u94 (R u86 Z1138 86) 94),Z6644,(R u94 (R u86 Z1138 86) 94),(R u94 (R u86 Z1138 86) 94)⟩,Z2202,(R Z3235 u64 64)⟩,⟨⟨(R Z295 u78 78),(R (R Z5416 u60 60) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z7433 u64 64),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,(R u45 Z2332 45),Z3525⟩,⟨⟨(R u90 Z505 90),Z5980,(R u90 Z505 90),(R u90 Z505 90)⟩,Z1779,(R u49 Z2576 49),Z3771⟩,⟨⟨(R (R Z826 u78 78) u96 96),Z6304,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,Z2041,(R u87 Z2833 87),(R (R Z4610 u60 60) u124 124)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5138 u78 78) u93 93) u96 96),Z158,Z158⟩,⟨(R u87 Z1187 87),(R (R Z6778 u16 16) u64 64),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u107 Z2227 107),Z3318⟩,⟨⟨(R u87 Z340 87),(R Z5755 u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,(R u91 Z1412 91),(R u109 (R u107 Z2419 107) 109),Z3613⟩,⟨⟨Z565,Z6048,Z565,Z565⟩,Z1862,Z2667,Z3847⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z6380,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,Z2059,Z2873,(R (R Z4712 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4796 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1003,Z6469,Z1003,Z1003⟩,Z2085,Z2963⟩,⟨⟨Z189,(R Z5263 u93 93),Z189,Z189⟩,⟨(R u87 (R u86 Z1228 86) 87),(R Z6873 u64 64),(R u87 (R u86 Z1228 86) 87),(R u87 (R u86 Z1228 86) 87)⟩,(R u107 Z2272 107),Z3434⟩,⟨⟨Z385,(R (R Z5825 u60 60) u124 124),Z385,Z385⟩,(R (R Z1593 u23 23) u27 27),(R u49 Z2491 49),Z3672⟩,⟨⟨(R u45 Z622 45),Z6124,(R u45 Z622 45),(R u45 Z622 45)⟩,(R u109 Z1925 109),(R Z2756 u22 22),(R (R Z4038 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4934 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 (R u86 Z1071 86) 87),Z6556,(R u87 (R u86 Z1071 86) 87),(R u87 (R u86 Z1071 86) 87)⟩,(R u45 (R u43 Z2114 43) 45),(R u45 Z3115 45)⟩,⟨⟨Z249,(R Z5373 u96 96),Z249,Z249⟩,⟨(R u94 (R u90 Z1334 90) 94),(R (R Z7352 u16 16) u64 64),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,(R u109 Z2320 109),Z3493⟩,⟨⟨Z460,(R (R (R Z5866 u60 60) u124 124) u126 126),Z460,Z460⟩,Z1742,(R u49 Z2530 49),Z3739⟩,⟨⟨Z752,(R Z6236 u16 16),Z752,Z752⟩,Z1991,Z2804,(R (R Z4304 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5055 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1175 87),Z6664,(R u87 Z1175 87),(R u87 Z1175 87)⟩,Z2206,Z3258⟩,⟨⟨Z307,(R (R (R (R Z5714 u60 60) u93 93) u96 96) u124 124),Z307,Z307⟩,⟨(R u91 Z1388 91),Z7647,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u45 Z2336 45),Z3553⟩,⟨⟨(R u43 Z519 43),Z6000,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1784,(R u113 Z2603 113),Z3810⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6324,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2047,Z2844,(R (R Z4640 u60 60) u124 124)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5155 u78 78) u96 96) u126 126),Z162,Z162⟩,⟨(R u87 Z1192 87),Z6800,(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u107 Z2235 107),Z3325⟩,⟨⟨(R u87 Z346 87),(R Z5767 u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,(R (R (R Z1435 u26 26) u27 27) u60 60),(R Z2456 u64 64),Z3617⟩,⟨⟨(R Z587 u16 16),Z6064,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1870,(R Z2676 u124 124),Z3868⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z6400 u64 64),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,Z2063,Z2880,(R (R (R Z4724 u60 60) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4865 u60 60) u96 96) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1009,Z6484,Z1009,Z1009⟩,Z2089,(R u90 Z2992 90)⟩,⟨⟨Z193,(R (R (R Z5274 u60 60) u96 96) u124 124),Z193,Z193⟩,⟨(R u87 Z1234 87),Z7232,(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R u45 Z2299 45),Z3455⟩,⟨⟨Z396,(R (R (R Z5835 u60 60) u124 124) u126 126),Z396,Z396⟩,(R u87 Z1618 87),(R u49 Z2499 49),Z3682⟩,⟨⟨(R u109 Z659 109),Z6152,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1944,(R u86 Z2770 86),(R (R Z4110 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5009 u60 60) u93 93) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 (R u86 Z1126 86) 94),Z6604,(R u94 (R u86 Z1126 86) 94),(R u94 (R u86 Z1126 86) 94)⟩,(R u109 (R u107 Z2140 107) 109),Z3163⟩,⟨⟨(R Z272 u22 22),(R Z5381 u96 96),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R (R Z7376 u16 16) u64 64),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,(R u109 Z2324 109),Z3500⟩,⟨⟨Z477,(R (R (R Z5872 u60 60) u124 124) u126 126),Z477,Z477⟩,Z1769,(R u113 Z2550 113),Z3759⟩,⟨⟨Z774,(R Z6264 u16 16),Z774,Z774⟩,Z1995,(R u87 Z2820 87),(R (R (R Z4543 u60 60) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5065 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1179 87),(R Z6700 u64 64),(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u43 Z2214 43),Z3263⟩,⟨⟨(R u87 Z329 87),(R (R (R Z5729 u60 60) u93 93) u124 124),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u91 Z1397 91),(R Z7677 u64 64),(R u91 Z1397 91),(R u91 Z1397 91)⟩,(R u109 Z2356 109),Z3560⟩,⟨⟨(R u107 Z545 107),Z6020,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u107 Z1815 107),(R u113 Z2616 113),Z3817⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6340,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2051,Z2856,(R (R Z4682 u60 60) u124 124)⟩⟩,⟨⟨⟨Z172,(R (R (R Z5175 u60 60) u78 78) u124 124),Z172,Z172⟩,⟨(R u87 Z1196 87),(R Z6828 u64 64),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u107 Z2239 107),Z3353⟩,⟨⟨Z356,(R (R Z5777 u96 96) u126 126),Z356,Z356⟩,(R u91 Z1447 91),(R (R Z2460 u16 16) u64 64),Z3632⟩,⟨⟨Z596,Z6076,Z596,Z596⟩,Z1879,Z2681,Z3876⟩,⟨⟨(R (R Z962 u23 23) u27 27),Z6424,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,Z2067,Z2888,(R (R Z4728 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4891 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1037,Z6504,Z1037,Z1037⟩,Z2093,(R u107 Z3037 107)⟩,⟨⟨(R u1 Z201 1),(R (R Z5300 u60 60) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1243 86),(R Z7297 u16 16),(R u86 Z1243 86),(R u86 Z1243 86)⟩,(R u45 Z2310 45),Z3462⟩,⟨⟨Z402,(R (R Z5847 u60 60) u124 124),Z402,Z402⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R u113 Z2513 113),Z3707⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z6176,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1956,(R u86 Z2779 86),(R (R (R Z4180 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5026 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 (R u86 Z1132 86) 94),(R Z6628 u64 64),(R u94 (R u86 Z1132 86) 94),(R u94 (R u86 Z1132 86) 94)⟩,Z2176,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u86 Z285 86),(R (R Z5405 u60 60) u124 124),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u94 (R u90 Z1345 90) 94),(R (R Z7387 u16 16) u64 64),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,(R u109 Z2328 109),Z3519⟩,⟨⟨(R u90 Z495 90),Z5960,(R u90 Z495 90),(R u90 Z495 90)⟩,Z1775,(R u113 Z2556 113),Z3763⟩,⟨⟨Z810,(R (R Z6289 u16 16) u64 64),Z810,Z810⟩,Z2018,Z2827,(R (R (R Z4577 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨Z147,(R (R Z5078 u78 78) u96 96),Z147,Z147⟩,⟨(R u87 Z1183 87),Z6742,(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u43 Z2221 43),(R (R Z3314 u96 96) u126 126)⟩,⟨⟨Z333,(R Z5746 u93 93),Z333,Z333⟩,⟨(R u91 Z1408 91),Z7805,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u45 (R u43 Z2393 43) 45),Z3589⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z6036,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,Z1833,Z2640,Z3828⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z6356,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,Z2055,(R Z2866 u64 64),(R (R Z4698 u60 60) u124 124)⟩⟩,⟨⟨⟨Z178,(R (R (R (R Z5190 u60 60) u78 78) u124 124) u126 126),Z178,Z178⟩,⟨Z1201,Z6857,Z1201,Z1201⟩,(R u43 Z2243 43),Z3388⟩,⟨⟨Z369,(R (R (R Z5783 u60 60) u96 96) u124 124),Z369,Z369⟩,(R Z1490 u30 30),Z2480,Z3654⟩,⟨⟨Z609,Z6085,Z609,Z609⟩,Z1888,(R u49 Z2693 49),Z3880⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z6444,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,Z2077,Z2892,(R Z4752 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4791,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1000,Z6464,Z1000,Z1000⟩,Z2082,Z2942⟩,⟨⟨Z185,(R Z5260 u93 93),Z185,Z185⟩,⟨(R (R Z1223 u22 22) u23 23),Z6870,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,(R u43 Z2251 43),Z3415⟩,⟨⟨Z380,(R (R Z5811 u60 60) u124 124),Z380,Z380⟩,Z1576,Z2485,Z3668⟩,⟨⟨Z616,(R Z6108 u16 16),Z616,Z616⟩,Z1913,Z2734,Z3886⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1064 u22 22) u23 23),Z6544,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,Z2099,Z3105⟩,⟨⟨(R u65 Z231 65),(R (R Z5363 u93 93) u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1279 u26 26),(R Z7335 u16 16),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u109 Z2316 109),Z3488⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5860 u60 60) u124 124) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u113 (R u65 Z1720 65) 113),(R u49 Z2527 49),Z3733⟩,⟨⟨(R Z747 u16 16),Z6204,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1967,Z2793,(R (R Z4244 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5048 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u94 (R u86 Z1139 86) 94),Z6648,(R u94 (R u86 Z1139 86) 94),(R u94 (R u86 Z1139 86) 94)⟩,Z2203,(R Z3236 u64 64)⟩,⟨⟨Z300,(R (R Z5709 u93 93) u96 96),Z300,Z300⟩,⟨(R u94 (R u90 Z1352 90) 94),Z7448,(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,(R u45 Z2333 45),Z3545⟩,⟨⟨(R Z507 u78 78),Z5984,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1780,(R u49 Z2579 49),Z3773⟩,⟨⟨(R (R Z827 u78 78) u96 96),Z6308,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,Z2043,Z2834,(R (R Z4612 u60 60) u124 124)⟩⟩,⟨⟨⟨Z159,(R (R (R (R Z5145 u60 60) u78 78) u93 93) u124 124),Z159,Z159⟩,⟨(R u87 Z1189 87),Z6785,(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u107 Z2228 107),Z3319⟩,⟨⟨(R u87 Z342 87),(R (R (R Z5758 u60 60) u96 96) u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,Z1413,(R u109 (R u107 Z2420 107) 109),Z3614⟩,⟨⟨Z573,Z6052,Z573,Z573⟩,Z1863,Z2670,Z3854⟩,⟨⟨(R u90 (R u86 Z920 86) 90),Z6384,(R u90 (R u86 Z920 86) 90),(R u90 (R u86 Z920 86) 90)⟩,Z2060,Z2875,(R (R (R Z4721 u60 60) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4798,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1004,Z6472,Z1004,Z1004⟩,Z2086,(R (R Z2968 u26 26) u60 60)⟩,⟨⟨Z190,(R (R (R Z5265 u60 60) u93 93) u124 124),Z190,Z190⟩,⟨(R u87 (R u86 Z1230 86) 87),(R Z6926 u16 16),(R u87 (R u86 Z1230 86) 87),(R u87 (R u86 Z1230 86) 87)⟩,(R u107 Z2273 107),Z3451⟩,⟨⟨Z388,Z5827,Z388,Z388⟩,(R u91 (R u87 Z1615 87) 91),(R u49 Z2492 49),Z3675⟩,⟨⟨(R u45 Z628 45),Z6128,(R u45 Z628 45),(R u45 Z628 45)⟩,(R u109 Z1930 109),(R Z2757 u22 22),(R (R Z4039 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4949 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 (R u86 Z1072 86) 87),Z6560,(R u87 (R u86 Z1072 86) 87),(R u87 (R u86 Z1072 86) 87)⟩,(R u45 (R u43 Z2115 43) 45),(R u45 Z3121 45)⟩,⟨⟨Z258,(R Z5377 u96 96),Z258,Z258⟩,⟨(R u90 Z1336 90),(R Z7357 u16 16),(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R u109 Z2321 109),Z3495⟩,⟨⟨Z466,(R (R Z5867 u60 60) u124 124),Z466,Z466⟩,Z1754,(R u49 Z2531 49),Z3741⟩,⟨⟨Z758,(R Z6240 u16 16),Z758,Z758⟩,Z1992,(R Z2809 u23 23),Z4312⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5057 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1176 87),Z6676,(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u43 Z2210 43),Z3260⟩,⟨⟨Z309,(R (R (R Z5715 u93 93) u96 96) u126 126),Z309,Z309⟩,⟨(R u91 Z1391 91),(R Z7651 u64 64),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u45 Z2337 45),Z3555⟩,⟨⟨(R u43 Z521 43),Z6006,(R u43 Z521 43),(R u43 Z521 43)⟩,(R u43 Z1789 43),(R u113 Z2605 113),Z3811⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6328,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2048,Z2847,(R (R Z4662 u60 60) u124 124)⟩⟩,⟨⟨⟨Z164,(R (R Z5156 u78 78) u96 96),Z164,Z164⟩,⟨(R u87 Z1193 87),Z6812,(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u107 Z2236 107),Z3326⟩,⟨⟨Z348,(R (R (R Z5771 u60 60) u96 96) u124 124),Z348,Z348⟩,(R (R (R Z1437 u26 26) u27 27) u60 60),(R Z2457 u16 16),Z3618⟩,⟨⟨(R Z588 u16 16),Z6070,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1873,(R Z2678 u124 124),Z3873⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z6404,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,Z2064,Z2883,(R (R Z4725 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4880 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1022,Z6488,Z1022,Z1022⟩,Z2090,Z2999⟩,⟨⟨Z194,(R (R Z5282 u60 60) u124 124),Z194,Z194⟩,⟨(R u87 Z1237 87),(R Z7237 u64 64),(R u87 Z1237 87),(R u87 Z1237 87)⟩,(R u45 Z2300 45),Z3456⟩,⟨⟨Z397,(R (R Z5836 u60 60) u124 124),Z397,Z397⟩,Z1630,(R u49 Z2505 49),Z3683⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z6156,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z1949,Z2772,(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5018 u60 60) u96 96) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 (R u86 Z1129 86) 94),Z6612,(R u94 (R u86 Z1129 86) 94),(R u94 (R u86 Z1129 86) 94)⟩,(R u109 (R u107 Z2141 107) 109),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u86 Z276 86),(R (R Z5394 u60 60) u124 124),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z7377 u16 16),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,(R u109 Z2325 109),Z3501⟩,⟨⟨(R Z483 u26 26),Z5887,(R Z483 u26 26),(R Z483 u26 26)⟩,Z1770,(R u113 Z2551 113),Z3760⟩,⟨⟨Z775,(R Z6272 u16 16),Z775,Z775⟩,Z1996,Z2821,(R (R (R Z4544 u60 60) u93 93) u124 124)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5070 u60 60) u78 78) u124 124),Z139,Z139⟩,⟨(R u87 Z1180 87),Z6704,(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u43 Z2216 43),Z3298⟩,⟨⟨Z330,(R (R (R Z5735 u60 60) u93 93) u124 124),Z330,Z330⟩,⟨(R u91 Z1403 91),Z7678,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u109 Z2357 109),Z3581⟩,⟨⟨(R u107 Z547 107),(R Z6026 u64 64),(R u107 Z547 107),(R u107 Z547 107)⟩,(R u107 Z1818 107),(R u113 Z2617 113),Z3823⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6344,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2052,(R Z2861 u64 64),(R (R Z4683 u60 60) u124 124)⟩⟩,⟨⟨⟨Z173,(R (R (R Z5180 u60 60) u78 78) u124 124),Z173,Z173⟩,⟨(R u87 Z1197 87),Z6833,(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u107 Z2240 107),Z3357⟩,⟨⟨Z359,(R Z5778 u96 96),Z359,Z359⟩,(R u90 Z1453 90),Z2477,Z3637⟩,⟨⟨Z602,Z6077,Z602,Z602⟩,Z1882,(R u49 Z2682 49),Z3877⟩,⟨⟨(R u91 (R u87 Z967 87) 91),Z6428,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,Z2068,Z2889,(R Z4732 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4895 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1039,Z6508,Z1039,Z1039⟩,Z2094,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨(R u1 Z206 1),(R (R Z5304 u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1254,(R Z7299 u16 16),Z1254,Z1254⟩,(R u45 Z2311 45),Z3463⟩,⟨⟨Z403,(R (R (R Z5850 u60 60) u124 124) u126 126),Z403,Z403⟩,Z1678,(R u113 Z2516 113),Z3708⟩,⟨⟨(R Z696 u30 30),Z6180,(R Z696 u30 30),(R Z696 u30 30)⟩,Z1959,(R Z2781 u126 126),Z4192⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5033 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 (R u86 Z1135 86) 94),Z6632,(R u94 (R u86 Z1135 86) 94),(R u94 (R u86 Z1135 86) 94)⟩,Z2177,Z3211⟩,⟨⟨Z286,(R (R Z5409 u60 60) u124 124),Z286,Z286⟩,⟨(R u94 (R u90 Z1346 90) 94),(R (R Z7391 u16 16) u64 64),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,Z2329,Z3521⟩,⟨⟨(R u90 Z499 90),Z5963,(R u90 Z499 90),(R u90 Z499 90)⟩,Z1776,(R u113 Z2558 113),Z3764⟩,⟨⟨Z812,(R (R Z6292 u16 16) u64 64),Z812,Z812⟩,Z2020,(R u87 Z2828 87),(R (R (R Z4578 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨Z148,(R (R (R Z5085 u60 60) u78 78) u124 124),Z148,Z148⟩,⟨(R u87 Z1184 87),Z6758,(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u43 Z2222 43),(R (R Z3315 u96 96) u124 124)⟩,⟨⟨(R u87 Z334 87),(R (R (R Z5747 u60 60) u93 93) u124 124),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u91 Z1409 91),(R Z7816 u64 64),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u45 (R u43 Z2394 43) 45),Z3591⟩,⟨⟨(R u107 Z556 107),(R Z6037 u16 16),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1837,Z2647,Z3829⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z6360,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,Z2056,Z2868,(R (R Z4699 u60 60) u124 124)⟩⟩,⟨⟨⟨Z179,(R (R (R Z5191 u60 60) u78 78) u124 124),Z179,Z179⟩,⟨Z1218,(R Z6862 u64 64),Z1218,Z1218⟩,(R u43 Z2244 43),Z3392⟩,⟨⟨(R Z375 u16 16),(R (R (R (R Z5786 u60 60) u96 96) u124 124) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,(R Z1491 u30 30),Z2481,Z3658⟩,⟨⟨Z612,Z6088,Z612,Z612⟩,Z1890,(R u49 Z2694 49),Z3881⟩,⟨⟨Z989,(R Z6448 u64 64),Z989,Z989⟩,Z2078,(R u49 Z2898 49),(R (R (R Z4765 u60 60) u78 78) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4792,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1001,Z6466,Z1001,Z1001⟩,Z2083,Z2946⟩,⟨⟨Z186,(R Z5261 u93 93),Z186,Z186⟩,⟨(R (R Z1224 u22 22) u23 23),Z6871,(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,(R u107 Z2269 107),Z3418⟩,⟨⟨Z381,(R (R (R Z5814 u60 60) u124 124) u126 126),Z381,Z381⟩,Z1582,Z2486,Z3670⟩,⟨⟨Z617,Z6112,Z617,Z617⟩,(R u109 Z1918 109),Z2736,(R (R Z3962 u60 60) u124 124)⟩⟩,⟨⟨⟨Z35,(R Z4920 u78 78),Z35,Z35⟩,⟨(R (R Z1065 u22 22) u23 23),Z6548,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,Z2100,(R u45 Z3108 45)⟩,⟨⟨Z244,(R (R (R Z5370 u60 60) u93 93) u124 124),Z244,Z244⟩,⟨(R u91 (R u90 Z1283 90) 91),(R Z7338 u16 16),(R u91 (R u90 Z1283 90) 91),(R u91 (R u90 Z1283 90) 91)⟩,(R u109 Z2317 109),Z3489⟩,⟨⟨Z455,(R (R Z5861 u60 60) u124 124),Z455,Z455⟩,(R u113 (R u65 Z1723 65) 113),(R u49 Z2528 49),Z3735⟩,⟨⟨(R Z748 u16 16),Z6208,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1988,Z2795,Z4284⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5051 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 (R u86 Z1141 86) 94),Z6656,(R u94 (R u86 Z1141 86) 94),(R u94 (R u86 Z1141 86) 94)⟩,Z2204,Z3237⟩,⟨⟨Z304,(R (R Z5711 u93 93) u96 96),Z304,Z304⟩,⟨(R u90 Z1353 90),(R Z7452 u64 64),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u45 Z2334 45),Z3546⟩,⟨⟨Z512,Z5988,Z512,Z512⟩,Z1781,(R u49 Z2588 49),Z3774⟩,⟨⟨(R (R Z829 u78 78) u96 96),Z6312,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,Z2044,Z2840,Z4626⟩⟩,⟨⟨⟨Z160,(R (R Z5151 u78 78) u96 96),Z160,Z160⟩,⟨(R u87 Z1190 87),Z6787,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u107 Z2229 107),Z3321⟩,⟨⟨(R u87 Z343 87),(R (R (R Z5765 u60 60) u96 96) u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,Z1430,(R u109 (R u107 Z2421 107) 109),Z3615⟩,⟨⟨Z579,Z6056,Z579,Z579⟩,Z1866,Z2673,Z3861⟩,⟨⟨(R u90 (R u86 Z926 86) 90),Z6388,(R u90 (R u86 Z926 86) 90),(R u90 (R u86 Z926 86) 90)⟩,Z2061,Z2877,(R (R (R Z4722 u60 60) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4856 u60 60) u93 93) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1006,Z6476,Z1006,Z1006⟩,Z2087,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨Z191,(R Z5269 u96 96),Z191,Z191⟩,⟨(R u87 (R u86 Z1231 86) 87),(R Z7015 u64 64),(R u87 (R u86 Z1231 86) 87),(R u87 (R u86 Z1231 86) 87)⟩,(R u107 Z2275 107),Z3452⟩,⟨⟨Z390,(R (R Z5829 u60 60) u124 124),Z390,Z390⟩,(R u91 (R u87 Z1616 87) 91),(R u49 Z2495 49),Z3677⟩,⟨⟨(R u45 Z634 45),Z6132,(R u45 Z634 45),(R u45 Z634 45)⟩,(R u109 Z1931 109),Z2763,(R (R Z4040 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4951,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 (R u86 Z1123 86) 94),Z6564,(R u94 (R u86 Z1123 86) 94),(R u94 (R u86 Z1123 86) 94)⟩,(R u109 (R u107 Z2129 107) 109),(R u109 Z3143 109)⟩,⟨⟨Z262,(R (R (R Z5379 u60 60) u96 96) u124 124),Z262,Z262⟩,⟨(R u90 Z1337 90),(R (R Z7361 u16 16) u64 64),(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u109 Z2322 109),Z3496⟩,⟨⟨Z470,(R (R (R Z5869 u60 60) u124 124) u126 126),Z470,Z470⟩,Z1756,(R u49 Z2532 49),Z3756⟩,⟨⟨Z772,(R Z6244 u16 16),Z772,Z772⟩,Z1993,Z2816,(R (R (R Z4541 u60 60) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5062 u78 78) u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1177 87),Z6692,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u43 Z2212 43),Z3261⟩,⟨⟨(R Z323 u23 23),(R (R Z5716 u93 93) u96 96),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u91 Z1394 91),Z7661,(R u91 Z1394 91),(R u91 Z1394 91)⟩,(R u45 Z2338 45),Z3557⟩,⟨⟨(R u43 Z525 43),Z6008,(R u43 Z525 43),(R u43 Z525 43)⟩,(R u43 Z1792 43),(R u113 Z2613 113),Z3813⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6332,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2049,Z2850,(R (R Z4664 u60 60) u124 124)⟩⟩,⟨⟨⟨Z165,(R (R (R Z5162 u60 60) u78 78) u124 124),Z165,Z165⟩,⟨(R u87 Z1194 87),Z6821,(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u107 Z2237 107),Z3327⟩,⟨⟨Z353,(R Z5775 u96 96),Z353,Z353⟩,(R u91 (R u90 Z1441 90) 91),(R (R Z2458 u16 16) u64 64),Z3619⟩,⟨⟨(R Z590 u16 16),Z6072,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1876,(R Z2679 u124 124),Z3874⟩,⟨⟨(R Z959 u23 23),Z6412,(R Z959 u23 23),(R Z959 u23 23)⟩,Z2065,Z2884,(R (R Z4726 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1024,(R Z6492 u64 64),Z1024,Z1024⟩,Z2091,(R u43 Z3011 43)⟩,⟨⟨(R u1 Z195 1),(R (R Z5289 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u86 Z1239 86),(R Z7271 u64 64),(R u86 Z1239 86),(R u86 Z1239 86)⟩,(R u45 Z2301 45),Z3458⟩,⟨⟨Z399,(R (R Z5840 u60 60) u124 124),Z399,Z399⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u113 Z2506 113),Z3684⟩,⟨⟨(R Z693 u16 16),(R Z6168 u64 64),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1953,(R u86 Z2773 86),(R (R Z4112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5019 u96 96) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 (R u86 Z1130 86) 94),Z6616,(R u94 (R u86 Z1130 86) 94),(R u94 (R u86 Z1130 86) 94)⟩,Z2155,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z277,Z5398,Z277,Z277⟩,⟨(R u90 Z1342 90),(R Z7378 u16 16),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u109 Z2326 109),Z3503⟩,⟨⟨(R u90 Z488 90),Z5953,(R u90 Z488 90),(R u90 Z488 90)⟩,Z1771,(R u113 Z2553 113),Z3761⟩,⟨⟨Z776,(R Z6280 u16 16),Z776,Z776⟩,Z2006,(R u87 Z2822 87),(R Z4566 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5072 u78 78),Z141,Z141⟩,⟨(R u87 Z1181 87),(R Z6708 u64 64),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u43 Z2217 43),(R (R (R Z3312 u96 96) u124 124) u126 126)⟩,⟨⟨Z331,(R (R (R Z5740 u60 60) u93 93) u124 124),Z331,Z331⟩,⟨(R u91 Z1404 91),(R Z7747 u64 64),(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u109 Z2360 109),Z3582⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z6028 u64 64),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,(R u107 Z1827 107),Z2628,Z3825⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6348 u64 64),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2053,(R Z2864 u64 64),(R (R Z4684 u60 60) u124 124)⟩⟩,⟨⟨⟨Z175,(R (R (R Z5184 u60 60) u78 78) u124 124),Z175,Z175⟩,⟨(R u87 Z1198 87),Z6842,(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u107 Z2241 107),Z3372⟩,⟨⟨Z363,(R (R (R Z5780 u60 60) u96 96) u124 124),Z363,Z363⟩,Z1477,Z2478,Z3652⟩,⟨⟨Z603,Z6080,Z603,Z603⟩,Z1884,(R u49 Z2687 49),Z3878⟩,⟨⟨(R u91 Z970 91),Z6436,(R u91 Z970 91),(R u91 Z970 91)⟩,Z2069,Z2890,Z4735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4898 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1041,Z6520,Z1041,Z1041⟩,Z2095,(R u107 Z3042 107)⟩,⟨⟨(R u1 Z213 1),(R (R Z5307 u60 60) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1275 u26 26) u27 27),(R Z7302 u16 16),(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,(R u45 Z2312 45),Z3464⟩,⟨⟨Z404,(R (R Z5851 u60 60) u124 124),Z404,Z404⟩,(R u49 (R u1 Z1688 1) 49),(R u113 Z2521 113),Z3710⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z6184,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z1962,Z2787,(R (R Z4241 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5039 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 (R u86 Z1136 86) 94),Z6636,(R u94 (R u86 Z1136 86) 94),(R u94 (R u86 Z1136 86) 94)⟩,Z2178,(R Z3232 u64 64)⟩,⟨⟨(R u86 Z289 86),(R (R Z5412 u60 60) u124 124),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u90 Z1349 90),(R (R Z7397 u16 16) u64 64),(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u45 Z2330 45),Z3522⟩,⟨⟨Z500,(R Z5968 u16 16),Z500,Z500⟩,Z1777,Z2574,Z3765⟩,⟨⟨Z821,Z6296,Z821,Z821⟩,Z2021,Z2830,(R (R (R Z4579 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨Z152,(R (R Z5086 u78 78) u126 126),Z152,Z152⟩,⟨(R u87 Z1185 87),(R Z6767 u16 16),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u43 Z2223 43),(R (R (R Z3316 u96 96) u124 124) u126 126)⟩,⟨⟨Z335,(R (R (R (R Z5750 u60 60) u93 93) u124 124) u126 126),Z335,Z335⟩,⟨(R u91 Z1410 91),(R Z7822 u64 64),(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u45 (R u43 Z2395 43) 45),Z3595⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z6040 u16 16),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,Z1858,Z2651,Z3830⟩,⟨⟨(R Z906 u22 22),Z6364,(R Z906 u22 22),(R Z906 u22 22)⟩,Z2057,Z2869,(R (R Z4700 u60 60) u124 124)⟩⟩,⟨⟨⟨Z181,(R Z5198 u96 96),Z181,Z181⟩,⟨Z1219,Z6863,Z1219,Z1219⟩,(R u43 Z2246 43),Z3393⟩,⟨⟨(R Z377 u16 16),(R (R (R Z5787 u60 60) u96 96) u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1492,Z2482,Z3661⟩,⟨⟨Z613,Z6092,Z613,Z613⟩,(R u45 Z1892 45),(R u49 Z2700 49),Z3882⟩,⟨⟨Z990,Z6452,Z990,Z990⟩,Z2079,(R u49 Z2902 49),Z4776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1002,Z6468,Z1002,Z1002⟩,Z2084,Z2952⟩,⟨⟨Z188,(R Z5262 u93 93),Z188,Z188⟩,⟨(R (R Z1225 u22 22) u23 23),Z6872,(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,(R u107 Z2270 107),Z3433⟩,⟨⟨Z384,(R (R Z5815 u60 60) u124 124),Z384,Z384⟩,Z1588,(R u49 Z2490 49),Z3671⟩,⟨⟨Z618,Z6120,Z618,Z618⟩,(R u109 Z1924 109),Z2748,(R (R Z4037 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4927 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1068 u23 23),Z6552,(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u45 (R u43 Z2103 43) 45),(R u45 Z3113 45)⟩,⟨⟨Z247,(R (R Z5371 u93 93) u126 126),Z247,Z247⟩,⟨(R u91 (R u90 Z1284 90) 91),(R (R Z7342 u16 16) u64 64),(R u91 (R u90 Z1284 90) 91),(R u91 (R u90 Z1284 90) 91)⟩,(R u109 Z2319 109),Z3491⟩,⟨⟨Z459,(R (R Z5863 u60 60) u124 124),Z459,Z459⟩,Z1731,(R u49 Z2529 49),Z3738⟩,⟨⟨(R Z749 u16 16),Z6220,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1990,Z2801,Z4296⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5054 u60 60) u124 124) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1144 86),Z6657,(R u86 Z1144 86),(R u86 Z1144 86)⟩,Z2205,Z3239⟩,⟨⟨Z305,(R (R Z5712 u93 93) u96 96),Z305,Z305⟩,⟨(R u90 Z1357 90),(R Z7478 u64 64),(R u90 Z1357 90),(R u90 Z1357 90)⟩,(R u45 Z2335 45),Z3547⟩,⟨⟨(R u43 Z516 43),Z5992,(R u43 Z516 43),(R u43 Z516 43)⟩,Z1782,(R u113 Z2602 113),Z3800⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6320,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2046,Z2841,Z4628⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z5154 u60 60) u78 78) u96 96) u124 124),Z161,Z161⟩,⟨(R u87 Z1191 87),(R Z6792 u64 64),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u107 Z2230 107),Z3322⟩,⟨⟨(R u87 Z345 87),(R (R Z5766 u96 96) u126 126),(R u87 Z345 87),(R u87 Z345 87)⟩,(R (R Z1434 u26 26) u27 27),Z2435,Z3616⟩,⟨⟨(R Z586 u16 16),Z6060,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1867,(R Z2675 u124 124),Z3866⟩,⟨⟨(R u90 (R u86 Z927 86) 90),Z6396,(R u90 (R u86 Z927 86) 90),(R u90 (R u86 Z927 86) 90)⟩,Z2062,Z2878,(R (R (R Z4723 u60 60) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4858 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1007,Z6480,Z1007,Z1007⟩,Z2088,(R u90 Z2982 90)⟩,⟨⟨Z192,(R Z5271 u96 96),Z192,Z192⟩,⟨(R u87 Z1233 87),(R (R Z7187 u16 16) u64 64),(R u87 Z1233 87),(R u87 Z1233 87)⟩,(R u107 Z2277 107),Z3454⟩,⟨⟨Z394,(R (R Z5832 u60 60) u124 124),Z394,Z394⟩,(R u91 Z1617 91),(R u49 Z2496 49),Z3680⟩,⟨⟨(R u109 Z657 109),Z6148,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1943,(R u86 Z2764 86),(R (R Z4109 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5002 u93 93) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1125 86),(R Z6568 u64 64),(R u86 Z1125 86),(R u86 Z1125 86)⟩,(R u109 (R u107 Z2139 107) 109),(R u109 Z3145 109)⟩,⟨⟨(R Z270 u22 22),(R (R Z5380 u96 96) u126 126),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z7374 u16 16),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,(R u109 Z2323 109),Z3498⟩,⟨⟨Z472,(R (R Z5870 u60 60) u124 124),Z472,Z472⟩,Z1768,(R u113 Z2549 113),Z3758⟩,⟨⟨Z773,(R Z6248 u16 16),Z773,Z773⟩,Z1994,(R u87 Z2817 87),(R (R (R Z4542 u60 60) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5063 u78 78) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1178 87),Z6696,(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u43 Z2213 43),Z3262⟩,⟨⟨Z328,(R (R (R Z5722 u60 60) u93 93) u124 124),Z328,Z328⟩,⟨(R u91 Z1395 91),(R Z7666 u64 64),(R u91 Z1395 91),(R u91 Z1395 91)⟩,(R u45 Z2339 45),Z3559⟩,⟨⟨(R u43 Z530 43),Z6016,(R u43 Z530 43),(R u43 Z530 43)⟩,(R u43 Z1802 43),(R u113 Z2614 113),Z3816⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6336,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2050,Z2853,(R (R Z4681 u60 60) u124 124)⟩⟩,⟨⟨⟨Z167,(R (R (R Z5169 u60 60) u78 78) u124 124),Z167,Z167⟩,⟨(R u87 Z1195 87),Z6823,(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u107 Z2238 107),Z3328⟩,⟨⟨Z354,(R (R (R Z5776 u60 60) u96 96) u124 124),Z354,Z354⟩,(R u91 (R u90 Z1442 90) 91),(R (R Z2459 u16 16) u64 64),Z3620⟩,⟨⟨(R Z591 u16 16),Z6073,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1877,(R Z2680 u124 124),Z3875⟩,⟨⟨(R Z960 u27 27),Z6420,(R Z960 u27 27),(R Z960 u27 27)⟩,Z2066,Z2886,(R (R Z4727 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4886 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1036,Z6496,Z1036,Z1036⟩,Z2092,(R u43 Z3016 43)⟩,⟨⟨(R u1 Z200 1),(R (R Z5295 u60 60) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1240 86),(R Z7295 u16 16),(R u86 Z1240 86),(R u86 Z1240 86)⟩,(R u45 Z2309 45),Z3460⟩,⟨⟨Z400,(R (R Z5844 u60 60) u124 124),Z400,Z400⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u113 Z2509 113),Z3688⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z6172 u16 16),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1955,(R u86 Z2776 86),(R (R (R Z4178 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5020 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1131 86),Z6624,(R u86 Z1131 86),(R u86 Z1131 86)⟩,Z2175,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u86 Z283 86),(R (R Z5400 u60 60) u124 124),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u94 (R u90 Z1344 90) 94),(R (R Z7382 u16 16) u64 64),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,(R u109 Z2327 109),Z3517⟩,⟨⟨Z489,Z5956,Z489,Z489⟩,Z1774,(R u113 Z2554 113),Z3762⟩,⟨⟨Z808,(R Z6284 u16 16),Z808,Z808⟩,Z2017,(R u87 Z2823 87),(R Z4568 u96 96)⟩⟩,⟨⟨⟨Z146,(R (R Z5077 u78 78) u93 93),Z146,Z146⟩,⟨(R u87 Z1182 87),Z6725,(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u43 Z2218 43),(R (R (R Z3313 u96 96) u124 124) u126 126)⟩,⟨⟨(R u87 Z332 87),(R (R (R Z5744 u60 60) u93 93) u124 124),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u91 Z1407 91),(R Z7758 u64 64),(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u45 (R u43 Z2383 43) 45),Z3585⟩,⟨⟨(R u107 Z551 107),Z6032,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u107 Z1828 107),Z2634,Z3827⟩,⟨⟨Z883,Z6352,Z883,Z883⟩,Z2054,(R Z2865 u64 64),(R (R Z4697 u60 60) u124 124)⟩⟩,⟨⟨⟨Z176,(R (R (R Z5187 u60 60) u78 78) u124 124),Z176,Z176⟩,⟨(R u87 Z1199 87),(R Z6847 u64 64),(R u87 Z1199 87),(R u87 Z1199 87)⟩,Z2242,Z3378⟩,⟨⟨Z365,(R Z5782 u96 96),Z365,Z365⟩,(R Z1489 u30 30),Z2479,Z3653⟩,⟨⟨Z605,Z6084,Z605,Z605⟩,Z1885,(R u49 Z2688 49),Z3879⟩,⟨⟨(R u91 (R u87 Z979 87) 91),Z6440,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,Z2076,Z2891,(R (R Z4748 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4901 u60 60) u124 124) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,(R Z6532 u64 64),Z1042,Z1042⟩,Z2096,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5310 u60 60) u124 124) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1276 u26 26) u27 27),(R (R Z7306 u16 16) u64 64),(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,(R u109 Z2313 109),Z3465⟩,⟨⟨Z405,(R (R Z5854 u60 60) u124 124),Z405,Z405⟩,(R u49 (R u1 Z1697 1) 49),Z2522,Z3712⟩,⟨⟨Z724,Z6188,Z724,Z724⟩,Z1964,Z2789,(R (R Z4242 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5044 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1137 86),Z6640,(R u86 Z1137 86),(R u86 Z1137 86)⟩,Z2201,(R Z3234 u64 64)⟩,⟨⟨(R u86 Z292 86),(R (R (R Z5415 u60 60) u124 124) u126 126),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u94 (R u90 Z1350 90) 94),Z7429,(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,(R u45 Z2331 45),Z3524⟩,⟨⟨(R u90 Z501 90),Z5972,(R u90 Z501 90),(R u90 Z501 90)⟩,Z1778,Z2575,Z3769⟩,⟨⟨(R (R Z824 u78 78) u96 96),Z6300,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,Z2022,(R u87 Z2831 87),(R (R (R Z4580 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨Z153,(R Z5087 u78 78),Z153,Z153⟩,⟨(R u87 Z1186 87),(R Z6773 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u43 Z2224 43),Z3317⟩,⟨⟨(R u87 Z336 87),(R (R (R Z5751 u60 60) u93 93) u124 124),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u91 Z1411 91),(R Z7826 u64 64),(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u109 (R u107 Z2409 107) 109),Z3606⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z6044,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,Z1859,Z2661,Z3842⟩,⟨⟨(R Z907 u26 26),Z6376,(R Z907 u26 26),(R Z907 u26 26)⟩,Z2058,Z2871,(R (R Z4710 u60 60) u124 124)⟩⟩,⟨⟨⟨Z182,(R (R Z5205 u60 60) u124 124),Z182,Z182⟩,⟨Z1221,(R Z6868 u64 64),Z1221,Z1221⟩,(R u43 Z2247 43),Z3395⟩,⟨⟨(R Z378 u16 16),Z5797,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1572,Z2483,Z3665⟩,⟨⟨Z614,Z6096,Z614,Z614⟩,(R u45 Z1899 45),(R u113 Z2708 113),Z3884⟩,⟨⟨Z991,Z6456,Z991,Z991⟩,Z2080,(R u49 Z2908 49),(R (R Z4781 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21929 ok21929)
