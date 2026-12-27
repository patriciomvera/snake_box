import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s32075 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 6936741460621285212172) (lf 57349)) (node (lf 303139) (lf 79168729743376) (lf 303139) (lf 303139)) (node (lf 34638576115755) (lf 918839882200645660) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826975) (lf 1116998268757737530) (lf 1826975) (lf 1826975))) (node (node (lf 92919001325703) (lf 3539279) (lf 1098959680723943444) (lf 92919001325703)) (node (lf 128104447402149) (lf 1134986279256539152) (lf 128104447402149) (lf 128104447402149)) (node (lf 105565935485086) (lf 86869874786334) (lf 105565935485086) (lf 105565935485086)) (node (lf 132506789404841) (lf 1044957718224109576) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 96217938927759) (lf 878300893584719896) (lf 8781496947082539794470) (lf 96217938927759)) (node (lf 91277957943849737030778894) (lf 7822194189957278826520) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 128107132035269) (lf 9150666016837537234984) (lf 128107132035269) (lf 128107132035269)) (node (lf 1076488969238724782) (lf 1004407181648838694) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1237015) (lf 1116999922052169780) (lf 936853188714676284) (lf 1237015)) (node (lf 33538930286629) (lf 864777994168942620) (lf 33538930286629) (lf 33538930286629)) (node (lf 1080978823225868432) (lf 9150404811357684154414) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056315) (lf 936825697433911304) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597579) (lf 3457327) (lf 7010609501709550452748) (lf 1597579)) (node (lf 99517413499013) (lf 9150296708473952649232) (lf 99517413499013) (lf 99517413499013)) (node (lf 68723570860077) (lf 1080980466318344220) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990887) (lf 9150503900445091135552) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3514795) (lf 6936741473815424745508) (lf 1006739467)) (node (lf 96218878664843) (lf 8855391997673941401616) (lf 96218878664843) (lf 96218878664843)) (node (lf 4362543153) (lf 954849990877544478) (lf 4362543153) (lf 4362543153)) (node (lf 7449960491) (lf 1004407179904008204) (lf 7449960491) (lf 7449960491))) (node (node (lf 9346855575561) (lf 109964249595932) (lf 9002812842170206535722) (lf 9346855575561)) (node (lf 26941189365801) (lf 810731499703140376) (lf 26941189365801) (lf 26941189365801)) (node (lf 13893214411) (lf 7084360466799689891884) (lf 13893214411) (lf 13893214411)) (node (lf 2007157) (lf 1004410480452206634) (lf 2007157) (lf 2007157))) (node (node (lf 3825410057) (lf 138551552344122) (lf 3825410057) (lf 3825410057)) (node (lf 134702322573477) (lf 92367432777756) (lf 134702322573477) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 8855392014166615818286) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980353213) (lf 936839991085285384) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 13221568645) (lf 3227961) (lf 8781451897892126474254) (lf 13221568645)) (node (lf 127005338443943) (lf 6715389541134645952528) (lf 127005338443943) (lf 127005338443943)) (node (lf 105565801316524) (lf 756691607272882206) (lf 105565801316524) (lf 105565801316524)) (node (lf 15638241445) (lf 1135017065716875336) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957921293) (lf 3342709) (lf 114360215601188) (lf 24740957921293)) (node (lf 33538393350157) (lf 83566776254488) (lf 33538393350157) (lf 33538393350157)) (node (lf 46734412161093) (lf 774711503340535848) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175112365) (lf 1071979316391034894) (lf 16175112365) (lf 16175112365))) (node (node (lf 936828446616682632) (lf 878307491057238046) (lf 103358120001584) (lf 936828446616682632)) (node (lf 91880723694654925561987088) (lf 1134990677303050264) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832771277) (lf 94566456180780) (lf 14832771277) (lf 14832771277)) (node (lf 139104933028021) (lf 14966980656) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10671579283) (lf 1117005970372755534) (lf 10671579283) (lf 10671579283)) (node (lf 31339772698647) (lf 1080959575597105180) (lf 31339772698647) (lf 31339772698647)) (node (lf 1630359) (lf 7379562419573154644020) (lf 1630359) (lf 1630359)) (node (lf 3195139) (lf 114358336552968) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 6936723450620822208532) (lf 13355786375)) (node (lf 26940786663433) (lf 7084360451406527102992) (lf 26940786663433) (lf 26940786663433)) (node (lf 34638576148511) (lf 810734798238023710) (lf 34638576148511) (lf 34638576148511)) (node (lf 15638257863) (lf 1117024657439916144) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046280383705464964) (lf 878294295977984016) (lf 91263223595046) (lf 7527046280383705464964)) (node (lf 26941189349391) (lf 711652312464211992) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302198343) (lf 9150404808059149271080) (lf 5302198343) (lf 5302198343)) (node (lf 69826572574767) (lf 116009483042852) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801187861) (lf 810742495423397932) (lf 846774590507515954) (lf 46732801187861)) (node (lf 133602945163411) (lf 9298086838244058185752) (lf 133602945163411) (lf 133602945163411)) (node (lf 8781650092566125265038) (lf 9150666019036560490540) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880247) (lf 134154579509304) (lf 16577880247) (lf 16577880247))) (node (node (lf 8191210140077751713934) (lf 6641512492847125954576) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 31339772813337) (lf 864791188308672540) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 1116992771199549494) (lf 1810587) (lf 1810587)) (node (lf 3260685) (lf 6567707499954620760076) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155655) (lf 3162407) (lf 801717702841729036) (lf 155655)) (node (lf 1351717) (lf 1116971880478375952) (lf 1351717) (lf 1351717)) (node (lf 94905178124558541550665754) (lf 1116998268757737500) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 827459) (lf 1080980466318344250) (lf 827459) (lf 827459))) (node (node (lf 92919001325701) (lf 3473749) (lf 8560136008302017871892) (lf 92919001325701)) (node (lf 127554691580068) (lf 7822284257551779889168) (lf 127554691580068) (lf 127554691580068)) (node (lf 35738356260921) (lf 7822284265248361283614) (lf 35738356260921) (lf 35738356260921)) (node (lf 136904835899561) (lf 666609716234977292) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113810124955787) (lf 927848735823216664) (lf 801734195516145706) (lf 113810124955787)) (node (lf 105015105904783) (lf 774702707247513624) (lf 105015105904783) (lf 105015105904783)) (node (lf 128107132035209) (lf 1116985075021316136) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584210993) (lf 1071979318001647654) (lf 7584210993) (lf 7584210993))) (node (node (lf 10671562903) (lf 918841538581725238) (lf 8781532987974186729532) (lf 10671562903)) (node (lf 64325255864357) (lf 1134993975837704220) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728707) (lf 954858784151781422) (lf 1728707) (lf 1728707)) (node (lf 16980599027) (lf 6936642379230459625480) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 872488965) (lf 3309873) (lf 8781496932788888633356) (lf 872488965)) (node (lf 1026915284316102788) (lf 6420223621556246741008) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 68723839311925) (lf 1117024657037197340) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990851) (lf 927847084810944576) (lf 1990851) (lf 1990851))) (node (node (lf 5033517067) (lf 3178857) (lf 9002776810074652622884) (lf 5033517067)) (node (lf 1053937981860438154) (lf 9150666003643397701648) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12953567420) (lf 9298275992726942973982) (lf 12953567420) (lf 12953567420)) (node (lf 1925291) (lf 1071979316256817164) (lf 1925291) (lf 1925291))) (node (node (lf 26939175854089) (lf 131948911812636) (lf 1071950177184972842) (lf 26939175854089)) (node (lf 35737416622121) (lf 7822230218754297856024) (lf 35737416622121) (lf 35737416622121)) (node (lf 8634004080183119200394) (lf 810742499382820908) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 64328208916533) (lf 1044957720505810986) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 84122707067016) (lf 927848738507571264) (lf 84122707067016) (lf 84122707067016)) (node (lf 134702859460757) (lf 94561892663324) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777875) (lf 9298239972726016966702) (lf 1777875) (lf 1777875)) (node (lf 14093884496544902529086) (lf 6936741458422261956616) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 936852086116024334) (lf 11074183301)) (node (lf 127005875364007) (lf 8855211853688846254096) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564735) (lf 7084324430306089467934) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 1117004866230616140) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217805837) (lf 3219847) (lf 7231970443788607258660) (lf 42334217805837)) (node (lf 11611234469) (lf 1080947480969052184) (lf 11611234469) (lf 11611234469)) (node (lf 97926681079912863791333380) (lf 7084333443002902364200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980418765) (lf 116008409235476) (lf 16980418765) (lf 16980418765))) (node (node (lf 1204243) (lf 1080971123556745246) (lf 130849266139184) (lf 1204243)) (node (lf 91882494649641645491159056) (lf 7600923333064909127704) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14832738445) (lf 8855301941074556616748) (lf 14832738445) (lf 14832738445)) (node (lf 139104664461493) (lf 116010422566962) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 4093878293) (lf 1117009268907638868) (lf 4093878293) (lf 4093878293)) (node (lf 93694038668630720082395158) (lf 819754091852234780) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16711885013) (lf 864790092957876276) (lf 16711885013) (lf 16711885013)) (node (lf 3285391) (lf 8781496930589865377800) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 3408201) (lf 6936741465019331723284) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 9297969740255699828752) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216705567) (lf 9297969747952281223198) (lf 69823216705567) (lf 69823216705567)) (node (lf 16577781927) (lf 1004380791356112904) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 878301992559493136) (lf 1071947978161651750) (lf 1171471)) (node (lf 61026184060967) (lf 7084306412609045069848) (lf 61026184060967) (lf 61026184060967)) (node (lf 15503843527) (lf 7527136365566029725736) (lf 15503843527) (lf 15503843527)) (node (lf 69826438094895) (lf 1004407181514620964) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 83418980840616371656237060) (lf 954870334929666092) (lf 9002857882564526833714) (lf 83418980840616371656237060)) (node (lf 133052988022930) (lf 9298113859841822457880) (lf 133052988022930) (lf 133052988022930)) (node (lf 114912858316945) (lf 1116987274044571692) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121131113) (lf 122609506680892) (lf 8121131113) (lf 8121131113))) (node (node (lf 2080579601) (lf 7526956208386795044880) (lf 2080579601) (lf 2080579601)) (node (lf 31339638497305) (lf 954863182198259740) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728715) (lf 9150449851752004452406) (lf 1728715) (lf 1728715)) (node (lf 3227925) (lf 6272631652368769122316) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 882782497342357516) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 6346391609265000529936) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738222026805) (lf 1135017065582231580) (lf 35738222026805) (lf 35738222026805)) (node (lf 843843) (lf 1135043453861691450) (lf 843843) (lf 843843))) (node (node (lf 110512261243017) (lf 3473751) (lf 747687701318516772) (lf 110512261243017)) (node (lf 1400875) (lf 864770301748576272) (lf 1400875) (lf 1400875)) (node (lf 4362592313) (lf 864777998329970718) (lf 4362592313) (lf 4362592313)) (node (lf 136904835670185) (lf 1004393985764278284) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113811198828687) (lf 107212987154460) (lf 882798990016774186) (lf 113811198828687)) (node (lf 131404458746023) (lf 7084333434206809341976) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560226109437932765320) (lf 783720897055146028) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507192074449) (lf 950357389318963242) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159251) (lf 1135014320695902262) (lf 1098992670905106492) (lf 12282159251)) (node (lf 64325524299797) (lf 810740295393411100) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327135043605) (lf 8855301942174068244526) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566525) (lf 6936714436824497684488) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1409392645) (lf 3277107) (lf 6936642382528994508814) (lf 1409392645)) (node (lf 30239724216359) (lf 7527028265980833103888) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723570745373) (lf 136347898544156) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258181) (lf 954868682575216704) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 3342697) (lf 855774093315014692) (lf 13624254603)) (node (lf 26941055131685) (lf 1116971880881782800) (lf 26941055131685) (lf 26941055131685)) (node (lf 1581246) (lf 6641602578033813061672) (lf 1581246) (lf 1581246)) (node (lf 15772246187) (lf 950352989393338382) (lf 15772246187) (lf 15772246187))) (node (node (lf 3288473613) (lf 8456003612) (lf 936852087995072554) (lf 3288473613)) (node (lf 35737416605737) (lf 810731504266543128) (lf 35737416605737) (lf 35737416605737)) (node (lf 1495237412451287052) (lf 9150404810258172526636) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 112434676557187076642734132) (lf 1099000916034355242) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 118757524684936) (lf 1135014321366990912) (lf 118757524684936) (lf 118757524684936)) (node (lf 1098981675319574676) (lf 1116987273641295900) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777815) (lf 1135002772065714222) (lf 1777815) (lf 1777815)) (node (lf 1040449) (lf 74770549178376) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1105927) (lf 3522875) (lf 6272631656766815633428) (lf 1105927)) (node (lf 1035927981128999046) (lf 6641611572038928285712) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 69823350956091) (lf 774706005782396958) (lf 69823350956091) (lf 69823350956091)) (node (lf 7449944167) (lf 1117005965742243918) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017453136196747268) (lf 3359103) (lf 9002857874867945439268) (lf 81000834017453136196747268)) (node (lf 103915460010125) (lf 6198817661073102192664) (lf 103915460010125) (lf 103915460010125)) (node (lf 125908377215173) (lf 9150368779262130241576) (lf 125908377215173) (lf 125908377215173)) (node (lf 1135039063198040236) (lf 1004410478975811604) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 10403094675) (lf 878296496611885096) (lf 114361826246704) (lf 10403094675)) (node (lf 32439150206995) (lf 9298023787849274884120) (lf 32439150206995) (lf 32439150206995)) (node (lf 1504262753983479822) (lf 9150485875051465343020) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 2023543) (lf 1071979318806954034) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 1135039060579942512) (lf 1302559) (lf 1302559)) (node (lf 105015642742935) (lf 918833285130780700) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711884953) (lf 954862085505450036) (lf 16711884953) (lf 16711884953)) (node (lf 3514795) (lf 1044949471886901256) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926016521) (lf 3375437) (lf 81367618945044) (lf 40134926016521)) (node (lf 31338833158153) (lf 8855256889685120040976) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823216607263) (lf 8855256897381701435422) (lf 69823216607263) (lf 69823216607263)) (node (lf 66528037642313) (lf 950352988990685192) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863667727) (lf 1080971122617221136) (lf 846767993437749286) (lf 43433863667727)) (node (lf 34637770743847) (lf 9150341748868272947224) (lf 34637770743847) (lf 34637770743847)) (node (lf 40136939708425) (lf 9150449844055423057960) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192058031) (lf 1071979317867429924) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108257235077) (lf 107214061125678) (lf 1044938474622779448) (lf 117108257235077)) (node (lf 31339638579237) (lf 1080947481909264408) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178579145) (lf 7084360467899201519662) (lf 132505178579145) (lf 132505178579145)) (node (lf 136905775554793) (lf 122609506697278) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1946361873) (lf 9297843639466133225488) (lf 1946361873) (lf 1946361873)) (node (lf 66524279021593) (lf 100064014286876) (lf 66524279021593) (lf 66524279021593)) (node (lf 1663131) (lf 954863185017077814) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 6936714439023520940044) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3260715) (lf 9002812825677532119052) (lf 1138823)) (node (lf 99517413531813) (lf 7084261372214724771856) (lf 99517413531813) (lf 99517413531813)) (node (lf 33539064504365) (lf 1135019264605519900) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925349) (lf 9150485886046581620800) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793297612932) (lf 3391835) (lf 8560036937906308562980) (lf 7379454317793297612932)) (node (lf 58827831861259) (lf 7822338300747308433424) (lf 58827831861259) (lf 58827831861259)) (node (lf 4362575929) (lf 918821193858514974) (lf 4362575929) (lf 4362575929)) (node (lf 9150634525732254580904) (lf 122604942196748) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7600842271574581174410) (lf 107214463729692) (lf 1098971775351783466) (lf 7600842271574581174410)) (node (lf 1071961176664260774) (lf 9150368770466037219352) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1663051) (lf 9297942734051098345516) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 1004406082405629994) (lf 7852679219) (lf 7852679219))) (node (node (lf 1253401) (lf 112163272884282) (lf 1253401) (lf 1253401)) (node (lf 103915996995749) (lf 954855485616750620) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704470204565) (lf 9150485876150976970798) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980598973) (lf 747672308155727880) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 6936723447322287325198) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 9297915697060171284496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115557138605) (lf 756691602709479454) (lf 106115557138605) (lf 106115557138605)) (node (lf 6778560549) (lf 9298276011418640646208) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476885643) (lf 3195253) (lf 801730897383931940) (lf 11476885643)) (node (lf 24741897609229) (lf 774702701744455704) (lf 24741897609229) (lf 24741897609229)) (node (lf 1614019) (lf 7822194198753371848744) (lf 1614019) (lf 1614019)) (node (lf 16980467885) (lf 1004406080526581774) (lf 16980467885) (lf 16980467885))) (node (node (lf 114908697059465) (lf 878297595452440606) (lf 936856486041649194) (lf 114908697059465)) (node (lf 62126769446957) (lf 819738703521300504) (lf 62126769446957) (lf 62126769446957)) (node (lf 13758980293) (lf 954857684640153644) (lf 13758980293) (lf 13758980293)) (node (lf 139104664576213) (lf 122608163455024) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3959660571) (lf 1135017070347386952) (lf 3959660571) (lf 3959660571)) (node (lf 31339772796967) (lf 819750793317302300) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827015) (lf 1080962874132086836) (lf 1827015) (lf 1827015)) (node (lf 991345) (lf 1044909887320358920) (lf 991345) (lf 991345)))) (node (node (node (lf 79187223900077411688054791) (lf 3162431) (lf 6936714443421567451156) (lf 79187223900077411688054791)) (node (lf 31338833174565) (lf 9150368766067990708240) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356146207) (lf 7084333437505344225310) (lf 35738356146207) (lf 35738356146207)) (node (lf 7986798631) (lf 9298276022413756923988) (lf 7986798631) (lf 7986798631))) (node (node (lf 112709673787525) (lf 3473791) (lf 765703199339659302) (lf 112709673787525)) (node (lf 846771849111306380) (lf 7084261376612771282968) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7822338331541218279556) (lf 8855247895680004816936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1135039062795190444) (lf 1004396186398179364) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 1220629) (lf 900827139132686376) (lf 114362363183152) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 8855355973274968883224) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405532717199) (lf 9298086849239174463532) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986798647) (lf 122608297689144) (lf 7986798647) (lf 7986798647))) (node (node (lf 999886538786652302) (lf 138551552360572) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1107989974220161174) (lf 1116991671687872540) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1558312546783019034) (lf 9298276004821570879540) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 3293449) (lf 6051198665889813790732) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605869320014209030) (lf 3490125) (lf 801722101290909716) (lf 79791760605869320014209030)) (node (lf 57728186064937) (lf 864770297587777552) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115691307167) (lf 864777994169171998) (lf 106115691307167) (lf 106115691307167)) (node (lf 108807751456828358694338600) (lf 1004406080123928584) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113809185431691) (lf 878288798956634136) (lf 7010609516003201613862) (lf 113809185431691)) (node (lf 61026049810447) (lf 6715389545532692463640) (lf 61026049810447) (lf 61026049810447)) (node (lf 1477237857281687560) (lf 900812292907139112) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1080995317913796782) (lf 1004396186532397094) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 954862087250813074) (lf 1135014320159031342) (lf 127557308317752) (lf 954862087250813074)) (node (lf 64325524299827) (lf 756691601501437980) (lf 64325524299827) (lf 64325524299827)) (node (lf 1080978823360118984) (lf 810743598894448686) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 136905708437720) (lf 130856850686062) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 4362280977) (lf 774698303697944592) (lf 4362280977) (lf 4362280977)) (node (lf 34638710399027) (lf 136347495383068) (lf 34638710399027) (lf 34638710399027)) (node (lf 16980353237) (lf 1116992771602710582) (lf 16980353237) (lf 16980353237)) (node (lf 3473695) (lf 6936723446222775697420) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 7010528436916257636364) (lf 90117)) (node (lf 319523) (lf 864770297587531792) (lf 319523) (lf 319523)) (node (lf 67624193450027) (lf 927847081589604380) (lf 67624193450027) (lf 67624193450027)) (node (lf 843877) (lf 1135012667535654970) (lf 843877) (lf 843877))) (node (node (lf 110511187370119) (lf 3375445) (lf 7010609506107596963860) (lf 110511187370119)) (node (lf 128104447402121) (lf 79173293391888) (lf 128104447402121) (lf 128104447402121)) (node (lf 864796144030826654) (lf 7379562407478526738462) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136904835915977) (lf 1071979315988381704) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113810124972175) (lf 878301993096364056) (lf 936853187238281254) (lf 113810124972175)) (node (lf 105015105904807) (lf 8855211858086892765208) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912455598217) (lf 9298239969427482083368) (lf 114912455598217) (lf 114912455598217)) (node (lf 1974385) (lf 1004410480183771174) (lf 1974385) (lf 1974385))) (node (node (lf 3691192343) (lf 107214464335924) (lf 8781505966376422457404) (lf 3691192343)) (node (lf 33538930286613) (lf 954849988058529820) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 9297978763947629002798) (lf 1728595) (lf 1728595)) (node (lf 8523849851) (lf 6936615357632695353352) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1597587) (lf 3178801) (lf 7231970430594467725324) (lf 1597587)) (node (lf 125906229502117) (lf 9297870661063897497616) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570860061) (lf 1117009263874179100) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 9298077853035035983936) (lf 1892547) (lf 1892547))) (node (node (lf 2885787659) (lf 3162467) (lf 7010528450110397169700) (lf 2885787659)) (node (lf 129204361715851) (lf 9150539902853831098384) (lf 129204361715851) (lf 129204361715851)) (node (lf 4362543153) (lf 9150666011339979096094) (lf 4362543153) (lf 4362543153)) (node (lf 1958123) (lf 1004410478438940684) (lf 1958123) (lf 1958123))) (node (node (lf 1140973581) (lf 112163272884252) (lf 846770192461004842) (lf 1140973581)) (node (lf 35737416622125) (lf 7084360455804573614104) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758980235) (lf 8855247897879028072492) (lf 13758980235) (lf 13758980235)) (node (lf 64329148440629) (lf 116012436766762) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10330428896601853558792) (lf 13087260730) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 134702322573461) (lf 783720896249823260) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 9150539919346505515054) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1139548161054572732) (lf 8560036922513145774088) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10000375941) (lf 3277113) (lf 1071934784022183950) (lf 10000375941)) (node (lf 100616656707719) (lf 774698304637599760) (lf 100616656707719) (lf 100616656707719)) (node (lf 138551351550132) (lf 6420241643651337650206) (lf 138551351550132) (lf 138551351550132)) (node (lf 2007269) (lf 9150666036628746534988) (lf 2007269) (lf 2007269))) (node (node (lf 42333143965709) (lf 3252619) (lf 1044925280483213348) (lf 42333143965709)) (node (lf 33538124849165) (lf 864774695634042904) (lf 33538124849165) (lf 33538124849165)) (node (lf 55530505183301) (lf 6641611585233067819048) (lf 55530505183301) (lf 55530505183301)) (node (lf 16980517069) (lf 1004392886789505044) (lf 16980517069) (lf 16980517069))) (node (node (lf 114358941237388) (lf 900827138461597726) (lf 104457765847088) (lf 114358941237388)) (node (lf 91882494649641645491191848) (lf 83571339903000) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14027432077) (lf 7379562415175108132908) (lf 14027432077) (lf 14027432077)) (node (lf 136905641205973) (lf 127558314950704) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10671579275) (lf 1135020368882270286) (lf 10671579275) (lf 10671579275)) (node (lf 65424767508519) (lf 1116988373152940060) (lf 65424767508519) (lf 65424767508519)) (node (lf 2023575) (lf 8855301945472603127860) (lf 2023575) (lf 2023575)) (node (lf 3219847) (lf 1044909887320424456) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 765693303735009300) (lf 11208351879)) (node (lf 57727649128487) (lf 7822230214356251344912) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216705591) (lf 7084360459103108497438) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638257831) (lf 1135039055949430896) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891648401546) (lf 878296495001272336) (lf 846767993437683750) (lf 918828891648401546)) (node (lf 61026184060971) (lf 6346436649659320827928) (lf 61026184060971) (lf 61026184060971)) (node (lf 13893181639) (lf 819747499614322728) (lf 13893181639) (lf 13893181639)) (node (lf 62129856700463) (lf 122606552809508) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 83417800140907063963435012) (lf 878300894926897196) (lf 114361155125298) (lf 83417800140907063963435012)) (node (lf 100067639189650) (lf 927825094578389016) (lf 100067639189650) (lf 100067639189650)) (node (lf 8781650092016033906830) (lf 9298239971626505338924) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781943) (lf 134155384815672) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080612377) (lf 6715299469142098378768) (lf 2080612377) (lf 2080612377)) (node (lf 66524279136309) (lf 900819985864507420) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827019) (lf 100064014319670) (lf 1827019) (lf 1827019)) (node (lf 3293453) (lf 666609714423037964) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 76969572433932) (lf 155659)) (node (lf 29140078370853) (lf 1134986279256293392) (lf 29140078370853) (lf 29140078370853)) (node (lf 94905178124558541550600218) (lf 1135012667535654940) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 827427) (lf 116556688949306) (lf 827427) (lf 827427))) (node (node (lf 92919001391241) (lf 3490133) (lf 9002857866071852417044) (lf 92919001391241)) (node (lf 1044928033423917192) (lf 8855301925681393827856) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 35738356260913) (lf 8855301933377975222302) (lf 35738356260913) (lf 35738356260913)) (node (lf 136905372803273) (lf 950340894631034892) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113811198697611) (lf 1080971123154092056) (lf 93462246850602) (lf 113811198697611)) (node (lf 131404458746027) (lf 6641611576436974796824) (lf 131404458746027) (lf 131404458746027)) (node (lf 128107668906121) (lf 1134999473530830888) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584161841) (lf 1099000915765919782) (lf 7584161841) (lf 7584161841))) (node (node (lf 10268893319) (lf 954870335600754742) (lf 9002893916859104002108) (lf 10268893319)) (node (lf 64325255864341) (lf 86869874556956) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990867) (lf 1116988373153038382) (lf 1990867) (lf 1990867)) (node (lf 16980599019) (lf 936830095480487944) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1409359877) (lf 3162419) (lf 9002857861673805905932) (lf 1409359877)) (node (lf 1026919682362613892) (lf 6715371526736136437776) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 68723839311901) (lf 1135039055815114780) (lf 68723839311901) (lf 68723839311901)) (node (lf 1089999768121016514) (lf 8855392024062220468288) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 9597722763) (lf 3211625) (lf 801730896981262372) (lf 9597722763)) (node (lf 128654404575370) (lf 9298239956233342550032) (lf 128654404575370) (lf 128654404575370)) (node (lf 12953567420) (lf 1116979577463177246) (lf 12953567420) (lf 12953567420)) (node (lf 16846282987) (lf 1099000914021089292) (lf 16846282987) (lf 16846282987))) (node (node (lf 3288473615) (lf 131954482479132) (lf 1098971775351849002) (lf 3288473615)) (node (lf 26941189333009) (lf 8855247886883911794712) (lf 26941189333009) (lf 26941189333009)) (node (lf 1679437) (lf 7084369473998944649260) (lf 1679437) (lf 1679437)) (node (lf 112434676557187077582389300) (lf 1071972721200316458) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 972861642219094152) (lf 954870336271843392) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 134702322458773) (lf 864785690750451740) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827033) (lf 1080959576537169966) (lf 1827033) (lf 1827033)) (node (lf 1040509) (lf 7010528434717234380808) (lf 1040509) (lf 1040509)))) (node (node (node (lf 13221666949) (lf 3440955) (lf 8560136005003482988558) (lf 13221666949)) (node (lf 819750800968704134) (lf 9150359758868735950864) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 35738356244535) (lf 8855211861385427648542) (lf 35738356244535) (lf 35738356244535)) (node (lf 16443547813) (lf 1135019264740130892) (lf 16443547813) (lf 16443547813))) (node (node (lf 80999653353768227677749252) (lf 3375485) (lf 936852087592419364) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 1116976278524887064) (lf 103915460059277) (lf 103915460059277)) (node (lf 97926681115941660810297348) (lf 7379481348182792060968) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980418733) (lf 122605479002132) (lf 16980418733) (lf 16980418733))) (node (node (lf 3422724115) (lf 1116999920575774750) (lf 134148203675696) (lf 3422724115)) (node (lf 91882494649641645356941328) (lf 7822284261949826400280) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8117504253868195217548) (lf 9150449846254446313516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104664330421) (lf 122607492333618) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 4093878285) (lf 1135023667417153620) (lf 4093878285) (lf 4093878285)) (node (lf 93696104730989123407855654) (lf 98959939239964) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368537) (lf 9150512901047276126260) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 936853185225015304) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3424585) (lf 936842190913880084) (lf 1122313)) (node (lf 31339370061861) (lf 810727106220032016) (lf 31339370061861) (lf 31339370061861)) (node (lf 34638307647519) (lf 810734802801426462) (lf 34638307647519) (lf 34638307647519)) (node (lf 15503777959) (lf 1004384089891045384) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789811215) (lf 107212047859728) (lf 801731996895559718) (lf 43432789811215)) (node (lf 34637904994319) (lf 7379454317788934766616) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893165191) (lf 7600923341861002149928) (lf 13893165191) (lf 13893165191)) (node (lf 132507192090831) (lf 1004410480049553444) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 99516071190675) (lf 1116999921515298860) (lf 855787287454646328) (lf 99516071190675)) (node (lf 133053122240658) (lf 954846692342661144) (lf 133053122240658) (lf 133053122240658)) (node (lf 132505178595529) (lf 1135001672554086444) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121131065) (lf 1044957721713770556) (lf 8121131065) (lf 8121131065))) (node (node (lf 253977) (lf 7822104113566684741648) (lf 253977) (lf 253977)) (node (lf 66524279119913) (lf 1080963973643681820) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056403) (lf 9298023804341949300790) (lf 2056403) (lf 2056403)) (node (lf 3277077) (lf 738667307924226060) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 1044912086343614476) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 6641539514444890226704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222026797) (lf 109959619084316) (lf 35738222026797) (lf 35738222026797)) (node (lf 942187) (lf 136347898544186) (lf 942187) (lf 942187))) (node (node (lf 6198790635083801870468) (lf 3490135) (lf 747687701855387684) (lf 6198790635083801870468)) (node (lf 32438747504683) (lf 7822320286348798918672) (lf 32438747504683) (lf 32438747504683)) (node (lf 4362592305) (lf 8855355976573503766558) (lf 4362592305) (lf 4362592305)) (node (lf 9150666052579048063176) (lf 950352989259120652) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 6420178585566483398790) (lf 107213658325020) (lf 114360618188842) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 7527055291976643887128) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262138234951729288) (lf 7084333445201925619756) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145169) (lf 116009885696042) (lf 16175145169) (lf 16175145169))) (node (node (lf 10671546503) (lf 107214598553654) (lf 8781695117560772362300) (lf 10671546503)) (node (lf 64324987297813) (lf 819747494782369820) (lf 64324987297813) (lf 64324987297813)) (node (lf 1531287650685304900) (lf 9150449847353957941294) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1711436586065756220) (lf 936838891573641224) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 738668407435853838) (lf 2483134469)) (node (lf 56628540137479) (lf 7822176171160722800656) (lf 56628540137479) (lf 56628540137479)) (node (lf 95507501207548606221221916) (lf 138546921832476) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7047258149) (lf 9150666030031676768320) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403045515) (lf 3285391) (lf 114360215535652) (lf 10403045515)) (node (lf 33538393350187) (lf 1134986279391297552) (lf 33538393350187) (lf 33538393350187)) (node (lf 1581244) (lf 6715389554328785485864) (lf 1581244) (lf 1581244)) (node (lf 16980517099) (lf 1004396184921784334) (lf 16980517099) (lf 16980517099))) (node (node (lf 3288473609) (lf 8456265756) (lf 8560136020396645777450) (lf 3288473609)) (node (lf 26941055115281) (lf 7084369463003828371480) (lf 26941055115281) (lf 26941055115281)) (node (lf 182524098199564) (lf 9297978762848117375020) (lf 182524098199564) (lf 182524098199564)) (node (lf 139104933028083) (lf 122607492284464) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118757524668552) (lf 107215269642304) (lf 118757524668552) (lf 118757524668552)) (node (lf 1098981675319459988) (lf 1135001672419213340) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728711) (lf 9150404814656219037748) (lf 1728711) (lf 1728711)) (node (lf 1024121) (lf 846751500763267080) (lf 1024121) (lf 1024121)))) (node (node (node (lf 1006706695) (lf 3178813) (lf 738671705970737172) (lf 1006706695)) (node (lf 1035927981531652230) (lf 7084333429808762830864) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 35738356211759) (lf 6641611579735509680158) (lf 35738356211759) (lf 35738356211759)) (node (lf 7047274535) (lf 9150666041026793046100) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743115) (lf 3383707) (lf 9002893903664964468772) (lf 95117487743115)) (node (lf 12684992677) (lf 6346391613663047041048) (lf 12684992677) (lf 12684992677)) (node (lf 117111478853765) (lf 9297942731852075089960) (lf 117111478853765) (lf 117111478853765)) (node (lf 1080992568731861164) (lf 1044957719029415956) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 12013707411) (lf 878297596123529256) (lf 1044938474622779440) (lf 12013707411)) (node (lf 32439284424723) (lf 864774699795087384) (lf 32439284424723) (lf 32439284424723)) (node (lf 1504262753983447054) (lf 9298059827641410191404) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 8121147447) (lf 1098994319501459506) (lf 8121147447) (lf 8121147447))) (node (node (lf 10551816850382935736334) (lf 131954482593904) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 135802505322663) (lf 927840484519739420) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117012018828214424) (lf 9150666023434607001652) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3522823) (lf 1071971069651173384) (lf 3522823) (lf 3522823)))) (node (node (node (lf 40134926082057) (lf 3391821) (lf 846758097833033748) (lf 40134926082057)) (node (lf 57728185999397) (lf 9150404794865009737744) (lf 57728185999397) (lf 57728185999397)) (node (lf 96111964126363120197550110) (lf 9150404802561591132190) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66527500509225) (lf 1004396184519131144) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81604190059559036492267526) (lf 1135014318145765392) (lf 114360349818918) (lf 81604190059559036492267526)) (node (lf 25841409253391) (lf 9297915701458217795608) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259970569) (lf 9298023796645367906344) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507191861423) (lf 1098994318561935396) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 117110136316053) (lf 878307492130979886) (lf 1071960072789655608) (lf 117110136316053)) (node (lf 31339638579221) (lf 9298275989428408090648) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912724066449) (lf 7822230230848925761582) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905641238745) (lf 1044957721847988286) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 237593) (lf 684626316653428752) (lf 237593) (lf 237593)) (node (lf 94298575369917379513745432) (lf 105557411708956) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2056347) (lf 9150666024534118629430) (lf 2056347) (lf 2056347)) (node (lf 3473693) (lf 7010501415318493364236) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 846753699786588172) (lf 1204359)) (node (lf 95119098552453) (lf 7526983229984559317008) (lf 95119098552453) (lf 95119098552453)) (node (lf 33539064504349) (lf 112158642372636) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990885) (lf 9298059838636526469184) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793767399558) (lf 3490139) (lf 765702099828031524) (lf 7379454317793767399558)) (node (lf 90067113590792198824411146) (lf 9150503874056812068880) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4362575921) (lf 9150512888952648220702) (lf 4362575921) (lf 4362575921)) (node (lf 9150666052579047833768) (lf 950362884863918092) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7600842271574581174406) (lf 107214597963804) (lf 801734195918815274) (lf 7600842271574581174406)) (node (lf 1071952929991475342) (lf 9297942723055982067736) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5302231115) (lf 783720901618548780) (lf 5302231115) (lf 5302231115)) (node (lf 16443662515) (lf 950363986388828202) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677893641) (lf 116561319460922) (lf 1677893641) (lf 1677893641)) (node (lf 103915996995733) (lf 1080956277062172700) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002018649834406084) (lf 9150503890549486485550) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549853) (lf 747672308692598792) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 8781397854696597929998) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 756683910691487760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 139101174472885) (lf 7084306415907579953182) (lf 139101174472885) (lf 139101174472885)) (node (lf 1908965) (lf 1116998269160849472) (lf 1908965) (lf 1908965))) (node (node (lf 13624500363) (lf 3228021) (lf 6936777502612443775012) (lf 13624500363)) (node (lf 33538124898317) (lf 783709901133414424) (lf 33538124898317) (lf 33538124898317)) (node (lf 1630403) (lf 8855211866882985787432) (lf 1630403) (lf 1630403)) (node (lf 15772262573) (lf 1004410478573158414) (lf 15772262573) (lf 15772262573))) (node (node (lf 114908697043081) (lf 878300893987373086) (lf 97860293378096) (lf 114908697043081)) (node (lf 62125695672337) (lf 864774695634288664) (lf 62125695672337) (lf 62125695672337)) (node (lf 13758980237) (lf 1080958476085575724) (lf 13758980237) (lf 13758980237)) (node (lf 139104664576181) (lf 122608297689136) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3959676955) (lf 109964250038344) (lf 3959676955) (lf 3959676955)) (node (lf 31339772796951) (lf 95661404307484) (lf 31339772796951) (lf 31339772796951)) (node (lf 2023647) (lf 1116991671687921716) (lf 2023647) (lf 2023647)) (node (lf 991297) (lf 1071931485487235080) (lf 991297) (lf 991297)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 936838892378947604) (lf 9597689991)) (node (lf 22542605918217) (lf 9297942718657935556624) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823350956079) (lf 8855220868584682405918) (lf 69823350956079) (lf 69823350956079)) (node (lf 6912794663) (lf 1117009264277127252) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552868493) (lf 3506559) (lf 6936741474914936373286) (lf 112711552868493)) (node (lf 1433647) (lf 8855148807692109463576) (lf 1433647) (lf 1433647)) (node (lf 8412634141899923931268) (lf 9150395800859894513704) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 122606552743972) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 1116999921246863400) (lf 127557308317744) (lf 29139004497941)) (node (lf 92487031319405306755432466) (lf 9298077831044803428376) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092566125297862) (lf 8855392013067104190508) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130803) (lf 122608700391480) (lf 16712130803) (lf 16712130803))) (node (node (lf 999903581552459926) (lf 684626310076760080) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1107986125593821334) (lf 1135006070465789980) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827037) (lf 1116991672091082804) (lf 1827037) (lf 1827037)) (node (lf 3178765) (lf 6124985642184786214924) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760605869320014209028) (lf 3359055) (lf 9002812830075578630164) (lf 79791760605869320014209028)) (node (lf 57727649128457) (lf 954842291477364752) (lf 57727649128457) (lf 57727649128457)) (node (lf 105015642808479) (lf 1080950779504181278) (lf 105015642808479) (lf 105015642808479)) (node (lf 108807751488355205487591464) (lf 1004407179635572744) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 87420906365063) (lf 878294296514854936) (lf 7231970444888118886438) (lf 87420906365063)) (node (lf 61027123585063) (lf 774702702684110872) (lf 61027123585063) (lf 61027123585063)) (node (lf 1477237857281671176) (lf 9150512894450206359592) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 8855513644349823500462) (lf 122606686961702) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7822230218758660702340) (lf 107214061682734) (lf 130855843250232) (lf 7822230218758660702340)) (node (lf 29140480991253) (lf 774706000279355420) (lf 29140480991253) (lf 29140480991253)) (node (lf 941365585509941392) (lf 819750793585803310) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1121531563521933528) (lf 1071984269629177960) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 204817) (lf 783705503086903312) (lf 204817) (lf 204817)) (node (lf 34638710399019) (lf 138546787074076) (lf 34638710399019) (lf 34638710399019)) (node (lf 16980353229) (lf 1135007170112225334) (lf 16980353229) (lf 16980353229)) (node (lf 3490079) (lf 765688905688498188) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 7231889365801174908940) (lf 155653)) (node (lf 352291) (lf 954842291477118992) (lf 352291) (lf 352291)) (node (lf 94902964506261946789871642) (lf 954868679756480540) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 876645) (lf 105561572507706) (lf 876645) (lf 876645))) (node (node (lf 84122371432581) (lf 3391829) (lf 7231970434992514236436) (lf 84122371432581)) (node (lf 128104447385737) (lf 7379562399781945344016) (lf 128104447385737) (lf 128104447385737)) (node (lf 105015575691422) (lf 7527136360068471586846) (lf 105015575691422) (lf 105015575691422)) (node (lf 136904835915945) (lf 1099000913752653832) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113811198713999) (lf 107212584730648) (lf 1044949473900167206) (lf 113811198713999)) (node (lf 96218744414351) (lf 9150359763266782461976) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906181) (lf 1080956278002286632) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584211049) (lf 122609506500646) (lf 7584211049) (lf 7584211049))) (node (node (lf 3691241495) (lf 878307492667850806) (lf 936856487249608764) (lf 3691241495)) (node (lf 64325524332597) (lf 1080950779503951900) (lf 64325524332597) (lf 64325524332597)) (node (lf 696403) (lf 819750798149206062) (lf 696403) (lf 696403)) (node (lf 8389615675) (lf 936826796945555464) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 873778601320824964) (lf 3211569) (lf 936852085981806604) (lf 873778601320824964)) (node (lf 810742502202318980) (lf 711647914417700880) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 35738221977645) (lf 1135023662652096540) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990891) (lf 918839885556187200) (lf 1990891) (lf 1990891))) (node (node (lf 2885804043) (lf 3195235) (lf 936842191987621924) (lf 2885804043)) (node (lf 95669055742090) (lf 9298113855443775946768) (lf 95669055742090) (lf 95669055742090)) (node (lf 532537) (lf 9298239963929923944478) (lf 532537) (lf 532537)) (node (lf 2056427) (lf 122609506287628) (lf 2056427) (lf 2056427))) (node (node (lf 26939175854093) (lf 113262784528412) (lf 855777391849963562) (lf 26939175854093)) (node (lf 26941189365777) (lf 7379508360984463310872) (lf 26941189365777) (lf 26941189365777)) (node (lf 15772278987) (lf 9150395803058917769260) (lf 15772278987) (lf 15772278987)) (node (lf 66528305913909) (lf 122609506533418) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84122774184073) (lf 900827140743299136) (lf 84122774184073) (lf 84122774184073)) (node (lf 103915996881045) (lf 810742494416699420) (lf 103915996881045) (lf 103915996881045)) (node (lf 974871) (lf 954858786970566702) (lf 974871) (lf 974871)) (node (lf 8523800687) (lf 765686706665242632) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 11074117765) (lf 3326265) (lf 7010609502809062080526) (lf 11074117765)) (node (lf 127005875314855) (lf 7084324422609508073488) (lf 127005875314855) (lf 127005875314855)) (node (lf 138551351550124) (lf 6715389548831227346974) (lf 138551351550124) (lf 138551351550124)) (node (lf 1876165) (lf 1080976069211586636) (lf 1876165) (lf 1876165))) (node (node (lf 42334217707533) (lf 3449251) (lf 1098968476816965668) (lf 42334217707533)) (node (lf 11068316686594672508940) (lf 918817891967795224) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 55531042054213) (lf 6715398561528040243240) (lf 55531042054213) (lf 55531042054213)) (node (lf 16980517037) (lf 950352989795991572) (lf 16980517037) (lf 16980517037))) (node (node (lf 114358941237384) (lf 927848736225869854) (lf 13959102512) (lf 114358941237384)) (node (lf 91882494582086001678942224) (lf 7379562404179991855128) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832738501) (lf 7527136367765052981292) (lf 14832738501) (lf 14832738501)) (node (lf 136905641205941) (lf 130856849883184) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 86871821664394) (lf 113262784921678) (lf 86871821664394) (lf 86871821664394)) (node (lf 34638307680295) (lf 1135002771930857500) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002143725928598) (lf 9150449850652492824628) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3227907) (lf 936852085713371144) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 6567806583544469602324) (lf 11208417415)) (node (lf 31338833174537) (lf 8855247882485865283600) (lf 31338833174537) (lf 31338833174537)) (node (lf 34638576082975) (lf 8855247890182446678046) (lf 34638576082975) (lf 34638576082975)) (node (lf 16577847527) (lf 1135043453995942008) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891447050372) (lf 878297594512916496) (lf 114360349753382) (lf 918828891447050372)) (node (lf 34637904994343) (lf 6420223625954293252120) (lf 34637904994343) (lf 34637904994343)) (node (lf 15503794375) (lf 1116985074618155048) (lf 15503794375) (lf 15503794375)) (node (lf 61030076637231) (lf 950362886474530852) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 83418980840614172431630340) (lf 107213926907948) (lf 1098976173398360114) (lf 83418980840614172431630340)) (node (lf 133053122248883) (lf 8855392002071987912728) (lf 133053122248883) (lf 133053122248883)) (node (lf 114912858317001) (lf 1080958477025542188) (lf 114912858317001) (lf 114912858317001)) (node (lf 1117028513516142774) (lf 1004407183125233724) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 2080612369) (lf 684626312090026000) (lf 2080612369) (lf 2080612369)) (node (lf 66524279136297) (lf 918834384642424860) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056415) (lf 7379562420672666271798) (lf 2056415) (lf 2056415)) (node (lf 3162383) (lf 6936642381429482881036) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548875) (lf 3227943) (lf 846753699786522636) (lf 548875)) (node (lf 29140078338053) (lf 79173293146128) (lf 29140078338053) (lf 29140078338053)) (node (lf 94905178124557991190806554) (lf 105561572507676) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 876647) (lf 1117024657037197370) (lf 876647) (lf 876647))) (node (node (lf 110511187435657) (lf 3359063) (lf 8781505944386189901844) (lf 110511187435657)) (node (lf 127554691580040) (lf 9150449830861283524624) (lf 127554691580040) (lf 127554691580040)) (node (lf 4362592317) (lf 9150449838557864919070) (lf 4362592317) (lf 4362592317)) (node (lf 136905372803241) (lf 1004384090159480844) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 96217938911367) (lf 1116999920173121560) (lf 846770192460939306) (lf 96217938911367)) (node (lf 131403384971407) (lf 6715398552731947221016) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262142083443769540) (lf 6641611587432091074604) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175194345) (lf 116009885630506) (lf 16175194345) (lf 16175194345))) (node (node (lf 12282175639) (lf 1080971125167358006) (lf 1044949475376562236) (lf 12282175639)) (node (lf 33538661720085) (lf 774711497837576220) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728659) (lf 1135002771930955822) (lf 1728659) (lf 1728659)) (node (lf 138555311407338) (lf 6125057697579801018376) (lf 138555311407338) (lf 138555311407338)))) (node (node (node (lf 2483101701) (lf 3195187) (lf 7231979437793722482700) (lf 2483101701)) (node (lf 1026919682631049348) (lf 756683906128085008) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 33538661785629) (lf 131949851967516) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 9150539929242110165056) (lf 1876069) (lf 1876069))) (node (node (lf 10403029131) (lf 3228009) (lf 90163711967268) (lf 10403029131)) (node (lf 128654538793098) (lf 1080943083862753296) (lf 128654538793098) (lf 128654538793098)) (node (lf 12953567420) (lf 1134993975972691998) (lf 12953567420) (lf 12953567420)) (node (lf 16040943819) (lf 1004392886386851854) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140957193) (lf 136352529055772) (lf 7010609518202224869418) (lf 1140957193)) (node (lf 62125695688745) (lf 9150395792063801491480) (lf 62125695688745) (lf 62125695688745)) (node (lf 42336231399437) (lf 7822239236948668891180) (lf 42336231399437) (lf 42336231399437)) (node (lf 112434528969722038816768052) (lf 1071979318270083114) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 118757524684948) (lf 1080971125838446656) (lf 118757524684948) (lf 118757524684948)) (node (lf 846776247694688404) (lf 954857684640038940) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777863) (lf 9298276001523035996206) (lf 1777863) (lf 1777863)) (node (lf 1040505) (lf 936842190108573704) (lf 1040505) (lf 1040505)))) (node (node (node (lf 13221798021) (lf 3473723) (lf 8781496933888400261134) (lf 13221798021)) (node (lf 1035927981531660455) (lf 9297933711458680799248) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 35738356244527) (lf 9150359766565317345310) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369543845) (lf 9150666037728258162766) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 8560136017098110894116) (lf 81000833945388945089052676)) (node (lf 12684992683) (lf 1134990677302804504) (lf 12684992683) (lf 12684992683)) (node (lf 97926681115943859833552900) (lf 7600842277067709333544) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16980222125) (lf 122605479067668) (lf 16980222125) (lf 16980222125))) (node (node (lf 3422740499) (lf 1135014319085289502) (lf 855787287454646320) (lf 3422740499)) (node (lf 1466419) (lf 8855301930079440338968) (lf 1466419) (lf 1466419)) (node (lf 1504262753983479878) (lf 9298023798844391161900) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 9150688575524852891828) (lf 855781791305809970) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 33537050976269) (lf 116561319805012) (lf 33537050976269) (lf 33537050976269)) (node (lf 93696104730989123407855638) (lf 864790088797028380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885001) (lf 8855392017465150701620) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 8781505937789120135176) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541666230281) (lf 3457353) (lf 9002776801278559600660) (lf 22541666230281)) (node (lf 26940786647049) (lf 819734300911386640) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216672815) (lf 819741997492781086) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870068535266164902) (lf 1004392885984198664) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863553039) (lf 878307490117713936) (lf 936846590168416294) (lf 43433863553039)) (node (lf 61027123601455) (lf 7822176175558769311768) (lf 61027123601455) (lf 61027123601455)) (node (lf 8486430125394151096454) (lf 7822284270745919422504) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192090799) (lf 122609506484260) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108257235091) (lf 1135014320024813612) (lf 882808885621522488) (lf 117108257235091)) (node (lf 1482805) (lf 9150666008041444212760) (lf 1482805) (lf 1482805)) (node (lf 114912858284177) (lf 6715425586424339398702) (lf 114912858284177) (lf 114912858284177)) (node (lf 66528306077753) (lf 1071979319478042684) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 253969) (lf 8855121781696298680336) (lf 253969) (lf 253969)) (node (lf 66524279119897) (lf 1116992771199516700) (lf 66524279119897) (lf 66524279119897)) (node (lf 1728667) (lf 864791192469504054) (lf 1728667) (lf 1728667)) (node (lf 3293461) (lf 6567779557548658819084) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1098955282677366796) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 6715326490739862650896) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738222026781) (lf 1080976068271767580) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 138546921832506) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379382255801213173892) (lf 3539287) (lf 6936723459416915230756) (lf 7379382255801213173892)) (node (lf 58827831877675) (lf 9150485859658302554128) (lf 58827831877675) (lf 58827831877675)) (node (lf 4362592305) (lf 9150503881753393463326) (lf 4362592305) (lf 4362592305)) (node (lf 9150666052579048063144) (lf 1004396184787566604) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7600770206283894702214) (lf 107213926793244) (lf 1044928579018031146) (lf 7600770206283894702214)) (node (lf 131404458745999) (lf 7822203197156533583896) (lf 131404458745999) (lf 131404458745999)) (node (lf 8560262142083443769480) (lf 8855220876281263800364) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507124957392) (lf 122606955462698) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12282224791) (lf 107215269134394) (lf 12282224791) (lf 12282224791)) (node (lf 93089501971846011145191444) (lf 92362869375004) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1531270608053633044) (lf 9298023799943902789678) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16980599029) (lf 8560027915313891016712) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 2483200005) (lf 3506485) (lf 6936714440123032567822) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 8855193839290336739344) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 95509714830349899919687724) (lf 6346436652957855711262) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7852564549) (lf 9298239982621621616704) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3482023) (lf 1044925280483147812) (lf 11476787339)) (node (lf 26941055131661) (lf 711652306021744664) (lf 26941055131661) (lf 26941055131661)) (node (lf 1597507) (lf 774711498777133096) (lf 1597507) (lf 1597507)) (node (lf 16175161517) (lf 122605076348942) (lf 16175161517) (lf 16175161517))) (node (node (lf 79724190736521) (lf 13087260700) (lf 8781496949281563050026) (lf 79724190736521)) (node (lf 62125695672361) (lf 8855256894083166552088) (lf 62125695672361) (lf 62125695672361)) (node (lf 182524098150412) (lf 819749698637578284) (lf 182524098150412) (lf 182524098150412)) (node (lf 136905641320661) (lf 14965735472) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269787) (lf 954873085252239432) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 94566456066076) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 819754096684089396) (lf 2023635) (lf 2023635)) (node (lf 1024113) (lf 855758700152225800) (lf 1024113) (lf 1024113)))) (node (node (node (lf 2617319431) (lf 3244349) (lf 6567779561946705330196) (lf 2617319431)) (node (lf 1384489) (lf 7822203192758487072784) (lf 1384489) (lf 1384489)) (node (lf 35738356211743) (lf 6715398556030482104350) (lf 35738356211743) (lf 35738356211743)) (node (lf 7449927751) (lf 9298239993616737894484) (lf 7449927751) (lf 7449927751))) (node (node (lf 112709673787531) (lf 3408255) (lf 1098992669294493732) (lf 112709673787531)) (node (lf 11611185293) (lf 6641539518842936737816) (lf 11611185293) (lf 11611185293)) (node (lf 125908377247941) (lf 783718702595293224) (lf 125908377247941) (lf 125908377247941)) (node (lf 1135039063197843628) (lf 1004393987374891044) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 12013756563) (lf 878301994170105896) (lf 1071960072789655600) (lf 12013756563)) (node (lf 63225878470707) (lf 7822320290746845429784) (lf 63225878470707) (lf 63225878470707)) (node (lf 114912858300559) (lf 9150503889449974857772) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986896951) (lf 1099000916571226162) (lf 7986896951) (lf 7986896951))) (node (node (lf 105014032031887) (lf 1135043458626453624) (lf 105014032031887) (lf 105014032031887)) (node (lf 855784546461073558) (lf 954862082686615580) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1007691) (lf 9298239976024551850036) (lf 1007691) (lf 1007691)) (node (lf 3178761) (lf 1098992667415445512) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79790579942186610048679940) (lf 3440973) (lf 1071938082557001748) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 9297978747454954586128) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691372719) (lf 9297978755151535980574) (lf 106115691372719) (lf 106115691372719)) (node (lf 108807751488355205487820840) (lf 122604673695752) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 87420906365067) (lf 107212048416784) (lf 1044926379994841126) (lf 87420906365067)) (node (lf 61026049810471) (lf 756688308737998872) (lf 61026049810471) (lf 61026049810471)) (node (lf 1477237857281687620) (lf 864783495888109608) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 131407143362735) (lf 1099000915631702052) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 810731505810817156) (lf 954870335063883822) (lf 1098981670956531768) (lf 810731505810817156)) (node (lf 64325255864371) (lf 1116976278928293912) (lf 64325255864371) (lf 64325255864371)) (node (lf 132505178579089) (lf 9150395804158429397038) (lf 132505178579089) (lf 132505178579089)) (node (lf 1121531563521933528) (lf 1071979319612260414) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 237585) (lf 711647907975233552) (lf 237585) (lf 237585)) (node (lf 94300641436780481776877608) (lf 116553870163996) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 9224371956932425629850) (lf 1080963974583681078) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490077) (lf 8560027917512914272268) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3375405) (lf 1044912086343680012) (lf 1597575)) (node (lf 99517145063557) (lf 7822131135164449013776) (lf 99517145063557) (lf 99517145063557)) (node (lf 68723570860085) (lf 1135020364117164060) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876163) (lf 900825487046672448) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793767399556) (lf 3539291) (lf 6567806592340562624548) (lf 7379454317793767399556)) (node (lf 90068884532267570048622626) (lf 918813497277120528) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 4362575921) (lf 8855392005370522796062) (lf 4362575921) (lf 4362575921)) (node (lf 9150666052578913616040) (lf 1004406080392364044) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7600842271574514024582) (lf 13086703644) (lf 936846590436851754) (lf 7600842271574514024582)) (node (lf 1071961176664260750) (lf 783709906502271000) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7181295691) (lf 6715425585324827770924) (lf 7181295691) (lf 7181295691)) (node (lf 16577880243) (lf 1004407181917274154) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825410069) (lf 131954482479162) (lf 3825410069) (lf 3825410069)) (node (lf 134702859460787) (lf 1116985074618007580) (lf 134702859460787) (lf 134702859460787)) (node (lf 8117540287063797563540) (lf 8855364992568851546158) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549821) (lf 6936723444023752441864) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 10000343173) (lf 3178809) (lf 6936741461720796839950) (lf 10000343173)) (node (lf 100617059377319) (lf 6420241635954756255760) (lf 100617059377319) (lf 100617059377319)) (node (lf 139101174472877) (lf 9150341752166807830558) (lf 139101174472877) (lf 139101174472877)) (node (lf 16443580645) (lf 1135012667670364224) (lf 16443580645) (lf 16443580645))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 9002812838871671652388) (lf 7453250302387237781643)) (node (lf 33538393350181) (lf 810731499300290584) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663171) (lf 9150359772062875484200) (lf 1663171) (lf 1663171)) (node (lf 16980517093) (lf 122609506304014) (lf 16980517093) (lf 16980517093))) (node (node (lf 79724123619464) (lf 878301993499017246) (lf 1071954575231434800) (lf 79724123619464)) (node (lf 35737416572945) (lf 954846689523875864) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027432133) (lf 1116987273641410604) (lf 14027432133) (lf 14027432133)) (node (lf 139104933028069) (lf 116011630624816) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3959644179) (lf 1117004870861127756) (lf 3959644179) (lf 3959644179)) (node (lf 65424767508531) (lf 864786790262095900) (lf 65424767508531) (lf 65424767508531)) (node (lf 1826967) (lf 1135006070465839156) (lf 1826967) (lf 1826967)) (node (lf 925761) (lf 936846588155150344) (lf 925761) (lf 925761)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 9002749779680795328532) (lf 10134560903)) (node (lf 57727112241189) (lf 783705508455759888) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823350956063) (lf 9150368773764572102686) (lf 69823350956063) (lf 69823350956063)) (node (lf 16040927463) (lf 1135023662786642004) (lf 16040927463) (lf 16040927463))) (node (node (lf 774698310208405636) (lf 107212047613968) (lf 7010528451209908797478) (lf 774698310208405636)) (node (lf 26941189349415) (lf 9150296712871999160344) (lf 26941189349415) (lf 26941189349415)) (node (lf 8412670170696942895236) (lf 810740300359565352) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129856897071) (lf 950357388916310052) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46731190542357) (lf 1135014319756378152) (lf 130855843250224) (lf 46731190542357)) (node (lf 100617462112403) (lf 918817895323631640) (lf 100617462112403) (lf 100617462112403)) (node (lf 8191291231262545068174) (lf 9150539918246993887276) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712130791) (lf 127558314950712) (lf 16712130791) (lf 16712130791))) (node (node (lf 999903581552459918) (lf 5829855753602429288464) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1107989974220062870) (lf 98964502642716) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810643) (lf 1135006070600597556) (lf 1810643) (lf 1810643)) (node (lf 3195149) (lf 6272559594774731063308) (lf 3195149) (lf 3195149)))) (node (node (node (lf 84122371432583) (lf 3457359) (lf 846758097833099284) (lf 84122371432583)) (node (lf 57728185999369) (lf 1080943082922786832) (lf 57728185999369) (lf 57728185999369)) (node (lf 105565935550638) (lf 1116979577060016158) (lf 105565935550638) (lf 105565935550638)) (node (lf 108807751488355205353373736) (lf 116012436488200) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 96216999387271) (lf 878296495538143256) (lf 936852087726637094) (lf 96216999387271)) (node (lf 61026049777679) (lf 7084324427007554584600) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147973) (lf 927833890671411240) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080995317913600174) (lf 122606687027238) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 954862087049461892) (lf 107214463778868) (lf 134154378182712) (lf 954862087049461892)) (node (lf 64324987412517) (lf 810734797835190300) (lf 64324987412517) (lf 64324987412517)) (node (lf 1080978823360118928) (lf 7822239238048180518958) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 136905708339416) (lf 1099005867393450088) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 532505) (lf 810727101253779472) (lf 532505) (lf 532505)) (node (lf 33539064487979) (lf 8456192028) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553297895628) (lf 927847081589604410) (lf 138553297895628) (lf 138553297895628)) (node (lf 3178789) (lf 6567806579146423091212) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 9002776796880513089548) (lf 90119)) (node (lf 417827) (lf 1080943082922541072) (lf 417827) (lf 417827)) (node (lf 94905178124558541550665770) (lf 1080969471201902620) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942181) (lf 113258154016826) (lf 942181) (lf 942181))) (node (node (lf 92918464454789) (lf 3424597) (lf 936852086518677524) (lf 92918464454789)) (node (lf 92919873962120) (lf 7527136352371890192400) (lf 92919873962120) (lf 92919873962120)) (node (lf 1581121) (lf 7600923336363444011038) (lf 1581121) (lf 1581121)) (node (lf 136905372803301) (lf 1004380791624548364) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 96217938911371) (lf 878307490654584856) (lf 1071971071664439334) (lf 96217938911371)) (node (lf 131403384971431) (lf 9297933715856727310360) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595131529) (lf 9298275998224501112872) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856913457) (lf 1044957720237375526) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268893331) (lf 900827140072210486) (lf 8560172059089269456956) (lf 10268893331)) (node (lf 31339638464533) (lf 1116979577059786780) (lf 31339638464533) (lf 31339638464533)) (node (lf 1745107) (lf 864786790262194222) (lf 1745107) (lf 1745107)) (node (lf 8523833403) (lf 6272559592575707807752) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1089541) (lf 3244337) (lf 8560136003903971360780) (lf 1089541)) (node (lf 1026919682631073957) (lf 6346436645261274316816) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 35738221977629) (lf 116556688949276) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925315) (lf 9150512907644345892928) (lf 1925315) (lf 1925315))) (node (node (lf 2885902347) (lf 3309923) (lf 8560054952304818077732) (lf 2885902347)) (node (lf 128654538801323) (lf 954842294296150032) (lf 128654538801323) (lf 128654538801323)) (node (lf 532529) (lf 1080950780444147742) (lf 532529) (lf 532529)) (node (lf 1925323) (lf 1044957718492545036) (lf 1925323) (lf 1925323))) (node (node (lf 1140973577) (lf 116561319460892) (lf 114360618254378) (lf 1140973577)) (node (lf 62125695688749) (lf 7600869289869380583448) (lf 62125695688749) (lf 62125695688749)) (node (lf 13893197963) (lf 9297969755648862617644) (lf 13893197963) (lf 13893197963)) (node (lf 68727329169461) (lf 1044951123436044330) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119307280490633) (lf 918841539252813888) (lf 119307280490633) (lf 119307280490633)) (node (lf 134702859460773) (lf 819749693805658140) (lf 134702859460773) (lf 134702859460773)) (node (lf 1540295949250248726) (lf 9150666020136072118318) (lf 1540295949250248726) (lf 1540295949250248726)) (node (lf 8523735103) (lf 765686707202113544) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 7231970431693979353102) (lf 13221601413)) (node (lf 100617059360903) (lf 7822194185559232315408) (lf 100617059360903) (lf 100617059360903)) (node (lf 138551150149804) (lf 774706001218994206) (lf 138551150149804) (lf 138551150149804)) (node (lf 1876133) (lf 9298276018015710412876) (lf 1876133) (lf 1876133))) (node (node (lf 42334217674757) (lf 3187075) (lf 7010609514903689986084) (lf 42334217674757)) (node (lf 95119232770189) (lf 954846689523630104) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734143692805) (lf 783718698031890472) (lf 46734143692805) (lf 46734143692805)) (node (lf 16174915757) (lf 1004396185324437524) (lf 16174915757) (lf 16174915757))) (node (node (lf 114358941221000) (lf 954870333990141982) (lf 127550328602672) (lf 114358941221000)) (node (lf 91882494649641645491191824) (lf 7527136356769936703512) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 13758931085) (lf 7600923344060025405484) (lf 13758931085) (lf 13758931085)) (node (lf 136905641074869) (lf 134155384815664) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1946329101) (lf 1080980471888609364) (lf 1946329101) (lf 1946329101)) (node (lf 65424633258023) (lf 95665967710236) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368585) (lf 9298023803242437673012) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 8560136001704948105224) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13356032135) (lf 3375433) (lf 765693304271880212) (lf 13356032135)) (node (lf 57728185999399) (lf 9150395787665754980368) (lf 57728185999399) (lf 57728185999399)) (node (lf 69823216705583) (lf 9150395795362336374814) (lf 69823216705583) (lf 69823216705583)) (node (lf 16040911015) (lf 1004379691844468744) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891648401540) (lf 878300893047848976) (lf 1044926379994775590) (lf 918828891648401540)) (node (lf 26941189316623) (lf 6641584554839210524696) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490512007) (lf 7379562412976084877352) (lf 13490512007) (lf 13490512007)) (node (lf 61029808201775) (lf 1004406082002976804) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 83418980840616371454885892) (lf 878307491996762156) (lf 7010609522600271380530) (lf 83418980840616371454885892)) (node (lf 1089971177462849682) (lf 9150539907251877609496) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 132505178595533) (lf 9298276000423524368428) (lf 132505178595533) (lf 132505178595533)) (node (lf 2039929) (lf 1004410481660166204) (lf 2039929) (lf 2039929))) (node (node (lf 253981) (lf 7084234350616960499728) (lf 253981) (lf 253981)) (node (lf 66524279136281) (lf 927841584031383580) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826971) (lf 8855301946572114755638) (lf 1826971) (lf 1826971)) (node (lf 3178773) (lf 9002677717688710758412) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 855760899175481356) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 6198817656675055681552) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548349) (lf 1080973869248479260) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 131949851967546) (lf 942183) (lf 942183))) (node (node (lf 110512261177481) (lf 3408215) (lf 1098992668220751892) (lf 110512261177481)) (node (lf 127554691563656) (lf 9298023783451228373008) (lf 127554691563656) (lf 127554691563656)) (node (lf 35738356228145) (lf 9298023791147809767454) (lf 35738356228145) (lf 35738356228145)) (node (lf 132506789159081) (lf 1004392886252634124) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113811198697607) (lf 107212585287704) (lf 855777391849898026) (lf 113811198697607)) (node (lf 105015105872015) (lf 783709901938868248) (lf 105015105872015) (lf 105015105872015)) (node (lf 7969930299079227113608) (lf 6715398563727063498796) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175194321) (lf 122606955397162) (lf 16175194321) (lf 16175194321))) (node (node (lf 10671546515) (lf 1116999922186387510) (lf 1071971073140834364) (lf 10671546515)) (node (lf 64325524299813) (lf 783718697226534940) (lf 64325524299813) (lf 64325524299813)) (node (lf 1744981) (lf 95665967808558) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 738665108900970504) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3227955) (lf 9003056020057410568204) (lf 4630585349)) (node (lf 1368103) (lf 7084306408210998558736) (lf 1368103) (lf 1368103)) (node (lf 68723570810909) (lf 1135043453861691420) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852597349) (lf 9298113881832055013440) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476770955) (lf 3309929) (lf 846766893926055972) (lf 11476770955)) (node (lf 1417261) (lf 9298275985030361579536) (lf 1417261) (lf 1417261)) (node (lf 12953567420) (lf 6420241649148895789096) (lf 12953567420) (lf 12953567420)) (node (lf 16040943787) (lf 1004393985898496014) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175837705) (lf 138551552344092) (lf 7231970447087142141994) (lf 26939175837705)) (node (lf 35737416622097) (lf 9297969744653746339864) (lf 35737416622097) (lf 35737416622097)) (node (lf 182524098199620) (lf 8855256905078282829868) (lf 182524098199620) (lf 182524098199620)) (node (lf 112434676543674628493180980) (lf 1098994318964588586) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 972861642219094152) (lf 1116999922857476160) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1098981675319574692) (lf 1080958476085461020) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2023641) (lf 1116988373556199470) (lf 2023641) (lf 2023641)) (node (lf 1040497) (lf 8781415865796572561416) (lf 1040497) (lf 1040497)))) (node (node (node (lf 7231862348606289805445) (lf 3506491) (lf 1071971070053826574) (lf 7231862348606289805445)) (node (lf 1035923583082487942) (lf 774698309201002512) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 35738356244511) (lf 9297933719155262193694) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892455) (lf 9298276019115222040654) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 8781496945983028166692) (lf 81000834017446539126980612)) (node (lf 11611234445) (lf 83571339657240) (lf 11611234445) (lf 11611234445)) (node (lf 117111747322053) (lf 7822203205952626606120) (lf 117111747322053) (lf 117111747322053)) (node (lf 1135039063198040268) (lf 1004407180440879124) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 3422773267) (lf 107212987940894) (lf 882808885621522480) (lf 3422773267)) (node (lf 32439284441139) (lf 9150449835259330035736) (lf 32439284441139) (lf 32439284441139)) (node (lf 1504245711217672206) (lf 864785694911365164) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 9298262528114529304756) (lf 1004410480989077554) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10478020865789331144716) (lf 1117024662070427760) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105015642841255) (lf 900818886352863260) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564270233) (lf 9150539922645040398388) (lf 14564270233) (lf 14564270233)) (node (lf 3350935) (lf 936856483759947784) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 3539273) (lf 801722100888240148) (lf 40133852274697)) (node (lf 57727649128485) (lf 7822239221555506102288) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823216672799) (lf 7084369466302363254814) (lf 69823216672799) (lf 69823216672799)) (node (lf 1908841) (lf 1004393985495842824) (lf 1908841) (lf 1908841))) (node (node (lf 43433863536647) (lf 954870333050617872) (lf 8781451911086266007590) (lf 43433863536647)) (node (lf 61026184060943) (lf 8855193843688383250456) (lf 61026184060943) (lf 61026184060943)) (node (lf 1646665) (lf 8855301938875533361192) (lf 1646665) (lf 1646665)) (node (lf 132507192058063) (lf 1044957720103157796) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 99516071190661) (lf 107213927465004) (lf 114361826246712) (lf 99516071190661)) (node (lf 33538930286643) (lf 9298239960631389061144) (lf 33538930286643) (lf 33538930286643)) (node (lf 132505178595473) (lf 810743594331045934) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121032761) (lf 1004410481794383934) (lf 8121032761) (lf 8121032761))) (node (node (lf 532511) (lf 9150269686876188377104) (lf 532511) (lf 532511)) (node (lf 66524816023577) (lf 1135007169977434140) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056395) (lf 8855364996966898057270) (lf 2056395) (lf 2056395)) (node (lf 3490073) (lf 738667308461096972) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 801717703244398604) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 711647909854298128) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723839311931) (lf 1117004865827602460) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 8855337980866691924032) (lf 1892581) (lf 1892581))) (node (node (lf 7379454313395251101828) (lf 3359067) (lf 936839992964333604) (lf 7379454313395251101828)) (node (lf 58827831894059) (lf 9298059812248247402512) (lf 58827831894059) (lf 58827831894059)) (node (lf 35738222010417) (lf 9298077834343338311710) (lf 35738222010417) (lf 35738222010417)) (node (lf 8855486620552901755048) (lf 122604942131212) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7600842263877932630150) (lf 107214061027356) (lf 1071950177184907306) (lf 7600842263877932630150)) (node (lf 855780147877691534) (lf 8855220865286147522584) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8560262142083443753096) (lf 9150368781461153497132) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990771) (lf 950362886877184042) (lf 1990771) (lf 1990771))) (node (node (lf 12282159239) (lf 109964249595962) (lf 12282159239) (lf 12282159239)) (node (lf 93091568025198314593337364) (lf 864783491727163420) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1531287650685304852) (lf 864786794422992942) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 139105067245757) (lf 6272640657369000624136) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 747675606690611214) (lf 4630683653)) (node (lf 88859811120685952419553314) (lf 9150341744470226436112) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 95509714830349899516968988) (lf 6420223629252828135454) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7852564517) (lf 1080969472141819968) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 3178869) (lf 1098968476816900132) (lf 13624270987)) (node (lf 33538124898341) (lf 756688302966538264) (lf 33538124898341) (lf 33538124898341)) (node (lf 565315) (lf 7084324435803647606824) (lf 565315) (lf 565315)) (node (lf 16980467917) (lf 122605076414478) (lf 16980467917) (lf 16980467917))) (node (node (lf 114908697059469) (lf 878294296917508126) (lf 9002857878166480322602) (lf 114908697059469)) (node (lf 35737416605713) (lf 9297978751853001097240) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027432139) (lf 864785690750566444) (lf 14027432139) (lf 14027432139)) (node (lf 136905641320629) (lf 116011093688368) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 2080612379) (lf 1117002671837872200) (lf 2080612379) (lf 2080612379)) (node (lf 34638441930803) (lf 810743593928343580) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728663) (lf 864790088797077556) (lf 1728663) (lf 1728663)) (node (lf 1024065) (lf 114358336487432) (lf 1024065) (lf 1024065)))) (node (node (node (lf 2617368583) (lf 3277117) (lf 738671706507608084) (lf 2617368583)) (node (lf 26940786663461) (lf 8855220860888101011472) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823350956087) (lf 783713200473751582) (lf 69823350956087) (lf 69823350956087)) (node (lf 7449927719) (lf 1080980467258097748) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743109) (lf 3441023) (lf 9003056033251550101540) (lf 95117487743109)) (node (lf 12684992653) (lf 6715326495137909162008) (lf 12684992653) (lf 12684992653)) (node (lf 8412670172896167502018) (lf 810740295796162600) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1135035764260307116) (lf 950352990869733412) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 7748434236364146507923) (lf 107213658472488) (lf 1098981670956531760) (lf 7748434236364146507923)) (node (lf 92487031319406406334308386) (lf 8855337958876459368472) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405666967695) (lf 918828890439909420) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523800631) (lf 122608163455032) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014031999119) (lf 136352529105016) (lf 105014031999119) (lf 105014031999119)) (node (lf 1107989974220161190) (lf 1080962874132037660) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1007643) (lf 1080962875072053300) (lf 1007643) (lf 1007643)) (node (lf 3227913) (lf 6936615359831718608908) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79791760605864921497911300) (lf 3457357) (lf 1098959680723877908) (lf 79791760605864921497911300)) (node (lf 31339370061833) (lf 819734305474789392) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691372703) (lf 819742002056183838) (lf 106115691372703) (lf 106115691372703)) (node (lf 108807456308923179341512744) (lf 122604673761288) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 96216999387275) (lf 107212584484888) (lf 1098969576328593446) (lf 96216999387275)) (node (lf 61027123585067) (lf 6641602569237720039448) (lf 61027123585067) (lf 61027123585067)) (node (lf 1477220814650114056) (lf 7822320299542938452008) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1080995317913796814) (lf 950352991003951142) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 954846693886673028) (lf 1116999921649516590) (lf 1071961172301299768) (lf 954846693886673028)) (node (lf 33538661834789) (lf 1134990677437808664) (lf 33538661834789) (lf 33538661834789)) (node (lf 132505178546321) (lf 9297969756748374245422) (lf 132505178546321) (lf 132505178546321)) (node (lf 136905708437736) (lf 1099000917779185732) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 532509) (lf 756683904920027152) (lf 532509) (lf 532509)) (node (lf 94300641436780481642561560) (lf 131948912001052) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 14832804045) (lf 9298276005921082507318) (lf 14832804045) (lf 14832804045)) (node (lf 3408159) (lf 9002749775282748817420) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3506477) (lf 1098955282677432332) (lf 1204363)) (node (lf 125906229469349) (lf 8855148803294062952464) (lf 125906229469349) (lf 125906229469349)) (node (lf 33539064438813) (lf 113258154016796) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925351) (lf 8855355995265201438784) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3318163) (lf 765702100364902436) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 9150512881256066826256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 532541) (lf 9298113863140357341214) (lf 532541) (lf 532541)) (node (lf 1925227) (lf 950363984375562252) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 107215269134364) (lf 8781451913285289263146) (lf 1187857)) (node (lf 1071961176664227982) (lf 6715425574329711493144) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5302214667) (lf 810742494819418156) (lf 5302214667) (lf 5302214667)) (node (lf 9224480056519836713138) (lf 950367284923760682) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759285257) (lf 136352529055802) (lf 31337759285257) (lf 31337759285257)) (node (lf 99517816152213) (lf 1134999473395925020) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 927837189206294574) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664395965) (lf 7010510420318724866056) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11074084997) (lf 3211577) (lf 846754799298150414) (lf 11074084997)) (node (lf 96218610196615) (lf 6641602564839673528336) (lf 96218610196615) (lf 96218610196615)) (node (lf 139100905971885) (lf 9297915704756752678942) (lf 139100905971885) (lf 139100905971885)) (node (lf 15638241477) (lf 1117002667207360584) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 3309941) (lf 846766893926121508) (lf 1155085)) (node (lf 26941055082509) (lf 819738698689249304) (lf 26941055082509) (lf 26941055082509)) (node (lf 1613893) (lf 9297933724652820332584) (lf 1613893) (lf 1613893)) (node (lf 16175112397) (lf 1044957718626762766) (lf 16175112397) (lf 16175112397))) (node (node (lf 936828446616682632) (lf 107212987383838) (lf 1098976173398310960) (lf 936828446616682632)) (node (lf 62126769446953) (lf 1080947480969297944) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912724033677) (lf 1135001672419328044) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104933028053) (lf 122608700391472) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3959644171) (lf 1135019269370642508) (lf 3959644171) (lf 3959644171)) (node (lf 34638441930791) (lf 954858784151683100) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023623) (lf 98964502691892) (lf 2023623) (lf 2023623)) (node (lf 3187075) (lf 846751500763332616) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 747678905225494548) (lf 11208302727)) (node (lf 31339370061863) (lf 810727101656629264) (lf 31339370061863) (lf 31339370061863)) (node (lf 34638576148527) (lf 783713205037154334) (lf 34638576148527) (lf 34638576148527)) (node (lf 16577798375) (lf 9298276037806919712880) (lf 16577798375) (lf 16577798375))) (node (node (lf 918813498284261508) (lf 878288798419763216) (lf 8781415882289246978086) (lf 918813498284261508)) (node (lf 34637904994347) (lf 9297870665461944008728) (lf 34637904994347) (lf 34637904994347)) (node (lf 8412670172895966150788) (lf 8855256902879259574312) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826572574799) (lf 1004400584444756004) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46732801155093) (lf 107213659029544) (lf 1099005860212703280) (lf 46732801155093)) (node (lf 133602945179827) (lf 8855364980474223640600) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125297806) (lf 954857687458938924) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712130743) (lf 130856849883192) (lf 16712130743) (lf 16712130743))) (node (node (lf 999903581552427150) (lf 6420151563962208682000) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 31339772813353) (lf 100059450884124) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810635) (lf 864791188308705334) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 666609713886167052) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92918464454791) (lf 3490127) (lf 114359141859348) (lf 92918464454791)) (node (lf 92919941079177) (lf 1116971880478621712) (lf 92919941079177) (lf 92919941079177)) (node (lf 105565935550622) (lf 1134993975837933598) (lf 105565935550622) (lf 105565935550622)) (node (lf 136905372803303) (lf 122609506254856) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 113809185431687) (lf 878297595049787416) (lf 8560136018197622521894) (lf 113809185431687)) (node (lf 61027123585039) (lf 7527046284777389129752) (lf 61027123585039) (lf 61027123585039)) (node (lf 128106595147913) (lf 9150539916047970631720) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080995317645164718) (lf 1004406082137194534) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 954862087250813060) (lf 954870335466537012) (lf 7231979464182001549372) (lf 954862087250813060)) (node (lf 64324987412501) (lf 819741997224149020) (lf 64324987412501) (lf 64324987412501)) (node (lf 1080978823360086160) (lf 8855256906177794457646) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 136905574121688) (lf 6936606350433440595976) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 532497) (lf 819734300642738192) (lf 532497) (lf 532497)) (node (lf 67624059232299) (lf 900825483422728220) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827023) (lf 1080969471201902650) (lf 1827023) (lf 1827023)) (node (lf 3195173) (lf 765688906225369100) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p32075 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22e47e787c30a8e22ac8f743b190be059c7e7854701cd059e25b86350b221332066c2af02ca3e2c7db82b51f5a1aa40668fd5074e483c155416580920e9411640cd8e420abc7db82b51f5a1aa48d780c304aa47ac73e8e7f02b2059411683991f7a3f040a583b11f9e1514295853905561e6404f80b50da23e143818125038e03340b387dd23b21f0c277868f11563f443b6867a82cf059c06687e911861f7a2a2c4b909be1b5c8ed85f90b8e167a29cc5450a7217d2305c7bf10560d621d8c14b0e320abc25b86350b2248c4266852b01921b5c3c783b082cb3edc15a8fad055e0592061cfb701860abc3238229002601147c082b523aa3eb2219c8c710550fc624583fb0865030e0618fc087631cbc0b387cd117d030e0618fc523c63f548f08f8107e2181430586351f9e472490982c91f5a4874051829f10261efc3ed87c91f160e7c3c883b08f933e040518fc51f6e073401887c887e3030c7e291e31faa1e441f847c98262032a1f8c64723c23e047db80c31f8a125c8f18fd523d60ec43f683f104560b241cf8fad243a3e2c10280a3039a00c421b885310aa215c3df87c70f92204c45d87e1053e0344309852b0e5e163c2c88fcf246712e426f47eda3c23e047db80c31f8a125c8f18fd523d601340248fcf1f1607342c8843710aa1f1c45d876b0e610ec632380c323c63ef43f683f1044e01241d847ed840e3edc0618fc5092e47ac1648fad243a1fb2911c0670b89218e43191ed916622f28f0c04505aa0fc23f6c3fd23ee478421a43f18c8e08a2061d1e31faa3edc73e9223074a3e2c7e080c3008a0b4411491c90c823f3c7e8859104f21db465c87ed1979030e16980c30c8e48821f7c22902cb004c15540c39f020b4c8e48fcf23c63f5431a9223074a3e2c01884b70b2247ac1cc8fbd1f8248c4266814b0e323edc7d6921d0c8e08a400891ed0f7e1f9c41188b702ca059c39680c307e20fbc1a051ed8146488c1d28f8b07323ef40a591e31faa1c641038fc123d63edc409882b23da0a7c1ac91e70d420ee47e58fd31f42199c188824ea463052c38c820710be218c3df87c910561fac45e83590e5a0f9c0b252238c8e0b4c11351e3a3c60b24911522f80c6093a916c7dd24572324412522985b63edc17482e7244f3f4c7c29225816a1bfa911d1e30c964886114921f802647528f1c64b23d63edc7d68205243a487c113822907560e841d380451f163f047de8fc51f02125c1fe91e2a43f3eb432582d31f8a487c1fe8fbd074246fc00a822aa43f0b547c082d31f8a48747d6820523d63edc91083ab243e3e2a90ecfad1f6e1a74170921d00c63e12910c2d51f020b4c7e28fad040a192c8f58fb7045600440248f8b243a487e8f184971f8148767d68fb705b61a74171824f0cce3f4a90dc3fd23e148664638808a42f0abc90ac647044d484e026864d045520363e3880ca4230114116520f855e4836009920b8c8e08b28f5d1eb1f7a0db47e0836f06e60dd47e28f8b1faa0124325920985a608b2903c049240b192c116520389360d0a352c6a50d4e17d2900c4cb1f9d47de8fb8fb6a3ff20941a187030e0e3f4c8fec6a30df147ee7d691fb1f6d47ae8f58f8b06da47328fdc69d05be0f3c7e551cd82a60d8c02491cca3f320244638822a3e7192c38d822d002a0d9a8f5d1eb23e63f028fbd1ed23eb0b547c051f3870647c61698fc4a3df476c277867aa3d73f041c591eb1fa947b605182b5053547ae1b691bca3d3232440a51e787f610047de83991f8920c63e48830a3cb0aa43578fd2a3c7073405182bb08660a6c8f0d1d310a5477e463883ca3bb0e647dd51db8972013432684daa3b3163c2c88fcf23af12e4026864d09b9475635482aa8fdb17242d047cd8f9a1fb28e9c8c71025474640588c91059473e103800900a20d641da8250a39b05f40ba818d0b9606c28e5c00906b11f8e44f87e2a39301343268228a38f011406e51c587723f028e1c8c31001470635880bb055546fe38d8368a37b192c38d8369002a08b27e6cf851fa602d435782a89f770d8c1b280150c3608b27dac281074e3f447ea87070c5e194433a46d58daa186436c411b840a015c17982388233046400c811a9f5f1c6c1d0874c9f57015432982389f3f3e7c7d58fb505ee3eea7d5c2e305be3f327cfcfa51f5e0bb47d54f979f3e3e5c7d282e51f553e7e8de8f9f05be3e628dec2f105ba3ed28ddc28d050e190434946ef8c561bbc36951b98b5616a405980b70be946d605a8f3f8d520ab279ec6670d461c02688c2b307fa3442436c8b510d91a767d08fb705ba3eb234dc69d0c2e1a6a282c5ff236913f628284fd0b893a8679f8f3d0b893a7e74f8ea10b8946de2418ee891b746b40f0851783860092288c5170b5a1442356c4b90b32192426f46ab8d5a1aac2fa487f8b9e06c233ec8cd110919ee33e86030cf514c628d85308fa3236c2a687d110fd15962ff84e30a4215942ae51b589c615828d9cf991f62099c7dc46ff8d5e0ab237ec6ff0c3e1bf28d8c5d1036106ce0dc841b081106a60d985b1035146be05c82aaa35b063c0e081e0a3570c4c12951a98d6e1b2431551a78d721b2c31551a5869e0f320d1c18302be068a8d1c9810c5546867c5819d1f81467e05680b10be9467630c919b809208b28ccc20505ee0fec14e519782a60d9a8cac2010425) (ReplayFast.packedGroup 6 0x1a7406682551046214c1a08437023e073406e8f808217487430791c51f7a042c51e80130db21a747d080cd018609547db8fc1051a1904116839f07320e847c58fc51faa125c91888130f7e208c42988b70682487430186571fa60fc47c281251f0247ac2a287910e5d10de7db8497019a47ac3c8843687e31b647d680cd23d63edc05583151f023f2c0e683f0a43b47147de80130216030c1468641045a0e6436c80cd04aa48c440987bf0fb60e7c7c5921d1f423eb408d8f8501561f22918d21d147a027c36c869d1f423eb410280cd0186095414d829f23ce18343508fcb023648a67e983151f0948768e28fbd0216027c00986d90d3a3eb410280cd23d6202440587bf0f861f6c45b8815053e18143098647045a0e7c1cc83a11f163f147ea87910f92151439751c58216027c36c869d1f423eb410280cd23d6471440587c3102a20b414d829f07fa184c7e2864702ca3e2c7e0814b07720d628e2c09f23961b6434e91c4a3971b6434e8fa11f5a081406680c304aa47ac306860f053e205440b87c30f8e3f04405882f2395042e36c869d1f423eb410280c304aa47ac0858fbd23ca205440b87c30f8e202c417921d0c1e3f048e5c3b9239608d290ec6d90d3a042c7de91e5102a1f0c40591c59f423eb410280c304aa471411b51e58db23eb4102921b23ed042e08582d31f8a030c10c8a3d013e007c36c869d1f423eb4102825505aa3e0491480c30db23eb410280cd04aa3edc404880b0f7e1f0c411881523ee0a7c1fd86a11f963f4c18a8fc11f0a125c90e410b85a63f1451e809f0db21a747d08fad040a033406182551f6e18343278657053e3f4c40987bf1f82208c24b834306821c0c16a86a31f0204947c2810b0ded4736061821906c528f67e080c3147a086436c869d1f5a47ac8e68fbd23e20ff46b751cd818628f410c809f003e1b6434e8fa11f5a08140668255239a0b4c7e2836306d20ed431082371012202c3df87c3104620548f2829f0d423f4a914c237076a0d8a8e6c0c3147a086404f801f0db21a747d68205019a183414f88130f7e20f47db8363239a0ed425080c304aa47ac912d1a107e5479600f80cd018609547db849723c70d0c381836923a3189437c4fcd873e47147de4a3d8db21a7451e4d1186b2474411a4a3d9a223e140668fb70256051451e4d118db23eb406691eb1a1a3edc0558f811f9a3f146888fbd073e3e2c0e68ba29f9b030c06691eb1a1a087c0b28f8b038e2e8a36cc0c304aa47ac7db8fc10592478c10f86d9092e123c7e28fcb02ca0e9c1cc8f8b1faa3ef40a58719040e3f347d0922907720d6441687c3101608dc11a865700ae3f4c7c2830b24493f367e08fb70db2123c7e582c9060634be35482a68db30b240668fb70db23f2c7e68fa1060634bc05780b51f0205047c28125147a0bbc7e986af054d34be36c8fcb1f9a3e841818d2e9f9b0b248ea8fc11f9a0ee47de9229076a080c16480cd018609547db801f015e02d41b58f811f0a189409282a7068247e43f04fcd8db23f2c16480cd1f6e483405780b51f0205047c2812505ce28f45228475148134be16482a48db30b247e080c304aa3edc91a87bf10121b647d0820305ca0efc1d88237046a195c02b8fcc8db348dc36c8d2f015e02d491c4d2f859203340618fb7247634bc918823d23c948ee06182811fa20b247db87071fa61aa418382a8a463345411e8d2e8db348dc1648fc1076a0edc7de923124761b6491c523b860a018c154861f04a548e67c080c305023f4416480cd1f6e3e140a082eb024a28f452483070e0e3f4a918d1e307323f141cf8f8b019a3edc04f80af016a48c47c08f85104a049401881cd0f861f740655237a46a1efc40482c91f82033406182551f6e483405780b51f0205047c2812505d628f41d88fa105020c1c38a51e585da479291ac823241a48c606680c304aa3edc05780b51f023e14175921d824a0d02907c2ed0685483616491d4a3c70b248f18641243e08b28f7cf81019a47ac7db8f850282049451f51e3a3c60b2406680c323d63edc7e8828d060e3f4c38387151a45478e1648e7d1f6b1aa41544e7d85924832528c20307720d5a3f0c2db0762015c7e587e1047122fe40488c710460d0245dc6470da122e67c091eb1f6e3e140a0812505ce294242ac20305b608dc11c83c500ae3f2c1848f84819b191c1578fb7019a3f1416082b30fdb3e0436c8fac8fc3195c1858fd28db302bc8ea43b185b6080c1df8237046a195c02b8fd3061a3e120b3c7070ce9033615781651f1603340138031006e3e047e7854701ce047c36c40cd855e05947c591eb019a3e04022822d074e0e647ea8fbd1f8215141d886d90a56151c7e786352462059a36cc1651f16011411683a71faa151473e8e7f01ca02bc0558fad1f0a1fa436c87030fc11fa63d08799233d1f861d38fd507323ef438c8fc1018609548f58fb70dae1a8c7e987e11fa20a34317876d0e5a3ed445c88c911551f867db82e1018609541408fa10cae128c08d87cda3f20d221d8c2af019a3e04022822d1f820e647de83a71faa05947c58fb7023e0cec1d8852b01c202ac266c12b1f090ec6022854502961c6410380c323d60ec426687bf1fa220ac140835907723e822a2c58f0b223f3c29cc4b909bf151c26f44cd8eda18bc38c80c304aa47ac918872d02ce)) (q (ReplayFast.packedGroup 6 0x4772429c0c302160a047e88fc1019a09547db849705321f241d08fd50c5e1db410f8fcb079e08cc3ed8fd30e0e0d0c33a882d904e1f7646188ac8fb7042c1e7823301863f041408fd11faa1db406683110cce345c129801b06d61c743bb423382161b647d682331f6d087e14c86d91f5a3edc16f91e7043d1f2614c8fb70db23eb47de83fd043e184616f86111f95087e0618299043e3edc0858fc1092e0a047e886d91f5a0814066825523d60a7440987bf1046214c1a184350e061c1c3c78fd30d461b42308c10b0db23eb47db82db05c60b847e98f850cce018c12983d3019a259408586670186087c1408fd11f821a8c315876f1a7a1cdc3bb43f182163edc06182810e163f4214cc6d91f5a03348f582991f7a0ff468f42999f6e030c0858fc1092e1b647d68205019a47ac1f88fcb05be0fec686829d047a204c8f987bf1faa214c14c43f182161b647d680cd23d63edc1f883cf04670b8c1708fd31f0a052633380632355042e36c869d1f423eb410280cd018609548f58fc1051a19040a4810b1f7a0ee411b880b0f86205441682331f8a0ff45288613053908ce8f286d91f5a081406691eb02ca3e2c0a583590c261c6414f8fd501460e9c9088f80821705247e086d90d3a3e847d68205018609540858fcb077e08dc40587c3102a08cc8fb83fb23e108ce06182550db23eb41028fa10d3a05247e0810b1f960efc11b88090f7e214c7db848f019a47ac11983990742479c7e28fd505331e4421a4233818609547e08fa102163f2c1df91eb1f6e123c36c8fad040a1a740a4823710121efc41e83f50ece033441183430e06202c3e1881510be0a3432089611a1a08b418c8027008a0134024865d1f023f3c7c591bb014613bc14f8605237a132c2c88fd48217030c14686411f821b6434e80cd23d63edc119810b0532125c7e283991a1a08b418a804523dd0a6611986d90d3a03348f583f107420a621f8c6111a410a6673f80c3051a1904085865d0d461c3411986d105321b4c2fd91eb019a1b6434e83f10f450a662f787890c561be437b84bb062a1572085c2330292030c7e0810b0db21a747d08fad019a09548f58fb71fa61a8414c83f10f8a1efc3ed88230682047c3ee87c91a411f767e98fb70db21a747e080c304660a6406682551f5a3e840a486a10f8a1efc4118341023e1f6c8f583f1021618443e4c21d073e3e2c06e87c88f8b0814404881304721cbe003829e8c23343423a8fba87e30e648ee8d0d08ea348214cc4a31f6d08ce0a48fc10db21a747d08fad040a033406182551f6e08cc7e986a1053208e4003829f10261efc41184a10db2030c34e80cd04aa3edc1a082d502623e0214cc6d91f5a3f4c3508205019a202c3e18815147908ce061821902920a347e086d90d3a3e847d6820504aa47ac7db865d04660ed411b88090f7e208c14c8f8505a60b547e28f811172050424b812508ea298214cc3b50186086436c869d019a09547db83150e5e128400d91e284671b6434e8fad040a08cc8fb83f1053234421f8c0c304321b6434e836302a63e2c146865d1f82033412a8fb705a60b543868fc51f0200c424b81cd07e20d0491680ca8a8b23243ee43f19f6e04946218f848467030c146865d043205247e086d90d3a3e847d680cd04aa3edc40988150f7e1f0c411880b02363e141698fc5092e0d0c3818c4282933f0436c869d1f423eb41028fb70c1a18441f88545076a0ee41198fbd1a22204c40b87bf0f8e208c3e28d0f092e3f1416891cd1f0205240a980a3001e00c47c54d118db23eb410280cd147b28f414f4d0f9f823e842a283bf1f960ee47de83b501860fc410c86571fa6193c36c869d019a09547db834306821c0c2668c43862a1be431283648a8b0fc436c8fad0a8a28f605191f48a8b030c1f8821904363e8432b8fd30c9e184430686031f82042c36c869d1f5a0814066825523d63edc8e5829f1f7a204c40a87bf0f86208c41e885f101608d4000805100ae3e143978fcb091e15141a183f507e63e2c38187670332054c0bd91bb004a163c27784b924011cbe08586d90d3a0334061825523d63edc18a8d6d09420d046b8811f08ee044a2a2c1590db21a747d6820501860954066860d053e204c3df883d1f8247ac7db848f24490fc67d086571fa6193c308860d0c06030c14686411f821b6434e8fad040a033412a91eb1f6e0fc40138045009a012410e8f8123de3f3c7c58d0d01460c548e5829f1f963ef4409848f077e1efc411883d10be0d0c1fa87030ece46ec27784cb0b1e16447d78fd487e3183c061828d0c821b6434e8fa11f5a081412a91eb045a0fc42a28fc5073205947de8f8b2396052c0038d108a8b0fc4061828d0c8208b47d086571fa618347e086d90d3a3eb410280cd04aa47ac7db84970a8a0a7414f91e7000e02947e582351f0a0c544048d131a1e1efc23b8823107a310c1a081e983d20fca2a2cfb71f82125c1f880c3051a19041168fa10db21a747d6820504aa47ac40988150f7e1f0c41e880b07e608d400391cb1f7a0e7c8d043f18db21a747e080c3051a19043068fa10cae3f4c11683b91f7a0e647e28fb7092e0efc7e58fad040a03341f887bf10260a7c0528f85062a12cc68944378bf61e8a1f8cfb71f82030c1468641045a3e841dc8fbd07323f1424b83a11faa3f347c5810b0db2) (ReplayFast.packedGroup 6 0x3f040068f931f6e09ac03382870fda184c34e8caf1a42137c2508f3f05b202ac7e28953100622cc3f58051001225840a980430049184e26691b51f0913360338fa11a421fb426f87fd118e20247e0800d1f263edc135820105ce205402b8fad0472195c7e986ff015e3e0425191ca80cf34843f684df100622cc45e87ff119222ac3fe88c710263edc7e0800d1f26080473f84cd1f960f3c3bf8d1d10be20ac6b882ad1f0a3eb40528d17053e3f4c302860d0c26199c129824d2356006c033828f0df60dac31d855d0e3614847ea86cf0f1e347a68ec4cd1f9634843f684df0ffa231c409800d1f2608041818311061e34747d64d7180c635b4147824a8fdb1fb47db44cd9f823edc2478d7105b613347d683051f0a472c8ecd1cd1f01472e6908fc1001a3e4c7db826b2395473635480af059e0aaa266cd7105b63f047db848f1a4200347c9826b0562137c3ff88c9104a0d0c1a091cd062613328e6d1d91f6d35c67e08fb7091e34840068f9304d635c47d682b105be137c3ff88c9104a0d0c8e691d98e123f4a8e6c6671f6e35c47d682df1f82123c0068f93056209ac69084df0ffe232441283430e0647f279fccaf198610e46644d719f823edc2478d21001a3e4c1358d71236a3e1479f80af1f02472e15f812509be0d048e2d22b0ffd35c67db82ed05d6489a6b6c6631ad91f3e3ce86430dad137e26f8fc51f8200347c98fb704d635c43e744df9f8200347c98fb704d60e0426f51ab9f8200347c98fb704d61c0c3868fd10ede19d28d0c6670df1466605c85f481cf190c3d140e381c6004c0734fcd82ee06641fb4faf8ba206ba3e7c00d1f260804108820f0c6e1f3c7ea4d71801a3e4c100839d07363f547c58637006a08526b6c06304a534867e0800d1f260e1c1c48f8b18863f5268fc76b0e551f1635087c49a3b3f4c7c28d178d420be4052829e89bf00347c9820109bd205602b82f30402205411c86030c1a084451e8a60902b0804404880b118e23243fe88150422181453044df8f92083c26f8fd490af22cc42b4d1183ea2b0a687c1f5156d343632e86f89887054c1d191be94c30294179829e8f8b0bd432b87c492c300347c98f8b006a3f041c091a112c128f68e987fc90cb227c4324965a4321ff22a4c0e50a7714ec2a485f492c307240b148c196fa07ac55e48b982a6010c0ba44e789ce0092456c4b70b22132a454c2010562029414d88171186200410b47bf85c202943df485f8c3e1894129801b06d5214e35091988eff0b6c3bf882b8032007c129862106d51dfe16d882b04a6006c031836b1f0a1894170877e90570b6c30f8667055a3f4c1718fac8fdb00347c987db855e0afc15887ec8f9f00347c98027007200d47e78f8b0b32054c0be44df8c8600347c98027007200d40198fcf1f163e0425c859909bd1f261008637071e08423e3c0a1024a032a3e1c00d1f260abc15882ab1f591efe10082b105351dfe1568fac8db33edc1f8c26b1f8108ce3868696843f00347c9810b86e23f02066c06704a1030e02586ac801b3edc0618255019a1b647d6820502160a047e08fd1001a087c1198fc5092e0fc47e583fb23ee204c40a87bf0f86208c1a183410e0e3f4c33382d51f0204947c2831323fd0fc600683f123e9184638d836487e33edc061810b1f8208cc7e28497043e0a047e886d91f5a033412a80a30c22204c3df882307e1184610f80c3001a086408586d91f5a081406691e5053e3ef435083cf06c60d947e9801b0c42182e188825284670b4c006421f801a1b647d6823323f63ef490d821f0db23eb47db82df1f96030c119800d043247ac6db847718c20a5e0f38bca843f3edc2508fc0801b042c36c8fad019a47ac00686a11fa6191c10f822d008a47bc1898d0d052e347a10fc00d0db23eb47db821f052e184210fc10b0db23eb400686a11fa6183406182811fa23f04066821f1f8a0e641d38fbd1faa182c3b683b70efd0fc6385834285331f3c460421f9f6e3f0424b810b001a183430280c305023f447e080cd04aa3edc3858343104e1f1c3b788ad0ce90036061810b05023f4400686511fa60fc47e282990f92087c1d087db1f950fc6061810b05023f4400686511fa603348f583f110563434189896490570fc436c8fad1f6e0b7c1198a611f950fc6006860f0c06030c08582811fa23f0436c8fad040a09548f58399074a0e9c7de8f8b1faa052c3b6885304660ed41f8835910561efc45488b7117219ea429c0c302163f041408fd1074e3f543b683991f7a00343288fd3019a214c3bfcfcb0622345c3bbc7770b5e1dfa429c0c31f821b647d68205019a09548f58fb7091e479c1db829d07ea477c409400d8db23eb47db88531f8a217c7e582df12c20e640068fbc92c3030c0858fc11f6e217c7e586d91f5a0b7c06691eb1a1a08f468e83b71f763ef242fc8531f8a042c42f8fbd147a08cc1da8a610c171b647d6820523d60e941d38f8b1faa052c38c860b12c1298608583d101860a047e88fc1019a47ac3b786471a4a05948d891a115ed28f608588531f8a217c7de80cd23d60034686830f12cb47bc022920a801b030c08582811fa21b647d68205019a0e941d38f8b1faa1c6431789610f7e204c451829f001a18524b0c0c302163f041408fd10eda18bc12a91eb115222dc33c88b98e5a13bc8ec485f879e))) (q (q (ReplayFast.packedGroup 6 0x1d7c8d8877d0c261de403e80850cfe1d0439f84ed02fa16342e2459b9a6e353c2cd878712ce34ac3ab91030aea351428d91df1a261ba43e8c7d10f51477e0c48601020207640e081c31ae206ac8ecc1e90279440e6958d371a9e166c0c4860112ce1ab48e58d1308fa08c40ef910301f6092a8e5c1890c0204040a281d900fa02140e08516a3670624300810303b207040e18d71236146ae0f38c48a06f40dc6a7474b8b961d2a8d2c54f10f6219a8b3c0d9004916562c28594a06f1eb46a5459b8312166a7eac51b0a65166e300844908ce077c0808d1289a3166c41f84d10da532ce27084f892c317244b047cb8efa19842e2400f801e227c3e5474b8e9632ca7e9c63b0c55167e2c385f90b3d3f462e7808d028e051405580e5008e010c28785c10355222e450888a90f7234c43d433d867e0cf452449618b0e25827e7c58502c21c942cb483f8b0e20fa1d8c58707613f2e2d885c30ef13f062fa86b30d8614a27dec75d0cfe1dd27d6d0d9206e0be48744fa183ea29127c5cf8b0ef1258639f89609967161c2fc8cb29f0b062430081d9036206b407a8f849f27439c13e91b29f171af435988d09f0b05ac6b84821916a208257ec1f315f90f5e29085f487ab0f542e183d69f03172c0d64f3f811a21fa6b8c08500fa0092690c1bb1a3b0f34660c409197f20dc65ec8cd109132ee01d80e0911b234c44685a68b3f172c2cf487d916a21f265cc74b0bf21e8a3a9c75307c6469265bc43b09651ab666086ad0f5a32f265ac34f036532ce0b9859e9963467c0124b8d8ade1582571c75f0ef11ab63568ae303e62e32657c641044d2546300847712a2016c0ef49518c0211dc36c83f103820092356c9510d5a32fa4a8c7ab19811ab635685d10ef21d6c3bb865f0d5a1ddc66089510f5e32ec61ac687144f1acc31549618bf2167a4a9c1050ac917ce2f987a29073231441c48d18eba1d6c31548bd808605d4443c01f01c9221617c915490b3161c2fb859e90ab161c2cf483f899e166a409c5870b3502760a983628137026c008809c8467197431d82328e8b1cdc3a2862a8d5b1ab46604809869e459a400c5d103591cbe1f083cc8db3180423b819503b5184e2e886128d5b2e343568b8d0db207dc65b46d9971a1cbc65c86d90ba225443008189035a06c40b8816d03ea289c03e80250fdb070c07a81d88e5f32d45c6880919621e1c397872102c22004450884f0fda30d4256844908ee06cc1a78cb290131d043d58cbe9003161444585968ff71734345877c8fdf234c46847ed83ce2e32397c72f19721cfc3a384468fc3138c28a47df869e0e5a3edc4fb0f8b22143e1c8cd10d11cbe5c685850e421cbc2cb87c50db11cbe3e1872f19822e342c7888311a6211c0f38c3503e62b8c2e88189171a103c0d681b1075200f4658817d02a2076c2248477196a32cc0dc8787069e10223e2c15902ba2b8c34ec5d10d391f0e5c686010db11f0646288868eff233446a472f996e07dc5c646d983ce30d2356c1f315c51a760c481ac8c2706340d646098e661cf431544df91421fea266c74708e717243bc43f18386076a109c03904250ec62fb84cf0b390d4633586690b89033633580cc8597187c10fc05f049d019e0068f931f6e1f6c03341e980860392085c8a10fdd019e10f835105963edc0858fcb05b6019c7de800d1f263f041db826b091e0ec43fe87ff118e232442c883f03d211ca10fc067043e3ef21a8cfb702163f2c24983511f810f1631d869486a33edc16d80671f7a00347c9837104d60d048e283b085973edc0068f9307e23edc0338fbd06a23e040068f93057e13347db810b1f96019c7de84011f5a0b2c1828f8506a23e0409280a1001a3e4c01982bf060e3f4c1fc8fc505b61ffc40088c9118620943ef8345019e1c0c383852b0d520b347e8863b0da50d460858fcb00ce3ef420091cd1f590b2e0858fcb00ce3ef42008fad1f6e0b6c0068f9304023e841e2825705963e141868fd30cae08dc40488c70ffa47640068f93057e137a165cfb7001a3e4c7d0825700ce3ef40858fcb078a0fe47e284011f5a0b6c10080e900ae0c7c11a86af1012202c46388c90ffa1f0430983b106a20b2c7c080330142084c304800e859702bc16582aa8c2700347c982bf0f8602bc7c044df9f82019c7de800d1f260dc412c83b08217042c00686d91f25042e0338fbd001a3e4c100810b1f420c0c188830f1f6e3eb47e98f850562345c40b88c310021332085c0671f7a00347c986130216137c7d6800d1f260ec440a87fd1f0a231c18a87c51fa5184e26f8fad001a3e4c1588fb689bf019c7de800d1f260c2c7db8fd30cae215440488c70ffa137c15f91d889bf019c7de800d1f26133608583b1801a3e4c100820f0422009c01c8035006618dc7e78f8b1f023f542a386ac80cf00347c982011f823edc1358d210fda137c3fe88c71012019c7d084cd07623f2c3098fad06121f847c2461387623f2c26680671f4234843f684df0ffa231c7e0800d1f263edc13587c5102a48a21d8c4cd05b6019c7d08d210fda137c3fe88c7102620247e0800d1f263edc1358201077e0ec411b82351f5a183439744cd80ce3e843f68d2109be1ff44638fc1001a3e4c7db826b0c263eb43e28fd30d3a1ffc46488251012080425083430e061a8c26682390c9e1be2266c4cd1f0a) (ReplayFast.packedGroup 6 0x4abe59b834f168122be3ec88aea55b155c2be45518a361542955c32520194aa608081dca54f0d3c2308cc10ea54a9623c810103bd4a8e23c81de90db13844364753830a1d4a449c85111254a8631286d2a53f14a42fa45938982164a3a9c4610ea50e5e41a8396a233405415c9118a53b0c34152527d906a49f294dc68f0aee144294cc7b30f5a3852850c7ad1b1d3fa67f49299214244341618ffaa5330ac415f82bd2001428615b82b920193fa67f490af1fd60aec84d4fe9a5323fa416090a0a5330ad41598ff0a52f0ac415f9006a52b455c80a82bb2231315694a8c5508e2119c6364c5598aa11a46bd5295a52a118c2378c56a52b11ac22f846d19014a4e0259232a52304140a2528f8cc2197c2e2528da51a15723efc4190fbd4a3618a855aa5171ee465352898d861b1407052878c8e0b54116528582060762941c7b90f5a375a940c601090949fe260859491170b3c7da4835911620d293ec41d0fbd32fe0c1834f08c61d5c6958cbf079947a68f48824a4f71d7c3fd52798cfe1dda0bfc7f5109d05e60bf801502f149de2e6868b0a1949d63318252a4e715d40a0527180260252937c4750955355e088856291771aa445d4d559aae1eb46aa526d808248ca935c4bd0be949a63d58d68a4cf13048c252658c86478e351862a9137226c43284c88df70c4c37d519d8d221df281bc855102605c47d0c64509b504260e1810903b1353e27685c48b27164c444c8890a69353629888890b25352e36186bd09b5312605580dc9757138c2ad4afd831a06c2522c5d50a65259e6248fa11a9e35345d591e3206e2bf44b3868d24ae49743bb875d0c1207d48ce8d4b1489498e28d88949f432bf45d591e30352022c7d05261808e136292fc5d123ee495a92ec68d1a25496e32484dca4b317447c5454d89c2153292bc5d124ab1a343be4d4b81160a3a6a4c68d0eed043632284dc820f041c08680249893352462487b91a95494e04581a89893312452281f51755312657e85d124a631240c48bab24a2478a929c1e71755494604581b08d131a24315464d8c9a48ca927c5c3036149360c481b0a497138c2be52498d461b4a923c05f05111f6e26087db0b29491602384daa487057c3938596a483010404a523f8a6621dc3f9523d80b6025291dc01b02e91fe643e87f8a473150c07052378a2648d62df877ca463010c06e522d8ec20d7c38f522ba33e0382436c5a710da13e27d5c62b0a4a1bac2ad47c5803e05d227dc4fb0f8a164a0c8c1911f551aae01d80e1003202522acc6ab0ab214a2914c4e30ab9413e076904ea44f3ef48fac8c50f4547ce291854a915713842a748998cea226445551df80821362458c0ab01c9065e0cb88b0a36f1e642fa488990ee22228cac4c123be16527d5c35d02ad30d63908792971b46548e2834a95fb2bf45d54a61831e055a007c00f1135254631f84da91b702bc07248d38d5e0aaa466c04d0c9a08b22a6c51b0a992326290855c918f1d7c12948c38c7e135a45ac75f0ef522ce01e80410b39018603085c489ab135440948b183220092454c67f1869229e2e591f289a3161c26846ef8d461bba452c19512a1228e17088a89143180446d43918c0246da19ec39123e90cc6198833c913f17fc5c642138c72084a44ec20314c121761348faa846b080c11a4359840e0d621abc20706ad0d6e103835a8473080c11c4237840608da14fc205053d0a6e102829a853b081414e44c9896e1322265c4b7099508461008210842f080410b45978b0a165a2c9c5850b2508561008214841f0804107405990ba0162428c85d10a1225e4508896911f228444747f591421fd23ebc8c30fad210646188409133232444c4861919221823ffc8c90ffd21de45a8876912323344484873919a21ca419c8cd106522564698894908f234c423485b90b622c23ecc89f0fb1210e45988428fd722cc3f54615918e18523f2c8c70fc9185645186149137229c30a4899914a18522ecc89d0bb1225e44d85d8912b225c2ec4891913217622d3c8910b4d224e44a85a6911f224c2d347d3911e169a02cc7d300b14896329823b840608ea41fc5c70bee20fa90ec18903b534de2e88d3687e318041f84d17840a345a8dec3a12379135e25c84d689bb12e426e471f8b161c7a0abc58d02ad168e2c385a28b3b161c2ce45a18b0e1682294c4bd0a51136625c84d889b712e426d455d8bfe1572276c4bb09d9157e2ff855e8ab717fc2ad45618bfe15822b1c5ff0ac5486e0c691b083bf18040ef41d98c0207620edc60103b546b630091aca403061c0d541e18c0207828ffc5cd0d161dd20eec60103b947f601d8092a3f7197c34c51f78b8606b28fac38b072642fa8f9c1ad036205b46b847ed8c021fb28f8c4ff0b8947be04691eb831221fa43cc8a110f11f0e270853109ee1f0c43951e78c821a5a8f1c59b23c547960c681aea3c735346a7c7ab1a9d477e3e284f4a36703d407d8024a35712948a048c58f161e24315486b918a21aa881c70d0eed351e31586090eb61dd2513c6bd144d35163a08f8a8b3707dc2cd482f918620ba2cdc59b15f9350e3af88498e821de22cdcd4f0b361ebc6a4477f8efe21222cdd03703ea29142cd91aa9a6f1d7c3be4d2b8f0e118c65a4d138e821dda2cdc1890b3602348d8459b92ce46cc6a381890c0217446a184e10b36)) (q (ReplayFast.packedGroup 6 0x3ab2420c5ff0e1a1bf21c8c5ff0c02046475682e11081079649b934f1d1e0e440f28c5526923bbc76c82af0bfe047c76d8289051e3cf409a8ef11d5a1c1c052931aa6af120477453559922367e0f38c0c98ab3b642ff860102323ab442082e11db521062ff860118be367c0758a5c872324dc9a78e8f03ca21041c88c551db218042ff81191d5a029424382af26aa0a2476d8f3d02560b8477886a123d14d5630085ff02323ab476d812b05c228a262ac5bd0b564d640d8439190820e442dd85bd0c0216ac0d68c55073612041ec4c558b7a16ac0d88ee31dce12649aa933687230e4461cc60118a921064208ed90c023b8c2408edb1dd2128416f8d8708d23162420ceef1db20abc2ff8601090e4ce4144828f1db63cf402f8ef10d420b8c38383431046474c68b829f1d5a027c08e41e5926e4d3c76c8e8f26ae0b5c77782af03ca0a2476d84a9061e0c447568ef1014a04ac383931a83cb3b6c77382db1dde0abc99c88411dc63b9c77785bb0b7a18042d58c39035a0ff476f83a31dea1dec3b68c3d146e07945ce484183323b8c243836d0b7a16ac08f8341035a209c61c884107fa0fdc76f876d07463bd29abc93726ae3a3a9adc47f1dd14d5e76d82d71dce3b8c24b933705120a3c11f935526ae4d6609d8eeca6af18042ff935702563ab40558114a6af279c0f1ca1903c6280a9aac08b01224d542a18eeca6ab17fc2bd8eec9877079c61d535389423b8a9a8c48f1dc54d3e49b82cf1d1d4d363d68a588d5f17fc35786670e014d2e2ff86af0cba1c029a4c5ff0c02310467e8cd501e23ab408c9347826e3bb29a2c5bb0b564d0e3be87790cfe1d1299fc85b10214cd602d8114926f086499c93350b7a16ac0d6893705923a5261fcb9f03ce30fa99ac2190b7a16ac99a933f268306b499cd34103ce4ce29a0c60126822de299fc3a51d3a24de99f8219126e079c9a0c601267b07cc5684937843216f430085ab036205ac0f3893703ea4cf4507533f843216f430085ab16f2244c0f581ed156e27dc0d8816b267b034c6b84c3783ce2ada572cc37171e078c572533983d62ada99ac2190b7a16ac99a933907fa3ccc1cf81ad1d963cd40e4933b833a2ada99cc2191873180461c81e7172947a68f48340a66f180499b5335893608643009335266f30ec0f38b96a66b103c25953338cce48ba998c709055e04c4990532f8066083a994c5ff0c024ca2996c2db0bfe180416f82eb1e5a3b04994c0b500c604727aed3291eba3cd41378ee2a65717443be438387060e1c8685329a6523d0c1398edaa65309ac13c8eeea64f079c62545a596f60f2e0f58ab887930f2c2d283c8a64b17342e88098a64702d418282a8a643028c98d46fb8d46199c38785570df54c7e8ed84db00820a3a98ec50323b54c6e35082e3068a47a68f4829ea3f347e411c4cbf87c232fa954c4792551075e0eb84b0a59b00ec09a92cca6332ecc0f98b06a62f0e1c1b990aaa5ff1a8c367405d80ba069497f53158b9217e439f8812a627141c31f804109b94c462e084ff035502ce0a880b300494c3e0ca847703bd4c3638c8a50a617010431f850709b54c26354864705921b4a983c2c7260b01140724671925619c44904ae1971607cc5704add83e62b6a565cacb170e07cc56e52e583ea238a7cad2e5218642641328f94a5cb4b9412c82711f454b967e1825b21e9445647081fb11f53e662fc85fb24653e367cc826f04c609ec7c64f99a22a09d412e8f98a22b4b947c750a7a16e0b0c80a5013a02644cc86682b122a5404e80982b3057a429a809d0b5056e44527facff5219a409c15f91529feb4c1480982bd1fe94c1616182c121694c0e52b81f517814c065d381f315f14bfe01e8098a5fb054c1b552fb8026007c0bb52f984ba098c85752f78e1a0f1297ac5430af94bce0fa81ed16f54bc63b7901a94cb29940fa8bd6a5df23a40fa891a844f192c11352ed808a0892629c46108be314a975c2b1056a42e46a69016a1370a4c84d52e9a35e17d2973c1f514e10206044808100494b961349090a1370c8484d52e384160c848484acb83ce07ac56552e1a5c22fe41a781e717b14ac663392b118e54b860f38bec97f3079c5fc52df83ce2faa96ec01f02f92e960f98ba4a0f72ee40f98b0ca0f3082c82ac3df217140268049079217a0e2c82a507987120e1c83d5009a2ca41e41c990b89fdb4b747f682b120114b7615c82b521554b6e7fe9109057e427296cc04302f94b5e06481cea5ab07cc48d52d383ea2af26eccdd90f56376a968c087028d4b3e8158769204d4b3605580dea59701242d152c9809201342ce52c783e62462961c81325862152962c8551026054c961c04b02e9064e2e081930aba4b0629380248763171c1d847d188da1f4295fc043008e16723e8c6e909c2146c3e851b3a56a46ca943c63b051546ce8d98517a56a077c0ee81930a2d03f607b80fd004901fe043807f00493536022928690eb02ac08b486b8cee216c40344f5898213846a6853110ea21ac3b484f4a57b13848ca84f510d221cc95dc1c70a614ae627580ff0ab94ade0f689daa537023c94d52b58382063c0ed52b38f562dd2958c34f18f94a9e2bb814694c307045304835837610743c292a68ea711840c28753037620ec26f81d28fbf165c41a87de9f9f18cc5c643979f9e058420d834f072d) (ReplayFast.packedGroup 6 0x17fc30082db0c5a02ac08e811900a2018c08f80750332205416e84cb1e59205678484cb90820a2c99c439180060a6c0f2893706da17fc30084cb05b20e4416d862d015602a408e8e7300c60b74737462d85b617fc3028f3d0c5a3acc16e8eae8c5b0b841738ef88c0b3cb41708ec087230abc3168f2d1eda3a0c0548ec1014a205408f849b068247a441386050721205615780a91d822054784803b0bfe18044298f7b0c6608443fe87ff23a620943df83fd07f63d447ba83cf08fe121c1a188658e064bd47bc485380be0a0c04b85091ef102a62ff8601015118b62ff86011082214c7948e810c5a02a475f462d90823dac2ff88151e0e3cf4188862d1ee6208c1fd91d30f7d214e2ff863304221ff43ff91d3104a214c7398e7910ca39a440a87bf1cde0fec79e83111cf521962ff88650e061bf40338543026e4ab2432c5ff0c020d0c1a2848b023e39ec18a811890a718cc10887ff104a17fc300862d10ca214c054c0ab015121962ff85430e1e04ec2be48539e4a3af440a8f048c5b1a8c2ff86670dee1c0c38783ff0685132e001829b03ca0abc1b682cf1d52399c4208ea70c6608443fe92190996141e2838e91060e1aba283c5ff0c02194c11c805100ae3a1c05a830d0239132e2ff860105b63cf474882e71d0e02d426544db892e3d7a265c05b0239123e78393471d7d000e75182cf0005100e77f83031ec90ffe24d8f688747122c2478f56814f126c77f400386da079414d8ea31d8e0abc74280030ffa201490c91d310ca1f6426d85070072029c1ff83a30a86100a1d1c5ff0c023c947b486a11a2e214c14f8ebd1ee2027c0038c5507463c12201c5ff0af2132c381811f06890ffe03585ff0b7216ac277850f0a26150c389857d023e04dc1a0807700a6126c75c40a7855e141c01c86391d8e0ffc2778707014d0ffe74282af0c5a0ffc2a180db080518b61578e85068a047c20184cb8bfe150c2bd44038bfe18047928e7f0d42345c14f8ebd013e4cd21ffce850bfe180438185791e4a39fc3508d17053e3af404f80a9826a4cd2053c50709de132c26485851d0a17fc31686a11a2e0a7414f809f000e02a40538c550a6621c444a840307fe3d9475c8eff1cf20c3c09a805b022d18b67398f290a123c92283c5070d423c8226dc00306da011c2a3864509b613bc316870710d5000e1b6820f00060842435ce850c8a011c2a384db1cd61a843fe91d3053e027c06f811f068221ac24d8f6a90d74c2c2808e7e8c5b0db427787071cd61a84016862d147a083a383c6330e0e194443582108c5b13bc742836d005a083c40288070fb2216c31686331d571c1c32886769d0b17fc30082db05c60ba41778ef91d66018c055811c8c5b18b4735cf290a023c92316c4ef008e0a7c04f800700ee047c06f45078bfe18047908f6705c6345c14f88531d76027c0038f6f18aa3c0c1d1c063061e0472001c6370c6618e430386050c5a0db40138003000a00b401a8eab05c60a7c40b882f0a0e3d9c7688f7707463d3c1fe835a8a0f151c26d850701863df49858e848a0f39ac2838ed29d8f080415788271046470c8e98213041e084400180350c5a181431b82cf1d560b8c14f4eab9e423b1c79885470b324a4a751c29b03ca24dc157836d1d3a0b647a08ea30e06480c41391c31d1b083c74682109d473d0474e836d1d56084440287ff10ca209475184971d313a8e2ff8341023e3a942bf857d0a7a13bc2958ea3007213227a0c2db05d20bbc74893291d0d3aae746820f0ffe2094384849d06860b6c7a04e8d8c6e3aac3198ea70c723a8c01680351cce4d247464f418bfe18041a1834b05de047c08c8e8685fb015c17e8c548f931804240429b85360794157836d0bfe180474b8f391e76428478787c90ffa48648e9935f1e823d1468b8eb50156047403180511df60bd462a4f418bfe1bf43878f40a6bf4d7c7a28311062a3bec40a8eb4a6bf0b6c3508d17053e3ad4003830f18aa3bea9aec4991e694d3e2308d8e85370a6c850c2cf1d2d3d0e16d8237046a195c02b8f45061a3ad214dc1e5055e0db42ff8e971e723c3c1fd87c90ffa201c90c91d310b6214c7a288410d463d0c319829b0dfa3cf438087031df6193c33a82f121410a6e16d829d0536183400380a504723ad41898efa8f9308042dc85bb0b7a16ac109820f0f923a8401a8f470a8e030c76553498b324c4a9a3c05704710e468e1821083cb24dc747934f03ca0e444208ef0a3f338dc777c7ab1c69210632e85ff0d461c3437b439187220b6c76c82af0bfe1a84777848708723b9c76d93471dd2210475680a523d2047c9a44841890e1a8416d85ff0c0202ac1878ed50cae21048f48341000e47e29a3c6db05b617fc300844910a60c7418c91d30156018c4118115023e0d02777c3911dde1b6c2ff8601063a0c640558063268e04529acc1a100e93bbe1c88ed91db63bbc1878ead014a0abc384812b26353bbe15783911db61b6c16d85ff0c023b5418d8657015611fc38483b5046e486441183451083047c08a805b026639b21c8ced91dde3b6c4208ef10c02120477482e30d421e9c24a83909ddf121c76c85ff1db621047788eef26933bb42a187130af93bbe17186a1055e17fc300811f01a647a41a08007014a209c756880d023a018c76a8c558cae08e21c8c2af0722047c8f480a5268e)))) (q (q (q (ReplayFast.packedGroup 6 0x16ec2de83db073a21ac7a3429b85360b4c774429b80060a6c7ac44819e0239ec238c66300be094214dc26b1e75029e0018601014e10e4240829b08e218b214dc601014e10e42408003102a0a6c316c5bb0b7a0d6c316839907b120563008bbd03ce3162238c60105362054238846718f120563008c9108ca3812176cc8f03ce302a053c815014e30e4001825518b618b417682e505be259477e8f091df209e49a58f0692cb0bb44b2932c98b7029c9404c5583d62b2240ac0a72502000c05388150c59029e25980a68f9307ac5c440a78f9231541118c390006180424082550b7616f41ec80a706be3d6413c82771ee639ec165864e98af302c0f98b508f9316ec2de87c907b930e625987c9187131561ad8002987312cc0538f3a81e703cc3dd88538f623992079ce3d0f5a38e2053c6010536214c05380f292cb199c12648579b5e20663dc8daa886b1ba472743fb9a2e206442b843507f60ff479d83cf1e6524de031824a90d73d8c12f8f0a90a721ac14dc29b10a521ae30080f318f211c470248658f5636aa075c5ff0c02295c62d80eb1b39214e30088531b1e117462b48538c02113c2288c5e902b180461c8c5f269e3612316c2551e763d6412f827704f218b478047e58f56365a3dfcee71e72095c77f46af807a025a327c66309150d6e7ae835b0d5e193c79a435b9eba095476d8ee304be09dc76a835b1cd91abe12a825704d609b477e835b1ced193e12c827104aa3d7477d835b1ce918b6126824b0cc6017c740460580be092a283ce850c09100e7ab8f390806097c77f440384aa3ce47ab827704f239e47b5835b80be0d5e331824e81433ce43c88f468007000c05084b285fb1eac3d68d06853b1eac68440a387722e4a001c0a10a0e0e8c31685070146028400180bf055e0db416c829d06060c2c184835b0c9e0d5c24b8ee71d720bf420143579db60d5c4b2932e8c9f3b8c75b8efd05fb4cbc4b282fc853b0a74283462d81421f24283829d07470e8c79c84891e69151611e823f25fa18a401245078b7a16ac99b84db03ce07ac0f68ac324a2280a26dc5bd0c0216ac5c081f303ea2b649288a18899707fc4fa448f8c02123c24ec45d08ae1144636448f8c02123c6f1844f18ed123e300844b08aa320214ec0a1053a3cea245c24f003a18aa1adcf6d09b63d12051c219266e180410c81ef03ee2de2050c2d30142028c21c80030c023b6c1ad8ee909020c541848ef126623b621adc0a31db6124c21c80a301423b6c1ad8003266e0b3476c93311de221041898288880311bc2318c7886b74d4407982df05da0b9476c8ef10d5e3b52079c6011b0e31642348d968143000c051848f1d5a028421c82af06da180476d848b02621004000800500623b0c9a983a907360d0477a8edf104e208c38c882f0fca0d641ad80f3076a11849ad448f8b7a16ac10c83a52681122e051843900060abc7568edb014204c42009353068220942a280cb0b7618042d581c71d860ea47718ef50ef21dac22cc1e71919100630082db05d64d5a1c8c05518a90d5e300848108fe0c0c1da8f431df50a7e2308e048523033c0fa80d0814f11942338c908147000c05381e501460a441b682af265e20143f187fd0866474c90c803308720e4414f80cb06ae071c765435786da0ea41cd8f351e8e3ccc20083b70e320d5a14fc0a323a648642ff8601023e048c75a811905b60a7c30686a11e8a0c4c77d8f35077e08da0f2c2cd1e1d029e1b682af00064cbc3ff88250872029c1578601059a04c40f28f2d0e120d1416d82ed09023c720f2c8411e520794385834483cb17fc30082db09023cf478e82e51df1029e1b682af00064cbc3ff8825100a1f8c3fe91d3006610fc0518459014e0b7c0f240a781460abc99787ff104a20143f180330262029c384931a814f028c2ff8f750d46029c16d82dd1e7a3c0222cc00301460db4157932f0ffe209440287e30ffa474c019843f0872180424082db03cb4cc414f869f0262029e2ff8345019e1c0c29586cf0c2e18ec37b870b1ef5000e1b681e5000610e416b80a687233c3c1c88f3a814f0abc74687ff104a029c1668e94814f3a5c15785b90b7616f430085ab014e116474f848105b60d0c0ff834488b30b7c2498342872318049af84808537180422d8459089a3202053c7091d5221043858ea68007079449b82af06da17fc14d8003072200b410787fd100a1ffc90c91d30fb22094053848b1d522104753850705b61bf43878ea4891724dc0f2829b00060e441b682af005a083c3fe921923a620143ec87ff104a0b3c05343ff80aa08ea14ec49d1ec9029e0168201055e0b64265862d0f7e0a7442083ff014e04a475f885d1d5d029e35188410bfe0d041a287030dee193c247885d014d0ffe157848b06820d143818815026e0ffa245c5ff0c02047c08c8315102a1c0c38783431ee2122c7b448158c0217fc055811500a21a8c37b864f04723c142a192ac853b17fc3008f6d1e12015411a8239076a183414e83fb1eea11fc24383410686047c43247bf8bfe18043df80ab00c6045408e811f06260c3c1a08f6d09163dd23dfc601102a3db476081290f7e0d041fe83fb090e3d447ba83cf08fd20562ff86a30cce1bdc381870f068a04a475e462d8bfe3c6479688411e52217477c8f3d06220c4c78e8eb3091604a41a044cb80d6) (ReplayFast.packedGroup 6 0x1a544898917125624b4338832d228e3ee413290e69d0b12e425d85cf0a253a060e88e7f1d0212ca741c1e703da2372740c5d109724c5400b802300420714740843b02fa06b2740c4bd0b1216f42e187790f2e1e7c2fa4e7f83d6079c47b4e7b8d1a0a3273cc43d096539de00b80211ceb1b0c072497f8972260498a897e9ce712e425d808d0b9e143a737ce6f0f761ec44eb4e6f935e1eb44d94e6d897212ec93b4e678c561ed43de87af1cce276465b89b29cd7079c4a74e678c561ee4733459d8b921672734c5d10b1212ec3af818d0b89399e3d787b513b21ebc25c80170046275c49a931502fa079c0f9894f0d3a243a6cec90703e6247a569c5cd233928f61a790548baf269c26089aa8a4f03e4293855c8b333e347ca44078b321372202c4070bae1012344c6850d1121ae05a929c8b4b2b4c0f98b7a814f000c053886b0d5a18042d28a3d1cce36744fc4e678c024bca6cec1e714211696001886b0b49141e2838f0f1e8a0be475a486b8bce473440ac81510d63c6415e8ed890d70acc43548159e723b6c15b8f0e814f029c40a426d80320372053c26d014d169630085a503ce07cc56945a58c021692136c26d06b63d7493784709b0f473418e45398022006407044db86062052252c0470c8a14e2136c003094a259c13685e709b63ce476d82b7239a3c3a26dc003094a259c13685e709b63b9c15991cd1db1136e00184a512ce09b42f382bd0562473478c440183da279a1d1c6f10dda18aa136c401094a0e8c2528a3d04da07b426d4401800612942de85ab0c8e08a4024840098f317fc3008c6f8022004c08e485790ae317e3d687af1b4d316e6cb87ad1b2531664ee81f5156930e60f381eb256d28f62de85ab24a10bf617e8d0a92cb397c4aec7ab1cc1222e057888a90bb0c44146420384062172451c05f012521ae1588ee6905f02bc152481b8c821f1e0228228894b12942538f348c5b198c12645e78bce3a5c74e82bd1d1d179e2f38edb05823b9a303c26f057e1ab22f3c2bf05863ce22f2c7b11ad5178e1d487788bb725746b844f5819213d2247c641050a120601f822888e30a0c23843fb856a4c82136c6011432079c50142178f62398a0f2c1eb122106460f98ade8187199c12840a7814e030c76d82711ce9030e13b826b1cd9029e79a8ee304da39da050c509012d00c60f38bde800b0c0c2554003800a12cc00280a7000600c410b80c31e76064405081e50756123a0f2c0a10c0211fc79c82551eba205431e824906060f3c34a8f0f1e661b141fe92991c010646300803101863cec23f80051e72085c0538003055e0db40c8881506060c3c18883cf1e1e3ad47a28f3307fa0fec3d58e04818700c40018481018606443e340c38bb6000c0188481000a029c12a836d0bc63d7440a824906060c3c1e783ad075e0f1438986c7018607943168eec8bc7176c00180310902001410b80a70bce178c30082210bca091c181830f091e0b5405e83a302d60a7c01245db800600c42408005042e16ec2de85ab07b2181c1cf84008903180423f84810bb506460028217006216ec2de85ab0bca06447b28f5907b20e7c0d68ecf0392205e0ce8ac28bcb001410b80030b7a16ac2f284008323029c2dd85ab048e0c0c18781910ef10a7e40b8940832308842f385e30b7a16ac1d581ad03220a7c40b802505aa02f240bc1e7123d1f1e00282170062029c001836d1eba2054240860706060c3c18883cf05b20ebc32187470f8e0eb402185390c5a07923e3c005075e1d047738edf1de23b6438483fd23f2265435a93448c5b09ac31c80391eae3c5475b8f4b07fa228a303cf5904d63ba21afcc090f5a3032050c35f014117962dd85bd102a0e7c1ed448184aa180423f8f3b1eb2097c13b84808bb73d6413c8f72891f16f42d58401835a0e8e14f81e7052307ac56140f38cc60942050c0a101e5085e10b849b26b9085e79c84a11ead029602f805b063500c600283a30062112410b829101490d7e2f285db0f450a4605385bb0b7a0f741ec824906be469a052c0310892001400185bb0b7a18042d580a5191e2e0463c84231e720f647ab826b1dce0e7c0d6829e814b0a443009354800b16ec2de85ab087200142248031014a0f641cd81ad053e0a446cf429f8c022e0414dc1f315b10a4623481e717e5085e3008995136611a44a041e58b7216ec2de85ab1dd63a841358f5a814b12442498f3480631804247803108020a7c6484031891e18046378ded08d2377a002c29b000a00c416b8e9680630a6c0028003006209ac16b8e9880630a6c00282d305ae3a3a002c2d30c0210e423f83b5014e000c15780050c5a0c3c1818311079e07940528ef51d5a3b6477883a91a2e3b0c40d80310fc6071c3e340a580060abc1b6803304d63d2c7b18eb71ebe3c541d48d17014a3b320f2c2af06da3b6c7998f4703ca3ad47a280330752345c76580a5902e052c8e1882f042e181c1ac400585a6180421c847f014e000c1b683b5055e17fc7ae8815061e0c0c18883cf10d625947568ef11dbe3b8c76c80a50e3209dc68b8e6d102e206c41787e306b200141488eed0a561c4c284857892cb00cc31b826b042e3c5475b8f5f0ffa474c68b486b9db63c3c75a8f45006618dc68b8a3d042d205640a8f351db6096477d4815902a3b541358efc902b097c12b8ee28c5b)) (q (ReplayFast.packedGroup 6 0x45a768c2a71da20aaa1bbc377217a45a41c0916486ef0ddc868837122e90dde1b783772189491e1a783df21d548d61ef8231069e43aa51ec20b147912b623b84ac9ef71d743ad862b0c123dea914c5d10ef1481e02b82e70471480e02f827f0131480685690c304c6424a82bd05706fe43126a7c3511a9d47e60a88174a3ef161c2c5874ea3d317040ec4f738de63dca8e1c18903bd46be5e681e718c54206164920a9f2b0d8c1b2801b0c42094a7c2d07d21020e3c82b4efd9f0a070474746b18d620aa2703ce310f5e38aa6f3cded0f5e379a6fecdfd08d2113c7144dfd9bfa11747034e2f8f7a395a67bccf70f621edc72e4cf79c5e1eac718474399ee1eac3db8e1c89ab3e543db8852893b1d0c2e484d4889712742254ead826a3ab242fc6b11df920ae1e783031056217c1564fc19eee3f0281bc5f9206d176e04585da8a8b054c2a247d18eae1f420c9c18f0325456e2e4915aa2f30e8438d874ea2b71cfc5714e418b5a48d271cca8d0f7a2aa270dce1b0f621ef45564e1b95221ebc5454cf79c361ec4720485390a638e2519ca3300de33da8a1c641233544162c6858b06cd434e71c87b51c6542866e487af1b85415671d87af1c653bbe7778e3d0f6a38da777c7af1ddd40563d58b509f2b38ec3d58e389baf2aa43da8aae9bab37546ee87b51bad37563d787ab1ba92dd65ba8b710f6a2dda5bac7af0f562dba5b6cb750f5e2db24aecf950f6a25727cace5f0f5e39927c6c689051d21662e488589efb007401084bb022615727bdc6870eed0b1e02282c69eef16249354f758c3a18a43a64f73820a3dc62b48f6f8a42157a7b6c58d0b160daa1ebc5ff07ad3dae07e813c996316dc0c58cb09ecf10b496b4f6583163cfa7afc41f12cd06ae0c3816b0355153e05f854e9eb7467c0724f5990aa168c2e391da9eaf0c2409a82d8880f012c2034f518b5e493a7a7c57501c922460b788909e8f04f40a3856d0239013e2e78171009d153e09e80e90a9d127622e849c872309841c84ee78ae63b9a7a2c1050de6227a794c2191e5113de27084f69e87063479f4f4180c60942464c56911913cee0f98b3a9e73079c5ff4f358d5246ba799c05b00493cc604281a89e5b15d40a3410d821a152a794c08b03620a3c143818b24e922ce044833f82de06a219cc53f24c10cc6198833f067228d2269cab904322ada027c4d311664afc964804e9dcf036c0a34427884e2fea163c2c71dcd22466b881a88e931d2439d862a89cf12ec27347f991221fda282c56d0a0903c607881d30ff21542790c1470aae04f21c6d175071a431278ec35104a11d9631186290eca3b0278cc2871ada0a3a36fc6230976189c25e86de87ab0f741ea876106d13c5604692a69e172bb403889ea8a03140c280828f0c9b013432644d789b2135c8ed80410c7e0a3a784c64509ad3c1e024822a881b0814103840c9e0b01249054f038156044a780c15306d13bfe125824d00ca0d4277ec0bb0559186e30d92a092a314044a84efb8c8e08aa77cc5af0b620f62121c5b10b5e090c1ed4ef180b6024a776c2d50da91926324804724653bae2d585f49dd3190c32285a29dcf02bc0704edb8c9608aa76cc05f02893b562b7855e9da71bcc082855e8487090c0124ed1816a0c7a766cecd051d3b3e35a862a9d9b491c04a45118a26492c2884ecb991607ac5a644e38abe158c27185809d8f10646f1c293081513462e384d0893b11542278de2889712742258c808aa31b8c2a8433f86620cdc3564339867e0ce43564ec1897616242e24ebf81a6035c0124ebb8b9605b490044cb83de132a75cd0150b223f7a75bc5a90b6e06b275ac5af23ed3ace6a6828e9d5f15bc948449b8b6a162c1b483da8927453c8ab859120e512362468499092212848a6448d891a450c24d916a891b124c24691409d0f02347438e848897113c2254ead80b600ec04b4ea9924e0092753c91b004901ee0b9925280f301e4000807a9d4b063492843ad87660eb438d836a927b24f40124ea3929a0092750c56d24513a7e0ca847b03bd3a762f881d88897112c2288c769d3307bc0ff89dc8e0f09bc3834e9786ea4c321c1c38b07053a562d6931083470f840d144078c92101a748c65d25ed084e05793068403080410945618756481a2acc5610abe13ac96040b78bea02dc2ac4e8f831206c43f68d709157146c45549af9d1e1edc3d989ae9d1f26c43dd89d49d1b158c2bc4e878c46187434c8e730d293a060458696924710e42594921a2f2456c12f9104834b06942e24797a01242041b8905c8dbf1be42b146718dc61b7c4bd432d89660cb40f386290917187431386231cce24aa196ce810c52187473f8cb7065a3a0c0458623011a1a6474380170456008401181d1038a122c3a6843d09721b0c0f3892d12422464493891512461c9410584c121a5122e25c84bd0b1217e42e588130f2e3d742fa432d9d0639fc25c8017097a1624011802103a20cb49298cb7096605f42fc85cb102607140d887970b7a17d2196ce831cfe3a0400b86270c52188c30e801d1d0e0cb465b822b1ce61a642cc82510ce2122a739c5771ce50cb600e86231cfe3a04196867104a2187434a8e87002e166465b822a9d0f079c4894671802e008c0c68475035206c425485cb087605f2196c6231cfe187434a8e8503ce188c00e824f0c3a) (ReplayFast.packedGroup 6 0x38d631d86ce99f71eac5584cb18f562a425aac7ab14192a9e048887e954b061c0b5880095473fa416c89669543434c3d987b91c691f6e75a8f5102b201ac3ed4a99a3821aa4974465f80be1aba19dc18903b10cc619889670cbe33bc19d8a2e8cbf0ccc19a8a8a80c3062c03044fd830e32c226ec65f251e13f426e85c90d352a262e485f9152529ee081930e82ff03040bf4a6f84e2099484a438d8a86038a19ecf85067a0e321c7c38f21710de61bc837694ab29541ba83892175295685f837d22c11bae3758baa948f1d7c1ec4a05831a0f62477c613243600f40be47f98c2e198c3a7877a8dc32a9c3708a7b19f62a2447787ab0f5e1eb45528aa1154610ec3a086c51a8a1b0c7c58777148e281454c80e30b9a1a3420f80c90ff2026c7bf4a1d88f212a2370c6e115421ebc55349eba4c2077a370ccfb15121b8453186e114aa33ec5448b55143a11dc50289eb0ebe0634914932b24ae0f741ec867f049e006c8df4a6388ea12c24f5c1f313d51b863708a5595461eb455346e194c629ec5028e4316aa28740c48cfb151229bc2e8880103622a9c01e878708c61d5c695817d109e32f495a87f511aa11e43d48a550dc22a847238e4d0f562a92726c15914f606e467d8a89087a291c7b386c31531391e67d84b31511390e4f581f31409378e0dc841f1bc537863c284211bc5364e3c28423037210226a2c5d11a89342634482889a0f4a448e14cfb83ee28125aac1e714092a4e3d187770ef2197c46240838316020c43f4a338c761dda456c19503b5226e25b889a90ab10547af45c79dd2168c42a85470b8e4912431c663245d1fe63fc8a3300e601b454947f99e162d52396c591115a218c39647538ff21ee43a94ce5819a094403285c499c3376c3dd8dc899b7336c3db87b31b25336e6d687bb1b29286606e80ad03b111fe0ec847e8997132c0f781e703da280a265c4cb03ee07d450c44cb89962e02668c0190026025a64dc2c9091d31f664d8c7d038e07247fc82572019326e64d8fd90396416264dcc9b039641cc12b906099373f7c12b8fda992b27f40f68b7c98fb071c0e48ff0987b1ecc3d68b7695e31eb43d98ab292b70064009809291231c641ac46d98c6e0e4c01a82148ae718cc10a44e787724a4a078c259042900c60188fd0816702cc57881f3173902ce059829d1a0d02ce2b980f1187a02cc2738cf0816706243f6895b254a31f467086d9261e11dc05981c1112246ca63ec189254a33446728d0908ce1e1c5ce81b9096631f421e843b11aa1ab466d8cbd1d8d31f60c492a519a2339422f895b0f0e1d5c3d487af0dd2340467d8c73820615bc430417f82fe073a62ec05b10e9314e0c481b11d1e2fe609c85af838207622b9ca3703ea2e72059c477032a48740e080b307aa16bc91783d90c420da2273c1f71739133e0c580fb03b10ec604685cf0bee133c1d88573009e143c0b684e701aa47ca40dc2d110352f9e0fa81f713cd2b660a581628a232f7c288858088033a642008ad897cb13942894bdf8b9a160248dc5250ac5220600d801f022d1fe682a87bd0f6239823a9c7bb0f5a38da10dc151038900c6018808d10fe06a40c3821b01ae248c0be421b8ea6023401881a910fe062c0c391eb0b9e3a9409e87f904360a1c18784b08ff302342e78f291e8e004c0be421b8432086c0be4753806202347738e871e7e061c0c58ebf1e2a04f40a3856d1cf206240c680e911021d4c48d87b51ca638346f98e4d1c8616140dd878503a6146c3fc491b83ce30ba440c7b90f6620d665281e718551fde0f38ca68ea7328c3da8ca88aa3079c654446b8f661eb4619446599561eac654407b927a079c7534031811a173c0188e8700f63a948f58e7908ca079c48e891b125a246441a892e88cb25343d9894a836f079c4a44031811a3aec0188f651d7d03c60f38b9c806339e404681470ada04f40748f151d763b9c43f81a923d606040c6817302e203f4259840f0aa206dc01881e701e21ecc5fd40f183761d4c6298bd7176e2f440788bd2806300c40f38bb880632f7c2328030836f06dc6c08de108ca2f7a0dbc1b71b1636b423087f6836f11ac4408e4f185e391c72f81b701e122065fc87f78f0a06ec0e987f7197a4b84204455197ca31cc64a8c9b19522e1c6518c7d256231742a887850372117c204885111012f963d987b919492f7e0f38be717722f945f58bdf037603c2953c48509614a861478289253b017c1295293a43210cc1ff860f06b14a4605981daa4ef2f646ba92a524d707d453352618ba202ce0d881ad00b600f4059524f807e492e320822a811302242585169a2d22f728dbc7ad1a5102260448f07236d46e605a82a4a36f4a0c23c84b30f5a15546da8d79087a34a48db8cdd07ca08c419090e0a36f2f7435e854122d307d45354541a4a6022c0b2828681133c1c0c486010292018c258847903aa094c1258d6d2506187c3108715096615040d681b106a202246eec58d0b0e05f22aac7ad0f6637722a0c1890c0216a42e785cb0aaa15043f685750a5245a22aac5670aaa45a68b491758f4246da8b4c78d0bfa17d22a0c1170af61b0c2a0878d23714596929808b02ca0a3a783c477096121860c487ed03b205140e08d7083a706ec0c2846103a513261d58f068243014c014812100ed080e31882030992218440550bd8026))) (q (q (ReplayFast.packedGroup 6 0x1cf41e583cd0ba216347478b02922b1804581473d8e7a0f2c1e685d100ce24547c5873d00ce0f341e585d11ac6245435986088e7b2ed43d78bae8b4b174499585bf0eee143428a873f0e7a49b21e6d17b079a434c4b383cb174a16946268d411ad212c48bd8b7b1a4a47ac0c487ed08ee229c8ce83971abd313686989671ac20f2c5d285a5096245ec5bd8d2523d61eb469e8c4f1aaa00c46a881e7189a06243f68477114e46746ae8d2b02c2212c3e0927e989f019c3618d60879b079c1e64b7b96f6313a660c5090b01313e033896721a61ec43de8d131aca1a342cd8bb4975307d45274ba583ea45ea5bdccb700cd1dfe3ab87871a561dfc3d44b07a1ee424c1be90ea9603061468e4afb85460c6a526c4b312cd25b603080968fdf06342f2cc4307b5089e0c681b114c6087a033c5e512ce0f2c6b385d115f62c046b58b0716f6358c0338227265634dc2e1825100be06c2113c0670ba2358c1138a6304a211c40c581b0844f17446b1824d043e2bf2033c6ad1aa6019c1138a4d00e217446b1896d174a48a43bb85bf0ea21d6c75a8f510cde1a1c388862b0d5e016c48d8d5903da32cc627886715721fbc69f8e4d1a312e9625884b30d5a4a4c0c48ab908ee34fc4008d191a660ea46218231248e349a113c96d0ba2314c66040678ba2358c3568067149a12cc2588ba51752089c5d64d638eba19fc3be4ba99752486c5d9c475043d089e1d3822697530934128830f00fa05125d2c4b30ba248a43bb8ae31d6a3d44343816508e22eb2033cd530d5a17440388bb30eee2b8c7de8ba50d5a2ea45d6847100cd2ece4b68bb3265634563ae875b16092ece3568d5300e219fc5d28ba900ce2eb45318470975b2eb48a290f304ae43025d6cbad2166097c84b4bad84b209ac8724ba98d5a34641958fb7228a42cc10f825921c92e96247800c96f72c044b68afb1ace1fec345875d0eb61ddc5828afb160215dc52681f517652c1e58083cb1ace17944b38afb0ba2495c2e19251149a1d7c4008aff15724a4a582d2650e292c0e0f38c5096031eac5808c5103ce2ed2580c7ab12de2bec2f289670796359c2e881891a82200455c81b11a3600f44528d3515fe1ab43028231160648a43ad92fd16012c0e6a0896f18862c069238d2918e2293c0fa8bb495ff495c6a4868d0eba15849504afb95f61eac3da8d6495f735ac3d78d6287970f2c57d91610f560f2c98c4afb96121eac5834ab988f212c21e5c3cb12ce1ec488343cda3863132025c5f90b0e4c5439f89610eee11cc25c863f009616ec3ae875b23f21a9431543cb8966103c65b83cb079a2c2447e8b0516062bdc55c8afb254606e469587871602212c42788510b0a05843e087f50bb216540e7852d0d862bfa1e6d161096632dc1e58ba9079a0f845d243cd879a12c423c8b7a879b103c1da87af22ba12c422483cc97531eb48bd8d3d197e34921e6cba5079a05644b08bac879b2ea43ab8183069e32fc3c383cd1746245441b8839254632f446b8179080a1ea41719070886f1e2421b861a9497346c3d78d148b4b293c3d68a4a87974c041e58f070b4946de310876306d20f62692d1b71a494ac621d84ac96072c243d78b029a7735043d78d3a8367211c0d952a38b921cfc7c543978e4a0f8c1cb529383da313a93ec3cb0b49490e393815f24860f8493e52918b921df2934d0f504de4382930ca6f1f3948de1a783df22c548b6871903f05e644323e1c4c10f85489e02584d896f707cc0f58b7aa2bb2cd48ae8d22975307cc5d451f3a62a1cfc2fc8645244d34761a781bb083a34721e5c1e7079500c62bb80309983313c0f38bb2879333041e451eb92de1eb44b54f778042008c0e28f76975715ac5d551c38f5a31428dfc181254934861a78d20960b2c143d68b08a33b34c43d68d34a2f72ec43d68bb49acf359c3d987ad1ad5359e9348d66a2c307cc5da4d61a2c235a43d78d60a2c31ee43d68d648bcb1edc2f24bad82be056c5d6515d9a7632fc5d7510783fa2c22869c7b10f7635a285dc4ef1e12499a457c05309e601dc457867a91230dd444850559b221ec46d54fdf99a61edc66449518a7e25427edc5cb1025139e0a584e69f43486445b404d8bee01327b2c0411f4127a67b280c1019227a260bcfdb0182031460b4fdb953603245044f85874e48127b2c9db018a2b127afc08b23613d1e0fb8c1a9e5322cc0124f0b8b9a48da774c5cd0ebe467274cce9924fd013602692ca9d3f040474f454f89c2146c2a785309dcf022c09e4ec781564a2222ac45508c237fa75dc78924592fae2338de2966b263459a81f317d53a66441887b0a9921663a388589d0f00ec04a801901bd37d63488e469aff1ba43d44cdf8bf217d2638c5d11df929c63bb92290fb719bc3ed498d9bea2fac4c68cdf03ce07d46388a71031207640e08df31afd39860c492a29be717447474cdf97d6337c9734def807e06a266fcdf519be35fe3d68df299bf37d44c685d125be31c40c481010206314c0d88d7f1bde1bf404586050dd2441c66f915d04be45ea31ec5d1011a022c6b8877d0ef2163431e928f0d2d2fe60c487ed17f235c2726c4670dd21e1c3d44e478b9a1452264c64b0991390e51a87af147522762e284ff0361002e005800707720d64307823a8c1b04b49ac411ba432474c08d860d113908e611c933f0ce9) (ReplayFast.packedGroup 6 0x2ed25dcc4b9262a270e4e187ab13892ed630081951d81242648481f312492ebe5d782bf0572443a5d7d00f0562400a5d4c6a926452e960f38cac9747079c6554b8f83ea2ac25bdc1f515212c2e58584d4889f113c7074b198f723412585c7bb16152c562fc8812953b03240608a9c96272c4c3b4876b228e430c15f901c96272c4c58a876f218a0afc80f4b15a1ae0afc8174b13a2be1dbc8a54b0f8d823b3a585c7b31c792c1e02483a504492aee3259178911b46a498543c18a9e0f0423c9303078211e43d7888c949b07ec37048878a3622544434a439f6628a60958f8293bf05f400890bc92f7402c7f782b11ffd13de27084c10a36469427b4873874e3b6a2a7c54f078211e4439492182e63e02439c873111b29740fa8bc690e721cc3d68bc290e707d49a647d3908e364a2a7c54f0965169e58384b92629153e23c85a70a9e1f4c5db83c113f62f1421e887303f62aea439c47917460f044fd8477177206242e881b10d3a2bfc01e8225171e0f7c105833321591f4e21d8bc48b4f11e42a787ab178d153e1e084790a9e1a740f981f513bd153e1e0847708f2153c2d387d308762c6c0f88a5a8fa705e40258d8314862c6a2d3c1f508f211dc1e0854f031217440d8803d11ca296c6a292a3087a05f457f801b038228a43028225175a025c0ec856b1101153e0fa87ab14b90f0e270858509821f4c44685a710e6219c43e854e878311e41e083c312422f1c3d583c2924307cc4bd43c392420f0c1e08479149a2c3c58e8b1b16162dec0dc8d2b0836213c3d787ad0fea2c5c58c84b3087a012c0338b1502c24b5c3618b1296f70f0423c8a4d15752c1e2e491f290331eb440c4a4d89660f0c49083c108f2112420781f3122e2edc1f08a4d087a2f1c5dd80670eae1ebc3d6834f0e5e2f045e18837254620cc65e8179177e10140af907105620e52526c4791789290e6bb8d8d197e36c2490c3c108f212cc21d897912f61eac490497b8f562c724bccb1b03e62f124bac9750f5a1ecc6d849759b5e1eac6d6492183e62f1a449c7ad12410f0e1e0847708f241ea1e0c3c3078211e4449847907820f0c6d789218f6632dc6d848938f5a1eac65b8dac87870f0423c8c7112f61eac65b8978878325d42c7818908ee11e4526896f0ba2200479f81b1013a021430289211606314c521810307820f0c66243c18782330c1e1cbad24963b6c3bb43c18b0a0d3c91b90ed22c6332c6668b8f19aa0f0c1e084e1112634aa581c02302f924860c481b10c0a02146bd89711ade331c62983df175a4514879924b04c62482526c479149a363c3d68d8a949b11dc23c8a4d1b0a1eb46c04a4d92ea062423c8a4d1aea36bc79f8d9918be1eac6d68bc302c234ac42587c124fe1b0c6cd4a4d949a11e43d68d78949b25d423c83970f5a2f1a525c18902fa20024bac479149636944ba85d10f5a368a4bac479149625d46c484771afa062492881ad1dfa314c667809d246e35ca525c1890fda11dc23c86010b96292c453496387be258a525c4b912f61d9498a87ab12f129260458a4091a7234c83e81a11f11234e0ce819b1f7d0c7e300810125524a9418f85ed038616c42e18ce50c3e199c155831c863f04049548317063e070c4694a4398a62182520c28724ea0a3a51fc253237525be0c48f5e922b09648a3473b8e763aea471c75f24a91cbe0c1834f0e5d16860b985a090b305cc42c488790e214ca3c5c043110e05da2a7c4f700d6153a39ed22723be06a231ed2c92409166e2df875b1f550f369118d4e87971304816406787962dec1e685d10e7a18f491487771f961d7c3ad878b11c634a469a806724a220040d886ad232e11c41ef848f160e08c468d92a51605019e471863d0e7a0f3403389670b361ef46a48d6491c71e2c1e683cb0c7a48a43ad875d0ebe3f2c3bb873d0ba22dec03387b10f5e259c928880103623cfc3569197010a123c23888e3122a263434b83df0c7e2c1c98a823102fa292c0a892a9264d245647183cd079618f4914875f0eee17447e5878b036211c4247875b16f620048cb92510d5a019c48a896f14234c5425c92a292df34b469c83df12d30d3c9238963a172095c89d491587961e2c03383cd0c7a17447e581b1010a20045bd858f02fa008c7c548e3879a18f41e587af0ba22dec03389631f16348a3c5c73d03ea1e2c52787af14911e2e1e683cb0c7a1744033878b11c63e2a3c5c1f50e7918f639e863d175218f439e8b7b0f1607d451f478b80ce1cf41e6873f0c7a1e2c452c1f50dc11e2e39e8721079a18f497287b112ce0f2c2e881610b2e220c42381e703ea28440c48a4303622004695803d114a29022d2c68b0b4918f603383cd0e7e1c845bd83cb0c7a188c011801712de25a44b1817d149a103c34e8bae8c7b019c1e6873d079617443c586090eba358c5d2891503ce31440c487ed0c7a06c25d2c0670f160f341e586090ba2358c5d2478b8d4e019c3c5879d14992ebe1e587b112ce12c4224873d079a17440b085971106211c0f38c470f0e06e42048d2b069a31140c6875f1d4a089c1ed4ba587961ec44b387af00ce0f3439f87210e7a2dec6ad8d231a7605842cb81e71106312c4238df3256a11dc695898c949b1ec4526478b80ce1e2c3cf873d096607dc4b3478b80ce1cf41e689150f160f2c5d285f503ce31440e08df2974b)) (q (ReplayFast.packedGroup 6 0x39aa1a9c06d1e0e0d4c0368189254a180400187650b96000c1a98e7300da008c314836b077a0f1c3d689ba878f007431182531ce6224c1e3925314920e9425943c78c46187434c87ad1326257c11883e50ce643d21dec017004618740be8f7524a608ac05387ad13050d4e1a981f5071f1eb449a43538f5a23d21a3c23106424362180d13122260af485242f98b324452179c7ad163103b6080833a80b3016447d406d800639ba02cc06f00da2562001c00300b2243c0f98934814f1e5c804837506fa415a02cc003177e367417980a700b207cc076891085e7016400180a711f203b61e084b0814f000c73f405980062424313862305b61ba43808059014e03b40748f070dd2119c16d86290046188c00e836b1206094c3ab8e4d11b22084179829311fa0be4877834f07fa240421c910085f30b7489e83b922910bce313802105b60ab418082f3223d03b6313802105b60ab431480230c460074987836b1206094c1c780ed223e437c179c3b9225103b617982e121d1029e001807b9cfe23e202cc6230c4e0b6c3808909000601640f581f312210166374846700b2180400b8023032a11dc492917702ee0674846405988ce4b543ab8e4d11ae20e439792c7196e1eac4e0400380b2000c03d82f901da237447a8463014e1dfc47387ab196e23ca053c8f512121ba41e080a681db01ec17c80230c52000c1da836b00b2242431380210c4600741a380a71572153c12981170e0203b41c786e906a50e3e8209043077240ea1a9c1f512690d1e5e181f512550be602c81b79d06237c0fa8910822b2ebc85890a3056a3fca075c37701d60e3c52a40eb86ee0e1452a407b977e016447681f5123d000e02c85d1177e000c4768985176a07b44a0400380b2174448486270042188c00e807b000606dc734875f176a11d492b8115055a1c0417c857f01d50be604886911d0903ae7bc8ebd1e4a19c417c80ea836f242400b862700460084311801d11d206dc4c681ed127a062423c83c10dee2a9c08b8671138906de00b80230042188c00e868d03da24f434e847909664a841698afe8007016403d92ef0ba2189c31480230c3a0634734875f07b20da4424800324ae1b42053c021003a062455c811703bd01ee02c80170046008400e807b036e005c31480230c3a0634734875f07b20da40018229014e0e6c309407b802e008c010801d00f606de47481f51d4d01ee31480230c4600740c68e690ebe184c23a824f07b60da41cd839f014d01662e88bbf1212175c5e18059030201ec4958b35176a06da03dc623044e0d1c0c4807a868f188c00e825112aa12cc25c80171002264c1a38b03262a1eac4c843479ce6261c25c85a107520e944c58a71175a15d44c441818ba23a942e1898c80b324245df85d709622f0c25c80590302274c2e183470b4227321a3c0170c3a08ac4c183b50c46007412880230c520dac1a7895f12c6491a0c0c05912122efc2eb8bc30ba20d1c0c083bd011a39cc92681b6830324245df85d717860d1c02c8181076a188c00e87ab177212cc20785c304a20d4a1dec7ab13550d4e3ab890909c21eac1a981e70972005c0118021003a251c98a8ea286a71e1c22489090c4e008431184790a9e0ab438086e91c9a235446c8cbd10fa102c2a980e905c20bcc7d643479256170c1a9418183721eac4e1405992122efc2eb80590372269c4b78353126901664848bbf0bae2f0c02c834701160d4c3d583b50c4600740458251011a01ac2c780170046008430e818102fa32dc49185db1372274411484b3175a0ea42ba8a71137d06062c2890910023ad40c0932b03ce19bc3f7894286a7008c31483b506d6005c30e89130f5624bc73c8cb70452019c51e8918868f163c2e88017004649340d4817d196e0d1c0f387ab125d0d1e00b8023004200743d58ea280b3174402c924d1cd624d202cc909177e175c5e1808d1376022c311808d0c3a163c1a38697096601ac3378449002e008c659805910ce06040c288471002253c49a817d0a9e32dc21c8067188a378a1a3c01700464cac3bb84b31d6a0ea40be405989c20ed4311801d011609440358585023e12d400b8cb310da219c434886f0ea219f491487210966165c27d840f10e6056401b84c510021a742de80590f023ddc3cf8c4480b3211c3ac8755112a103420584090a3a147c30a8353077a0f1c007882321c2424c02c82e105620d1a3f7c75710d9089e2e8875f0c26089c3f78ae28b87174492b85c324a101ee00b80230042007403d49ab897226d498a89b8928706a434e808d1285269e0dd81b91221175e31386290c46187462784b9189626c498a89ab0b0a189c31486230c3a247c0dc85d71cce26b436189a724c61e1c4d945d78c4e18a4311861d10e2220c73389ad0d8626ac4d385d7257649fa627c9a51ce6313673389ac98971eac4d94c478d8a019a622c7870f0a27625e1c6270c52188c30e8e66978307bc0fb8910977f1ec40fb893491ef07dc47b4bb98972271c98a89d0949715dc73649c58afe413a4e1c4b9002e008c010801d1d524c5449749c183e624ba4d4c74702e924962e4875f1d8116863a385a0921324244d481f7124916862e585a0921324244e087ad13891e5e804879706e60dec8624945850a493a484c909177e2ee400b802313860cb45258944977f32dc4e14bb58ebe) (q (ReplayFast.packedGroup 6 0x4c4c7498e7100660154096807700ea13bc0cf84071d8900262a18580800300041dc8f110b160ed41b5400180123a4c01387fd2432000412c80390122002c738805507fe08d432b8f2b01a23ac41738f0c81a33c8c2ab87110df9002e78680d1046a015c00540d185ce002a048c2db046e08d432b80571e560c5475840399e4e194c91283ff00ae39c4005c8e51d61002601380f11e3e00e440287e3100647b442187eb0ffa10cc90c800104b2082417280090586002c78880d1076a161c24c809107e63b140cc803d11c1034610482590002009c3fe9219086620143f180f11e3e00e417288030fd647b400482c300163db4788409189320d0a005c1cb077208bc2da85b7069a0f6c0a68ec5007a002c2c3858d01a22e4c5f48177012213045f1414f807a37720a6c40f0b1a05640e683ad1791002678b80091e5e0e74788814d1d8a06740e38ad8829b00f41d48ddc80133c5c224858302d23b142488f110772224438c8e97029a00240a7823b0cb61964447884f08161e1468f44918b1616341cd836882d306740e3859102d10e762c5858d073a0da2172c02701e23c7c01c88050fb209641728e7081e320143ec80f11d26161c79184911ce2140c29e91de892300cc12c82e580aa1832078c80710b6096479180470b0e254429f8f270c9213643298f2f09de1db433c40278b0e009c0788035807200cc78f84a51d25009e12c85870069000612c822f0b0e16d42db83dd06b2000440587ff004e00d631c8f1f094a3a4c99782bf1e19009e000880f1086202c3ff85b50b6e08bc1ee83591e360efc12c85870b1a03c401380351d8a12441f9819902ed00062da85b7045e0f741ac8f1b077e09642c382e508661ff4000922504763c9c30180f1007200b478f93131ce1000612c85870002015407885731ce218e479393131e3d0d661b68371220a3c42172cf1b077e09641ac82e5046d0d6678d83bf04b2183c4748f1106b2002447348e98b6a16dc11783dd1ed90dae2c6836a91cf08d4172c2e51e19239601d85890b1a02ac79943858b523baa1c1cf471c490e0632191f686f3185c30c86f886ef1d9c1bb4113803a008408943778f5a2c2a19ec33d07020e0c82c8389211503ae0758a5506ed03ae1bc80ea87030cf41c18381070a4172470c15302ed237e0fe8be703fe276a45dceb920210ae64bd82b9215a0ad484f42b9857e0ae4885435386a625cc0fb891686a70d4c49c81e7122d0d4e45d800302060f040ef891703120d4a45dc8e503ea245a101c02f04051dfe231877e8937163424d46eb859222ea292c5250dd5236601f920290e712f443946df8dbe000a44cc2cd1e691ac605d86b0893b17dc24e4895865e0c944b34893860a48bc30f932290fb172c81b45018a02135a24dc5b7093521ce7be800290df4a041298065244521a63318283176611c2430c75d0cc64caa3a7c6170c421d7434292910e9d208621d928317ba260c21e81f303ea2cc4535818901121fb4430857517f247640d44813807631223f7c495241d1e966c881fd162d1e7e23e83c109091e5e18993328eb307ec3ac47818dc207d456345c38b8627b40fa8ac88b8707ec2e14765985607cc5b7475983e6282a3aac7590eaa27823acd2d30eab07ec0f989fc8e5b18d439646d18da21d547c9827904ee3e8a3aac6d11f36438413d90f48da31b443aa826104c63f0a3aac6d11f6209a48a346d184be099c1328fb884bb1b4412e920104be099c85a46d18da249a4135827321cd1b46849909104f2426212ec25704ba2452338c5fb088d176e35487ce83bb46e415281c303b9175e7f18fe706ea3f822e1c1f3140d16761798d008a9f153c258455383f6343a2a7c2cd08f234ba28fca3b0f5628e228ec7ad17b113ee5ed87ab17b90f560ca83d4868706741f9429b904a0d0a148c29b03ce07bc148429b85362e040fe8ab4853707dc14d440981163eba1fec5d1249901b60be80250316229a001c06d0f5a000a02cc05911c101b603680038006268a036c06d07fa102427d851d1212000c25c86270c52188c30e8e670f621eac4ce89951342292c98a8cb7132e266c4be851f0dd21e944b891bf0785147e74c816112391476001899889f7000c49f81e7123912d63188898881b173428943fd80da0ff4204c003123a07d447543fd8006247400183fd03e624121fec003123a17442048bb507f9102600180170c4e18a4311861d003a399c4ce86c70aea170c1148251175a255a1fec1e7127d0f2e25c8017004617242fb8813135217dc2ce43c7925e1eac49a435383e623fa196c32d0f621edc4ec432d989626c2036c99f000718a430e800306a601b44e786270c46399a036c3c700da0cb403683c706a6000c484894b0c02275c3c383fd03123c1c4c7876508c6173c2e589b713920f2c2a787d10d8626f21e5c92d09721b144b58e770d8626f406483ca87fb0d4c001806d078e275c3c38909002e189c31480230c461874486892d03720ff44c792b102ea468c0ad86c512d639dc36189bd0a363d9c06487f11d1222521fec00306a6242403683c7125a275c65f8981087632fc4c084630eae1e1c50e89771c9a235465e8de3124625aa1e3c00306a627541c7c7ab13ad0d4e1a986270c52188c30e8e670f5a274a1a9c353071e07cc3d6890e86a70d4c1c743bd83124a921a9c3530f5a) (ReplayFast.packedGroup 6 0x107c3a08163169e1f9c3b784e71e4e0a0477b40519e2e3c347898497005a161c2528f1f00023b5c8f082d509663b142db85a91e5e01442c88635169606bc12a802d029e0db478680011dae2394247827f1d623c9c77b876d019e3e8439840799e5e1e4478b4051833a3c4a023c0011dae4784016c05100f23c34789802d008e097c77b88690951011e0288587005a4c4c78f8f13019601e4749814f1e2e000476b85b50b6e028c76281cd1732164479783a11e222e541fc80471e35028e0008ed71e2e3a4c02880cb1e2600b403c814f0b6a16dc1cf8f110952072c023c8691dee0f6c051402d9e26032c0008ed7029e3c347938279005a0eac023402d9e1a3c4c7938279005a032e0288f0d1e2e3a4c160814f00023b5c2da85a9043209fc1428f131e4e01dc76281cd01960e84797877b0eda2ec2065cef71e2616d42db8f1107b60ee45d340779e4e3bdc78980011dae16d42db85a907560e7c797877b1e220f6c3b683b91a6101460a780011dae16dc2d48051043a08440d880f080a33a4c73880291e1a04bc03c84871e2e0b040a780011dae032c789827704220eac1cf8f2f1e22011c786827700023b5c111836d04121d9c0298f2b02d23bdc33180011dae014c7958f0d04ee08243b387190b1616242c3862b161e1a7c35d86970c9a13bc78f84b70c6a08543ea883d00ee0fd402883b501e508561038433239e185403b87d910520d0436e834a842339c47868f1304ee3c5c74982c1029e000476b85b70b523b140d781cd033e134a0b4cf0d02d24864048416980aa3c3413b836d00023b5c3ea883d00ea0fd40cf83b902d23b12104cf0d1d2208247958ef701220ba445f42098b1616243318b0f0d29032e78686ad04ee3c4a03ccf0d1e2e3a4c160814f00023b5c03c822112ce02f624b8f1280f3161c2c6807902ee01e47868f171d263b140e68f13092e205a03ccf171d2601e476281cd1e1a0b040a780011dae162c2c48f13092e259c10c8b9704f2097c7938ef70cc6032c5878f2b0e12301a03ccf0d1e2e3a4c160814f00023b5c2f685e90b1216341cf8f13092e01e44b38219040604c40e58a03172e35c413c825f017a3c9c77b830f10c5080e2db85a90361053e2c5858d06d2053c1018f131d263c4478b80011dae16d42db836f07b60824738803f04fe3bea0a7c14f04063a4a107c5870b6616a428985150a7e1932101c0011a9a3b5a0a7c58b0b1a0da47888f1700023b5c1018e71007e3bec13f8ef71e260ee41b78f17029e3b140e68bc88407162c2c683691e223c5c101820980d63c5c0008ed70b6e16a478982091d8a06bc0e6819f157908262c3858d0b6e16a4024817b836205ea101c36f1e2505a61cf8f1081e3161c2c68176819f194c903409f8c761c4c34b409185d20e42029c65d019500060008f128073161c067403586ee1352003c4f3040500060008ef70072001c78b8f0d092e0af413580530cc600d440187ff10862094048834105b6027c75882ef1e56032e2c585890c76478a04fc6631e2e3c3424b8d6d245e0ed414183f3034239c2048cf0d01223ac409981311ce223947494091823e04940948e931ce23c8c01d805f0506028201acf0d04d6001c78b82bd007200d410740539e1a09ac01c80071e2e0af4793863304221ffc412849700a639c401a809111ca3ac4095822e81233c341358039000e3c5c15e8633042220143f182090b12163474982d90262072c30389f90196027c03f40358b0e00d2029cf271e1a09ac0038f17057a08242c3806b051e1ab402980cf05b101e678d84890b6a16dc78883d907f20edc6ef40479e5e16d42d48f270ef61db4059402d9d263b1475b81c72675001e01c80011dee3c3413584a1005a3a4c15f8131265e1ffc412834b000e02443858f26800f3c3474982bf026209ac2508039265e1ffc412834105b620143ec87e31006210c01980011dee39c40d0800707e601d433183b500a2094a016cf0d094209ac2c385b30b6e16a40238e71036206840998079094a00b478f8f270a2613cc57540799ce23c341358209051e00b60008ef70cc600b401c8587094a18ec78f8639042a200c40288430fb20fdc03c876709de1a4c3898f22808f3c34250826b008e00e40008ef700be2394758812b01e205a41418f270c6608443ff8825045f1c2c1a541698b12163435684391d7e28ba078c2af01e1053601d85b30b520264049813b0a1903c6791813b0719033e27784f31e3e0ce47914053805a00e4135820f100a1f640008ef70e0e014c79587971d61014e029812900ed02463318f0d1d260afc2c5858905061ab431d8b0f0d2e142479140079e4e3c3474982bf0066161c738812f00ea01e400384ef09e6033c78f852b1e11011e0488ec5033a024475b804681a31dbc25183f6808f00e40008ef7008e39c4786826b15ce0a0c00580d0808f0244762803900023bdc2c585890b0e16dc2d4806b04e2067c0d78ae71652002c79786d90b22201478f87d901a2198c31f8f0d008e18ac749812f057e01e457b84ef0d76135a023c04712a23c8a068cf2f0b6a16a4793877b0eda2cb2048c58702f216dc2d4858d02fa00f40d840398b160db41c383711d8a3c04788402780863772005c79d07010006117800106da126c1ac400184b2161c01388050fb2000431c86370c663c7c7978f27094a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114e2fc85a288670ad4837907706ea41c2215c42b20ce44ac1bf911a885710ac8368373224110ae1c5837520c9109e3ce8d4888431a8c3868d0c882f1b0c07144119fee0ad48544155802a05542a444018f5e2cd21ffc3f5014d0fe6053820723a90fce1f98ee086f70fe41ff907106f644ea1ffc38706e241ba1fcd0ad262e414a1fbc01f002a03721fac01325b90fce779804707bb0dd476e43d58cfe18221e4c3890716414c7618fd915320efe15a905087730e4c83882b120cd0ebe1c39077057e0ac47f391cd20d90eae3d68c22874f012c0bc43a1850232ba1cfc03f04490e762e88ae287330d941b18625003e0aaa1c8c663043e063490d887f0d35046602d8119022e070c90e895a85e70bcc059438d899225143bb43598c42474219cc3590672283a1c0c6010ba20ff4995869d031200f46ee889d12d90dde1a18c3e832b4ad40ca81df07aa46dc917436f947207d45cf436b8f6a342a1acc1e703da27da1a6c18913d648721a1c3430f5631021a1c1e706831eac5d0433983da07d45bc414b8116052c2a0430986ca184438e9228827f22044ef40418be2178406c85690206152c020813e810302040d442e5879a0f6a0f1c40103f6078a168c17911c20eba161c2c305a244fc1b890b685a30e241ba90aa8587452c856837d22750a662e8884883c710040fe81e284d302d408b423b980207f456242399e72320a11bc7330e3d08d60818290845f173428741658c8e0b4c0b242238d1a4a8210ac3df069e085210ec1e704390886008923a843b07cc56a421983ea288210ac45f04620f22108c1f51425083e0f38c64841309141ee420780261f120edc1ed13fd07360fd8a00835f07ec505419f83ea288a0bdc1e715bd05de0f38c7e82d307dc5be405780ae194c173823882cf076c148416385b2053e7f480668297191c943412b82be420a078cfb304d2454a068c19502020782067c411084d032e2158417179502f618491b88147114c22b8daa80f30904697407783c20a4203ac0b50555015635482c90c8e0fba028c58b0b121aa47e94039877e37a2016c43b0ea500ae3338307049e006437f4027879e009a014c6510c5e09e43b68166804f199c305400b856a019a000c0011dae00b4005802705a6123a013c0011dae00b4005802b1e5e009c0148f1f1e4e3c342c385b50b523c4c3bd82790eda014401c83a51d8a16443708cff011606745b340518002191c76b403980023b5c016800b007e4822015c58b0b0e16d42d4864b074e00aa013c0271d2604c4786402b8efa1d32013c00b1e1a23947588027025600aa013c0011dae002c01f802d05a23e1479780291e3e3c9c2c385b50b52009c7628f130ef616441c5876d1b9d00ae0008ed7001600fc01682d11f0a3cbc0148f1f0b0e0e9476285910dc204ec791402980023b5c005858723ae140c791400b9e2600ac0008ed7005a002c16988cc801739c401580291e4e000476b802d00723b140cf85a90b6e06bc2d98f1f0a2613cc592838b00163cba015c0291e4e39c40008ed7005a00e4762819f0b5216dc0d785870b6616d41d38f2f0ef61db45b385911e3e19348eb853d0a2900a673880011dae00b401c8ec5033e16a42db81af1e1a09dc2c585890b0e19040158e9300520a043318aed0c5601441d38f2f0b223c7c32686bb2391014601680011dae0b4c65740398b0e16342db85a900920e940bd40299dee01540148f0d025e09dc0cf80750faa00e40238f1106e6139a023c58b0b1a0da201ccf0d04ee00b40008ed706da0e642738f108057000476b86411ce23c3413b802d0b6a16dc2d4804505a2206c116816505020db41cc8ec5035e3bdc1ed8f110056067c273805507721f5441e8af900ea0cdc1f9402d805a00e400082d51dad00e62f585dd00023b5c0a7803907561e8c0008ed7029e00e41d58f2f1e261dac03c804700a23c5c03b841f084230ba03ccf17008e014403b842100023b5c0a7803907563cbc0168587094a3c7c31a84b7073e3c4438c820706da162c2c485b50b521d9c3bd86890e560a04029869f116e3bdc79586570c2901de0008ed7007200b402285870b1a16dc2d48077036205da03bc04700023b5c0a78039091e09fc03b405180a2000476b814f00720eac797839f1e221c64789836d1e1a01e424782811ce23bdc5288831101e014c0488f2a80f3095478b8f0d00023b5c0a780391e26125c1d58f2f073e3c4438c802d008a0db42c3858d1e4e18bc3b6872b053221147e6405180023b5c0a78039075601e201ccf171e1a02f478b80510966000476b814f008e08644b384211d8a16dc2d48f1300723c9c2478e71035e067c59d40399e2600b42c38f0d0966000476b8047094a3c7c12a80510f1e16cc2d4866f0c6200e4472827f1d623bdc32980cf1022216c05184ef0a1a19dc2a187031dd9028e02382551e1a000476b802d11ca3ac413f8ef7019e203c421814f04320db4791813b0a861aac0cc80d0807319bc7898ec500023b5c2db85a91ce206bc107819f00722d12028c02d00023b5c8f082d50966053c78b8f0d0b6a16dc789849700a20e8478880a3091e09fc7938ef707b60ee46f587410ede37a2051cec500023b5c0a7805107423c440a584b3005a0b5478b8f0d1e26125c4b38587094a3c7c01b91e104aa0db42db85a91ce206bc0cf8b3b16a2) (ReplayFast.packedGroup 6 0x144e7bf902901223fe2287c2810cc63d02283c301056642ca1fcd131056245420cbc4bb097a156c00140bd879212cc21d8e7901f20e6425880bd032e10ec1fc808900cd0fb605783ec8a07136431544efa042403c15e8ff289cf07cc0f58b7889bf137c85f91230562450226fc4df22160af484f44df856e0acc85644d98bf21e2439c87a289ab135486d82b121c5135615e82b721b1109e25d836900050ebe379800307450a963a09278829b4a540a6902b056a44da0a6c2c10566401a07cccb701f212cc21e814d032f3534213920a829b053425884b308ee1e746a481971595055600f801501c9053665b80f9075e05142ba84b3087a04f445e856f096211dc93e808908ea0a943d0879d0f32053438980a7008e0f3c12e8ae50a0e1fa40aa81c51f810ebe25984b108ee10f493e808908ea0a9465b83c909aa0ebc15c87a10f321b0c01d88bd01ca029c05680b1008e17d41ad9338875f0ebc56544d5879212cc2588477087a49f40448475054a32dc8ad875f0ef205e42d485ab0f421e643618223233e0fb601d80e487931e7425943af87d60fb455b81e715a10d8617390da81f312cc258847708ea03e463784d5055e136405e808906c2047400d8175055e1e843ce87990d8622c411143618156081c3d0879d0f32088a07cc6bd01f1065e3d683b481ff087446040f989aa0abc1d780f90d8622c207cc3af09aa12cc04480f901fe15bc2ff84b1055e136405e8477028e1e843ce87990d863ddc1b082231e02065c51386ef0ec6069c38a422385720abc11143af89aa12cc04484b1055e136405e84df026a00f415c87a10f3a1e64111c0a7075e011c1e4822289bf12c426a82af017a13642b784b30112051c021879d09be43041dc912b0562452a26fc3af20b60e2c86a43af87120eba26cc47508ee12cc21d921509b215bc323921125a208b226ccc6f241513562588e7908ee49f224dc58719bd0d863b0802506c21c7a0a6c7a10f3a1e6436186bd0e1e1c340a18145117a00ec2e3923301ca006405680b1013205341c285f50b721432213c03f02790ed657081e709a90a9641782a52372050c09e8019002615dc04c43698ade157214bc5771fa1083e7a18d2f041e0a5c3af91fa852f126c7a1818d24520f6c34c86211e020da4798801f01ca0ae41e483af0447104485b420f87a60f3c38f864e83031af43cc879d087a022c0a591650d023d441e7871f144d02260c081e70111069e43483da827f17446b186091ef648a2044c181034e10ec044893b043a04fc3d68c6703771e7492c41a7887602240c0820f044606020d2c1a71bba06920c0c13f0876136409f808908762df40c0843d192a074c5e487570f5a2f6425881bb0909074e25884751a5d060609f843b09b2060409f808908762df464a851d14c610ec5e48757037710ec5e48185123210f40f58abd0962174421392a31ac62e440e38bd503762eb41878ed904a106ee2ba85770ade2f445e783c317a5060609f8297011210ec5be846903761e1c2078bb70526102c000884f197a137c46a81d3076a139c7878c950f5e2f5c0c081eb0f5a2af45ec818d0ebe089c2e887ca83031c0c0c044e7864e0c841928b9113fa06060f58abd0302147226cc7af17ad074e5db8b7d08d21e1c2428bc90eae074c3d482ef221d04fe044843b027d135e2e88ae3031a184c6218a46827f04fc5ee44d583d62b3a0adc16102b62cf2269c1070a2d128653d800323650cd610583352159125e2e584888447022421d87af027d071e1128b071e61066e4688778827f079c6354089838e10ec044813f03e6066a0e3c43b027e14745ee419b96621eb4596413f8a9e04fc21d8089092e05e414b84b108920f0423b829303362cc414981790eaa071c0cdc223033606747d342239f0e068483341c78f0e2af45948b1f0372378c2c28757109e32f444b88d50f5e14643d48e4d16561b6c59381031da904fe21d80890a9e04fc5ee81f3166104fe09f879d1f9504fe21d8089092e05e425883c1052e0a4c3d7813f2216418c3aa819d22262af409d81c71ff504fe21d843d0112125c0bc849109620f0414b8293027e41443aa906b057e04ec7ee413f89620f04190843b087a022424882970526088c09f83818076204c50c413f80761fb409f422388760ae40ce879d16563524573413f82760394893819d0d862caa044c297087a10ec0c4808907fa12c41e0847908ee0a4c24c813f1b6a45a40458605068e337209fc69d07fa00f40c484a102fa16bc1fe84b1078211dc25084790446181409f8401068e1ebc66c413f87fa016c34e803d02fa008c6ee85d1031218046b1813f23de31cc27685c50eb6289a09fc3fd00b61a7401e817d004612c423c813f0d5e0e042b585251ef5088e24885d112de1ebc5328d63044512863b3858f262a1cfc239897f0eee1d743ad888c8113062414b843b09aa12841e081df011249da250c4d31e0e1282269c46709a5135621d88211bb5134e3c387570f5a2f644c08de30f5e32f46e988d51c9a372c639926a894336d43d68db289330a948dc80b903b10a5e21d8dbf052e1eb46dd4297887610f414b8c61179607cc59081f514be0624300897d069a0ff42e88df312de11dc248807d17f2163466b8f1d1759125e21d804a852f10ec14b4491807e123c9028776891317e4466863d1629)) (q (ReplayFast.packedGroup 6 0x3482356c52b21751aae31087f889bb185c26e469f8e7e2a222cdc75d0b351a4e3c28b0089fb16f427e431f9d3e0c7a33cc189124101be0378fc48c6b187431486348ab712ec25e855a8cef352c98a465b800615bc0cb41738e8e05ca32ccd711ed505ce7e581728b431d146a441738e8e05cc2d088591f5e4c2c3bb46578f7a1edc55541938a4e064a329ce69114d193e0e092c28abb15740014649907e1a5a31fc00301f916be2d781928be717842f9463da29a18e6251916a8c6f065c468457391a24d0a25bc75d0ae512d632884b7096918d61d784bd1aae000a1d1c68b23fe15dc38a875b0d7a0e8a317c7b10c5d18ce3db8ab28c5f1edc6fd42e5831218042e88e8f05ca070494246158ebe2812306c01904a5181e0b0815d1655062e0c5807d03610e461ed877b05060e422f6d24d010a46cc62991cb08f90b960c485d10ebe182c30988ef23de16340a982e48ba711ec45642178f7a1edc10b45c783121fb40ec81c11ae204f22dbc4e12329163e1548013045114fe1668d2e880340fc442910c80af18c402b43f984e242ba1e4c5ed03b1090e08188c880d33a942d69253011606343f688b302d646cc1218025079e03ec03443ab84ae432a005c00b0792249c1d583f91842100461286b3027d10061e4860c87f30f2430a43ab87920eaa1e6c5d10e82344c8818f8b0e26065a1e4c3cd079210041e683f9114a002c34e83fd007a17446b181890c023cfc03e853f02fa163c6ee802318e613b42e285738eb62c3a29fc69d07fa00f403e81890fda181c55287ab0b8d100620083cc8a0f15bc76943cd8016174c2838e09138e16e41a684790799141e29f88a50ba6002c0c492a507990cfe042833e858b032420f8293064e0b1440e881f108e21e4522858289cb139438044e389c615f2005c507158e15cc6128c270f5e002c61045738c1a141e0f985730b6e141a312c5df0bde1e8a1d5c3ab184d002e0058a4c89af0f041a6417f884606e40bf8de0834f06342e8921b0ebe184c99587791886069c26b46158f5e309a307c7b1184d18363d58c268c1718047348c708083070402080248c0f272c63845c7939a00922c7c447096515260468e8088030f240f385c6879b16e434e83fd007a0f347838401031217442c781f50dc232dc73c8549061205f40338499069e008c1498c532239180e4238cb48bd74a9c113cd370d1a17446b182268bbb00ec04a45d383ce174a200c4011be1174e64e87af1941171e65087ab193d16de018878089ab13542db45b98b721ee43d78e5a8b73395c3d68e528b6f07cc28343cd879a1ebc3d58e548b1f36943d78da08a9337343d78dd08a0f2dac3d78b6489ab135428344298a9210a43d68e2c8b07117c6f144d589aa22922b9cb690f562daa26ac4d503e62daa26ac00b0f5613522afc57523950fc60c483f11e5114fe3d78e0a882b14fc20a455b8ac6000a2a5c8a90eed15263d884288a7f1ec470343f987f21eac3d68e5881ab03548b3450783e62b1c0fb8b4a89ab07cc5b444299c621eec72d44159c5e38c21fcce5b0f6639721e6ce570f6a39721e4c03111490efe1e883d3079905c60b88f308763173404a430181960c021adcfe905b21ab2067c429019d032e0658bdb082a36f2180cdb71b8e108c5e641938206109c2b781930377051401d8142816702cc3dd81ba857b33843d887ad1b890ade80a8b5284471eac67a421b8f761ec46d7420f820615bc2af889f0be247a20c9c103004a064c74e92b883a7074c3d68e211c32164c71641d39c3a38c42c98e24837733c43d68cf4830338143d68e0082b7055496c411d89aa095c12d853e81b3036408e82bd057e40aa08ed0a722ad036686890b705823fda05ec301017a0adc1fc40bd8a0e432a018c4b30d8600c205bc0e501e500c621e8067017a10f40058cb70d661f3c018887d07ea07a41558f0501120ae42a4800b196e02f421e8f050d661f3c018879910fa0fd40f480890f42056c0dd84b10d7a060423b84750436083c06c80b70b5216346b88afc81b30d6c58980b2816f3f042b78143016e1c5205ec43d001632dc92986c30d661f3c3d08799242a02f40e9818d1d6e3cc40d685ab1eb6019c1118088817b1b0c359843d0f9e002c65b80d9023a02f421e9253196e4854053808881b31acc361843d0f9e002c9298cb7242a02f404480d9014d03e67ec83bf20a5036605e80890f421e6421e800b24a632dc90a86b30d861f3c1cc8222817b10f40334031801602340d4800b1e2a00c465b80d9076205f40c38f3e8063002c2bb85a50062002e73c8067001612cc21d80bd01f202241e486c30d661f3c3d087990572088c2a4c09d03ae15067f692da879312cc044800b087603e41e4811d0d8622f405344538572075e0eb82c286a324dc302813c83af0dc41ba841082b7000c21385ff02063dda08ec363003e005473a400b896610ec90a84b30876233494d854101f202f425885490022004c01f8049028e3cb409e856f0d661c4c3e7828d0eee114c18785d32502047412981d707820d44000815b1d92002c745415b80ce0224149815b1582057c5fa4549896610ec9054541896610ec6a640e580220064072453f9f660adc7d2452585c640a228ed13505de40f2017c02f115d109e25e84268a33453c80882bb2221145e41683488a2b3ea489a809121b5) (ReplayFast.packedGroup 6 0x47618d811d06b624fc09b8223128f1b144a1c0bd00cd25060fb88b6927f0474111811d06b60eae36183198d8a038a0a7c67f07aa47d208ec3190636238408e8f57026a053a16cd151075643f208ec11d05b2238418d86c72599047618d825b00ce3fa408e80ab1d5a00ec07085710e2a1a2c01a425b8d861b140338fe90156047409a8cba823b096c08e9094927b18248fa493ba0aa243e3de890e92731ed454747f98cc60f12200c1e719150b8e17184008f1f198c334886115a61cb22cec7f90b3a1f9c195840084fb1e3c8a9914104fa3eca3bdc7f90b3a1f9c195877b215d245618884ae805f3ecc81f9141229e454c3b7802e825304a48a846418c820a0411480110092479407942ff85fe2452495d21b0521249e992877c924b09dc1ce49219a6e2184129426d802209b240cc83f03ee20923e6ca590f5a2972093c1271485024640c87cd1efe02448144057a04e3f5c97880568f0307dc0f989e685fb0bf47d941278f02049c81f491d94a607dc4fd436186c248b248cc03f1db50bf6096900c853b0bf43d9829c922f04cc5174263971a432a12fc26304be45c213bc7710ee647c4030426584ca09da078c0f104c609847e34279a1fe09e48784277a1c609dc7ce47e983ea2a3a132c7e91f6609948a047e984c21fa2477c8ef1fae049c7bf49158f4e36aa489c5c90b9a475a488c1f71591243e3d78d96921b39143d88e1e91ff38943d68e208a3b2a343d68a9086d70dac28e488d916e07dc67787af19e9204644688108fcb23fc3f2490999a61eac66a47e183ee0adc0f8883e89cb173472387e109c9241645b81f703ea28ba1b5c7af06d5240e43089018efa173404d48ff8f72257247ec7b91bad23ee87e913105ea463a470c25b24c243c212dc8e104b629bc85f48e19f2209647df426980c609a217dce411be90bde7d482f71f9109ce17d827322e2096486648dfa326345c825427591c23f22111c8df0f6e088a139d2f905f509c613890cd1f2209f485f427184ea09c41398fc691f333243d88cd484eb45c413a8fbe91df048c0968f8291d740a47fc82f5200123a6867903505fe431a2bdd27b1c82158c2bd47d98fb22bca473cd6304a523867d48d171f05237e68587b119e51f163e287b70f6236c217bc2f51f390bc646f82f722020bc489a48dfa25a460c17a90f891933ab42b58c5c85f743fc84a827321e10bde17d82f721b510362b1840d0af5099e8a991410956099c18890e2917f07f456647d58faa3ba441848bda01a048c81f42e7a0620b9c83048b7972e1ec45d048b382760a2a1afc35f115f1eec3d88c30915b301c451c7af1819037e45180de915300640098098914b1cd4239434186822e7a006c12f0019228e01d8286913f399c416489d89661d4a10dc21b18b5224632b8a8a911b1ef455042dfa2460b7c8b54455892a115464548858966085a3a7c74f0eed220652e87ab14b521fe3db8a6890cb1edc4f8486393e61eac4f8485d8e86130467b485ba046049482348599bfa321a424ccf724ce1d0a422c067094e20fc19287c49087129c41fccb1151d1f563968d3710611f3e3ea87ce86c30d8481e82dd207120f642e84aa86c30b841b0412f825e4092094c1291f8920c6144866725411cb6396828e905f1e9c8a6482d935a1ec44e94829807e228a408caa10f761edc72f480f9022203a412cb55141520861a18b9e903f2ab43d58aaa903b29643d98a5a8d771eb46564185830a1aea40dc8651b51147628e8d02903340a41748ff8902f2b343d58ace8fd71fac409c7b70f6230ca408c7b70f62392a407ce230f563892235c46b18621eac617480b94121eb45064809985a1eac6154807946e1eb451d48058b5a158a401caf119f62aba3fed2b316e518e624a86388ff320646d347f38c122344336c77d0b5a19b2030c0970136174403047ef8f5a30b23f5cc0b0f56303213dc27b04c243fa3f4c25f1f7d09de13b90f08fcf2aa43d68aac8fcb25943d987ad1cc51f8e55587b315511f663d58af48fab1edc3dd8aae8f9f2a3c3d98a8c8f8b1f946ca478f8f1e3f1c13b91708f1f09ec13c8fbe8f0304cc514451d8f563412171c51d05c60b84826477ba2a609cc8a0429b89460a6a094c12920911db6823903f209a411410091c50fdd05562848738819f055406747638c9a32e4466474d816a4752281c6470a061b5a39cc7110e711d163898cc0814300ec09d80a08e73197414291e688d31914922445b977a1ce45f9445180763bc2226c46908a2113422d8bfc88a32eec2288bc68e730a4c4b347318d52217c8cc82ac88d32ef45f984671819117601d922a889f11a422e844f1c6d11a66458ca708a231ea22ec45d08d237fa396c03b1d9903d683982af1fca050c15a810101ea3ed4834472b855e02242234225873e089402481a88e3304d414345358a6a1fca0a9c15325b11c1e70b84c11c3d1c060fb80c101922a1a349c611258919ce23e8d971b9237b4702845f101108263b182088ab33cfc34d435d8006040c21386de82d705ac1ae8a608a4719cc26092bc81b7036c796410d8a46043229ac8770a6911862308692806f00dc39640cf832e1562065c0cf01951bfe24388de863f11e418f4217842e3bba31ac4bb0c691b761cd809c846f1d6c11b45db826a204a068c47b01a10b3616685da8db3002c60246bb88c2))) (q (q (ReplayFast.packedGroup 6 0x1aa412b83ed042e0434366930b0402017434886850116021c01b85790272037a01bc685042e4c543b3819712ae1a24304890d0e2e0b4420a9087067a46148c884c1006d0176100880507da085c08686cd014a0b3c12b863b111a1efc16c85090af204e434b875d0cc2158c2ef85e90bde1e8c3b987cb00ba31f4456829b894e46aa100c80507da085c08686cd26160abc3a2895705b2432c8a8918f21fa461410082e90ffe0a6c8b7410d87da085c12b88050c76029435480670da622cc2fd86230d0a1a0c3ae888d0f7e13548e6894b1152174414c928f021a3f2c0c385370f2a46646b848a99152475226accd123a904362e880850cc21d7434186230bf606949478961030e04346b843ed84ae1c4c16c88fc84af20140528753006a39bc38986c30d8a4c2c03382570d021a3c51384d907da022c04388db06be0ca40fb84d52046406c47f84c103a61dac70c48db8ea600d436186c511b50fb601a87530d8a019c361897d0652409212bc753006a1b1403386c3100a029405983ed065240347fc82571fe125f60578cba900b12cc402494b9dca3cdc15f8e9a927f18a444f4805900a2384143888c9167085c35486d3086e227c8d4480591c22014052868d0e2622cc16786c5025e051c28f48b3814a201447087131166249e03380a511fa121c34689270d8602d428f49278e261a3438180e3025e02444fb80c9146123f634587130d1a088c36185a7128233a47848ced24ce339a402c80511c20a1c1794805850e2012097d151025e3f12098c13105f922ce8e68146900b238440280a5053a00c43628807016b1aa48e682ab016a23ba402c8e1050e02ca384c0350ea61b1436180e311651c1638487048cff1ebc49f40df8ab6231430488d10f461de42ef8804814b12cc05280df042d09ee01f892681bf037c13d803f014a252c19688fd00b625f409c87150d1a1a2c33f848f128a026458784b70e6e48a24bec05b065a00fc04b897712fa12dc3fd9257247925f601f805b012e1ddc2b0925f0fc125ee16a80ab247125de01f864704524c9425b877c812f1a34345809684f7029410b80a504f625ce078896d851a088a47ec36106361f123f0c7e10fd509ee052894b0d1a099411140a59296037c32380a504f600fc17b87770e821ccc90286b90fe6188c44f48eb807e344c77d42f78c8e1b14114925d241509ee05282f701e20a3444640f181e209ec87145138192024217bc0df1296029414682f18d8a344c90a40a59296037c28982f711d61b3405282850d2223f44b68579020a040c49d82f11256120a4b6c0df1296144c47580a5050a1a4447e82d5028d23f636682d50b0218de0068e1a814b23ac35c80df0a260bdc4a586470c6e23f401f80a5128a04e49928741032e066a31bc8eb0d721b3428982f71296037c32388fd007e251477887450c6e0a6247ec51312e523ae28982f71296037c033848f086e25cc12a86910d0a25b408f897711d624ec0828003235215e44bd915111fa0ad4251912292f715e48124977808a04dc0cb91a9116125b6323896d12ee399c35b858112ad25de70d882d001a46a42c0496d808a25b24b9c2651119144e4a580df0e061a34362871323c2019c247800d04ca2504289915092e3344c6a6496d85aa02ac0708543032e46a2382d1550e0a454a4afc04505aa3122384c7090e16464a13dc0f104f523f62898709226a0ad481447e391fa1f8a4acc2b51f51252e4a5889c901b40a48008d171fad09ee13d8f9c8a2b3f9481185912055144e4758349104e203428982b50a2909e609282b52079097e12f8278801b00348a8494b8966252a4aac2d5082d252e06f803512aa257c08f826104aa25944b5828502721c52475c94b11d60ad44ac496b806a1b14033870306be0ca40fb8091a01a02447fc49658d8a258e36180451161098601a86c500ce191c8f08229016600fc194900d1ff209847bf495f86be14760fb81f50a3925760998f7e916700d4362806706be0ca40fb900d1efe04bc28e4719808a3b1a194c03506be1b0c0fb80c911fd047628e81f706bd037e08e816301be0ca445984b30e3122ce34688b30e29256e09d8714865312cc1944959a1b60ba489a432981be058c08e83290e331c6417b432981be058c01a86c500ce0ca44aac3610636086a06fc4b301be25543a9821702c6047436685430d6e10dc0cb8d0892af4544384918e81bf255408e816305ee02ac06f4955896604744a880350d1a0a224a8c3ab02c524fe3da8ab29037206c3d787b51b61039e271893f0bbe17bc07344378e6610da49fc6d3122f1a9c27147bb95161eec55448fb9dca3cdc1588000823b12cc08e48958c8628ca3f3cb6d0f721eb45b8435b8fce1ebc3dc8ab0865f1824549411d823a22340b1811d11c2029412d42f786c20c6c49d40a580b602941b0893a84b709cc47080a105b1047612d8223023a096c1ad82f70d8a019c47c8361065304dc05e42f786523f7c1b0894b11f6232417b8917065e1edc51c43298d8a019c47c894b112a0c8c517425b823a238449f825b0f8a0d844a5813506522a8a12dc2730e26238408e86c30d661b1412d806706c23fa401d819704361a2c072813f013124fe08e893f0f8a252c194832b107d252e871910d05ea455249fc27311c2047436186c504b6019c1b08fe9007614e404b868b0435) (ReplayFast.packedGroup 6 0x2384210805b061a096c0b140e9800e03a4259888c81e31cfc25240e98256046c003803704e603c4323803f01ea08a4164836104ce344c074881a84cf344c10b4261918a1c7c8d3425fa2a21c2c8c6412b8256046c00380370d4618ec210865d04661bdc4a9856d1d421b3c0b385df127908ae3758361103504ae259812a82bb049c721412b8236001c10b888d025609cc0aac6471a2603d2095c0071c3600dc09591e111de055406f412b806e1a8c003865d0dee08cc2b2888d11c21d1416c411b806e3a4400382f304e6191c3f280f5196e1d4a07bd131023643f206fd02501be454207ac27301e200fc11540e984be099a05ad02504f24542003c4b3000d01d601880e2807344cc15a9026800f00dc387870d000e00e403a86c50d821b1c01a832d0f8a203c074805b016a0b244bb84b70ff61df498f85c922a2217487d82dd225d03a6362870f0e1a03c4111828b05aa00348a88147108501d600380370e1e1a8c033886b00ea250c323803f241608a40748035065a35242b985610e8e17442e68cf7247a04d43f581f7056e057407a829081d300dc3878007007221ac03a8943007e019c17b821b01d2454419480f6822f031495540e9826a1c6203ac0370e1a03c44b6803700721c3c351870d01d21394033800710d601d432386c312e2169c17b8f09001a004400980170092051c08b891d0dc21bbc399851509261c041918a0281d300dc033800710d603a403a40f79ff20b7480040e9806a258c387800d028e047202bcce70f6233e201cc00701d200dc387870d062a1bcc00180390d8a1b043638035101e015c035805b01ee00fc4bb83af096e084c92b877d0ff61ddc67b85b10e8648f455d918109ee0f64080844b10b103de0038057006e00e4363830d259a058a02bc0390d8a00dc3868972807300dc37980030de2001c18683150e1e1c34351806700ae03dc323803f075e482c11485a1006a1b0c3a4873b11620d7c194918103ee3fe480d92cf007103de2ed816280af019c01b86f300061bc400383150e1e1c3435180f100ae191c1d780f711a2084c0e9822319ee168492b8d4d233600348a88147107e21fc4328495025503de0338057006e001c387803505ce1b0c07b9305028d095e13284c10851015e01b8007061a01d2003c0370e1e1c343518167016a191c00386c505921b1c01a8361101e23443e283af04261fec12b4007816a191c01b870f02ce1a8c02b803511a2001c3e283610552163c009925724163524266856119ee1fac0fb82b702ba0b42003c057006a02d432380370e1e059c35186f1000e00fc90585a10451001e02b80370e1a00d405a86a30e1e059c32388d1075e084c67b86f105b61b5c29580f10446168492b8d4d119a466c4779273107e218c43f815f20c242247c480072109015e05a805704c200fc17b821b1a5e0d82130c057016a00dc387870d04c20bdc4b8801311de05047da83611239098610d8361111623bc0a0811c80af00dc351870f02ce1bc402b81d38c12440a02bc0b50d8600dc351870f02ce1bc4281864d00ce1c34381826104aa0ba41af832903ee015c4aa808b011e46340f981d30ed22d3a174c0b5006e1c3c0a282e7823a255400642d185ce41ca163d1ad0521095e67b86ad0e85084e2e487350ee90806158912e82cf12ec25e855c816b00dc3868289016904961328067023a25f40629024816b00dc386827304461b1405a8d2f0de6000c11186bd0d4602cc468870d06161bc4304893d0eea17842d885d102cd02d601b870d04e6088c052c6c500ce01d638780bc80ab1c4c0a14037896600dc3828055014a1aa43a98217105a225403a4055806e029435480b50c8e0b2438a80550aea1b5c16380a5006e1c0c05a8055023e1c542ba86a90592191c36b8031024a09542bb91db00ce080409d81390652015a100c0a5006e1c0c05a8055023e1c542ba86a90592191c36b8031024a0954109896a824b0b24323806723c208a401f80f1024a22da02ac4b300aa00dc38a80a5016a0b2432386a904ae1b5c01a832d0a86234492b82d1007e080411642d18fd604c43c04257814a02d41648257058f487c17b4257816a029436182c700aa095401b87150592019c381811d04ae4c743a68057018a099647f87b10705015e8068ff900ae408a12bc11d0d860b1c098c2fd0262257202ac0a500aa02d2100c66d0b4102d601b82890169043600c9270816b043436380370e2a159c00185710aea09cc36186bf014a1aa414e851f11a24cac04d80b4821b00dc144810d006e09cc2598222821b00dc14486c5006e04340188273014a1aa476882a708f20ce2086c03704e61c5436280670e06029405985a7021a047c2b78577239a22dc0fb812519d2339c6768ceb00d603243e1412583ee144c674410d806e09cc4824091945e1ec451d40758fe61dda01bc0a5006e024403a84b3059218ec354875311661a141f7407599360b2435487130d864734097810d100601d4939410d859218ec34692208123029401b8c9b26121c4c0488213028d024601b80a526120b2464d809104ca249a048c0a5006e4c241648713058e04342438c9b025e1c0c033812504aa02444058c170f5a2a72092c265100d043664d8713025e0434346811c821b0b2431d9220806f12cc01b40df824a412202ec475054d00de402863b014a)) (q (ReplayFast.packedGroup 6 0x1c8440787430b2633da17ec22b05df1c4c0a242e99f520ac47c84201a19208048a74079817a019c03f822b084e001c25982e904fe0a0c0478fe90e2a1aa42ba8f6500f20bae36b8895006901e614d80671fd21aa4003807905cf1af4315820909b20b9a174c22b00fe02f42598067084e1c0c12a811f028249cc3898577051e476c01782a705ba34ba173c2570652408a16ec6470d521b5c8ed800704820c0c28182090c72095c8c4918722da45fc3b782d18f4e38ea153c02f05c600e40ab81210ede128c28b82a684af095c163ce1d0f5a3862153c6310cf619d427986511f91055e0ab9022817b01fc11584270e06095408f8007055e1b1c05e827f0506023c7b28715027612cc14d803305431b1c3628035101e12dc948885c8067408c86491870066453a05ec22b0d8a01fc00380bd05aa0a3c3468275896600d205ec6c7055e1c0c12a811f02821c4c2bb828f23b60b2401780bd094604868b9901b07f6448a05ec70304aa047c0b18141050215dc8ed802f0696209c41187dd0fae474c4068275017a055c31884f31d5604848264157a3120fec89740bd91be44ca052cb310f562cba03fc22b0e1e1c3400386670d46109c0528f3d017a12cc01a85a11a9222544688e410efa4cac1538b050e361cd41b485270b620a3c2f8815700fd00ce0198fce817b001c052822b0d8a34bc3338427144e1b1403386c30e1e0a8405e86671a9a4c1439d860c814b08ac387870d000e199c3518427047e0c1c18884ab014a00d42d0889511a21df499585b1054e0a3c0b1803b11420a42153c27f1a9a0502052c007060e08ac052822b000e1c3c13f814485433fa413f8140846b2454003422b910a001c11586df04f208d4445828585c612cc49d4235800e08ac36f8279096624ec17186a9054e001c11586df04f212cc49d82e305921b3415786a90ea6095415088e9046a18843318f8d0e0a023c7b282850ed90a8635486cb10560984122847c82af05e40ab4285850a455417f914c850b0bbc175918284c32344304826084f31a8c333837906b218aa115c2790d52001c2598753042e0904115828505420b1c03380bd09661d4c13c8619000e085c142855b0d3e08ac12082a1058e10dc8d4813b05360a3c3488579123616b42e085bf03621de43a0817911a60b3e5a987af169909e6003824104560a1425982170ea610dc2ad82788543085c3a982a102c6225445942a18ab610dc8d48647050209fc31588c502821a9c3b182a0858f0a044b842a19e16390474642858456001c12086a3062212bc3a98217086e0a1430e889e850b001c12086a304560c442578753042e10dc13cc689041108ae0038241047a08ac16782790ab60c742598753042e1ae43658609127a3f2c2f0847e84f308ac00382410d460c442578753042e1b2c49f80d70d96034c0038241047e3afc30488c5234e46b47e582370a8a1024148422b800e090411581630d520c1c181855b09561d4c10b823584120a0c09e422b800e09fc09e42098c121dda0aac0df0a1223ba08dc1f7187503de4488657127103a60ef8290806f1eec3dc8e38801b1a8c37b4007800e12cc10b8155001a046c07480370d46225414682890eee022c043879b0e821ccc248908104b60abc332877d0b6208ac12f915101ee1bf482a823506c103de08f825505b60d1441180f7062a0404104918108aa2cd207bc0f7209108ae00384b3042e0554074828d0512046c3bb874109221b3401b86a30f362254399825b001a021c840808f011604e42bc83610dea243c3d24155896608ac003803708420034351865d0dee0414074811b0c7609e4045828502c60c2c4598155054218a4163807e84f308ac0038037001a1a8c32e8f210ded09ce3d88c2c8457001c10b803708420034351865d0dee041408d80e9045604ec13982cf062e09e42df87710c4a4a3213cc11b000e085c01b86a30cba108400686f7020a0c5c0b3863b127a18242ef87790b5a4a32139c2170c7609e2115c2170c760a1c16a8278801b046c0748007006e1a8c00684210df21994115828d05121df4995803f0b9a48f2115c037001a10840748007051208ac01b800d084203a408d828d051200fc00386a30df2199456982731a26124484086cd06c2160406f825f14ad09ce01b8007001a108408d80e9096609cc10b400d89660032145c67f103d003608d80e9000e00dc35182171c360b44186828b02c6191c006805b007e0a143bb879b0e66096c332877d26560ec2006c6a3001a155c95686f70afe14f432e82d98b9a2f92145c2d1000e085c14586cd259a0a2c16a828701d10b460038e1b042e046c01b86a305a223bc06f82d90d961b343a28bdf0afa1bd449f8d4685b3001c70d82d101be23bc08d80e9006e085c44a82d905121ddc3a0849085b3197434887391166058a168c007042e046c07480370d462254139865d0d220a2c36682d50b020a1c0b38e870ba2066e304819a851700dc074811b000e085c139865d112a1a8c13cc43702a909ce4b8828884cf1bfc0fd8d1084b7085c44f893c82ab227c344412b8f2a0e1208dc0071139043e9418dd30f5e376a074c4b301d103d68c68fc509e64612074c0e90236001c01b8217111a03d40aa91e10c8e085c35184210cba1bdc082810f0aae386c0978945007e024c14c875b113e234207ac88d04e6) (ReplayFast.packedGroup 6 0x85a032c007048200a4259802b00ca049c00680b7001a206205bc7150ab61af436186b3142202f46a385ad0b9a3c242064065805612cc0038241047a0034387831102ce04a4029883f108618bc8a684570c65014e35181d2805712cc00681271c3500a600680070cc618ec01480530e1a1c4c2ad84b300561a6408e8155025247848e684710a1613fc18e83d107a600d43628a2700ce162c40a85c48057014c386855b005218ec0038663001a1a2c015805f013611c404b839d007e00ec0b186a9060618ac38d8614805700340298713025212cc40c84b300a61c342ad863b001a1acc1ea814f0bc200ac1ce85d303c500ae02980070e1a156c31d86b3029e1784362802901ca12cc00680f300ca00ac09f830303c2078a029c029000e198c1e2863b0d2e003402980b70ab6085c70d8155019e04a402f91cd007611c48fe8f69063a0f441ce826f04ee0cc479b40cf8ab6150c07384e30d7202f205bc663078a18ec351893f0336085a029c029000e198c1e2863b0d2e003493780cd01e611c4008801d00a604a4117828b1f32231405b80f10f45014e003863b005249bc0298471001a033c14588ef0a86245c36740cfa4de03cc00e80b70a8609bc29c40b780a611c433183c511de0bfa029c0f3003a198c1e2863b0d2e17343518053108223446724029801a001c14184b300521c4c3468129023900a62598753000e0a0c00686911c3600a4477407785d23eca014c00902510036014800d23c202dc03b80cf11160b8c0698715027609c447c80311211034e01480cf000e02dc38986630255033e03b80b7005200348f080cf01a61c5409d827101ad034e0678029016e1c4c0038663084e00348f080d7046600d43628a2700ce08d439d82bd0416432a067c077016e00a400691e1000e033c38a85750aee04ec234827101a6088c36285a701d2019a03fc07f0eed03a645b80e903ee46241008cf50f4e0c0c8bf40d3805200348f080b700ee1c5409d8271006228741bb40cf80ee02dc2138029001a478400387130d160394119822304f2091c17791cd00764c9418e809907a2184c1ce840704d6034c033881511f60efc7b980ce81a71b1c069880f114e2172135d16d229e09ac86442798e2608d623881448467001c937847105de02da072c63b0cc61b0c36286b30c12289c46288d10e3e039407983cf1b0d01de05b8029000e199c38780770257087c0a240d7816600c414e40bd8c12189203bc007062201dc05e84af006902f60038307016e1c3c014800d23c2251a03bc007016e1c34014800d23c201dc11a822304e2017c0618e9f1a6e0a4203bc007062202dc38686670d46109c35e80311a8e24f42d885d10bc201da05bc00d016e222c00386df04f20a1205bc885000e00a400680bd00ce02dc8f084b3061502de8f086630c761a5c3fc85cd086e035c2ad862b23521aa447d8815063a12cc05b875f07a211ec6a185c50d3e0a440ad8e9481af18ec33186a302561bda05ec885001a00a48f080070466156c13787050616035c05e82f281af09bc35c86cb11a2035a185c88d017b09c409d80bc81af035c8f08a6326560334185827100be04ec99280990eea03c4286430b95de0bae0f98b9a84df1ae4365819b0ff108ce35c86cb001a035c01491e1000e199c18886f7025608cc25787528467001c33386b90d96050449f888d1a8e09c402f93248283199c35c86cb14c6344c061801b003a0d8c130412b8cce3a44095823281d322dc0fb8ce919ce1304676405592b23dfa006c4b301d200342ad80290282015438a8575054a058c35482eb054a058c0338ff50bce252c18580b3065209ba185c7770f361e5454c42a58c8e4854114803f04fa02cc11182a505bb1acc104405580aa03a20a0c4b301d200342ad8029000e1b1436380350446203c25b87fb02824cac13e877d11b23d942e4885d05ba453a0a0c0e90d8a12cc01a800d0ab6001c25b87fb0d8e203c01482230d6a1b043318713161e0504452930b10ba45448b6826b219223644a285d10ae5001600281628337198c34b85cd033503a62598029111a085c3a980e9001a24ec17186a90ab6047c003889508060bfc46887770efa1e6c3ca85a90e6103a62598029111a085c3a9800d0ab6047c003889505fe1ddc13e87411232058c354830304122344430877d0b6203a217fc8950ab6198c34b85cd03361ae435481630056350c1d042fd8d520b24323858e84df40341378ff085bb461c13790c8817b4544865826f231900ae0b1806704524724008803f01e61c1413e82a6801b00a40038667001a109c386870f0282017c10f8251060e058c323803f12ee08a4362926f0069003600380290056199c35181630c8e02f40068753042e24fc2fd893c801b00ac0b1864725fe191c33386a3001a1d4c095823304571ddc1048733113d04ae2b68ea10b9a059c2ef832e817b001c35184af0cce0c4437c407f82561df203cc1f7115d00be4179154805301fc115800700f200a4141895a805301e405e807f0456109c3818255023e0bf438a828f0aea15dc323931f096600bc01482dd111500a6115842700fe02f403c80bf05fa0a3c38a85750aee353402284b305fe0954381811f0c8e4c7c017829b05c60d2441387dd006a001c359821b0482140c3a48257231646248c3802922d90bfe17b8d490e8e)))) (q (q (q (ReplayFast.packedGroup 6 0xc3c18980350ea61af436186c50d6623140338065051e1c544b287630aee12341734065800e001400683050056009c01a8241020a000c3a98a2709b21b1403386c3047a0c3c287868f118608042468256805704d413f8162804f001c0028313001a04140018101023e0c1412a802700561c141478777042e1c542ba8577026e476c02982a10ac2497c148405382ae453a015c007000a0c3c189800d020a000c0808241004e1c14147877705ba08243a086b70d7223342278f0b0af24602013c101047a0c3c18983050a1e1a340b1813712ae123459a8e37191611bc8c0400d861e12ba002c00700560014029821f0cce009c006805f12ea0a7440182e30656222c45e405f843e19a402f835712422402029c02704ea014c2ad80b50056001c002800d04fe0a0c02f806502c61e3c46380e480cb017c14189210d5203a40324053816a009c002800d0e1e014c25987cf19b6037c445915122620b848244053800e00ac141800504fe1a8c0068052816b009c4424065821a0ab2029c8311a6e3ba43ea810d055a058a013c0070056017c002800d00a6009c10f83570cce019436186c5016a019a032c7050b3a0bf43bd402780a6001400680650d861b140338027016b12cc08e826504360b8c4458116804f019435986c50d861af4015800704fe0a0c0298005001a199c418870f02ce289c46280270d8a019c361811d024a0c6405a40278ec2162c033805f0956009c02e871f02c620543cd845c80cb2274029c0070056017c002800d00a6087c16583570c46030a029c0070056017c002800d050609fc49080370ab6014c36286b31ef603a4072810d016d014e003802b00be0014141892104fe0034029878f0e5a3ba412940538056001c0028283001a00dc029855b112a09fc0b180df0d5201944688ad280a700342598e1a806f017c14189210eee09fc3518667106218247748017012900ae0738053006e00140068007005603c4477812911161c4c17180cf121103c628f888105c61aa417e827106ae006415640e780a600dc00680f10e1a1c3c09480e681232a143db8a9680a700dc002800d0122222c07b82e300a6049c40e4053800a024444580f705c600dc00680071036220434681290a860a3c16a80530a72187c353857b04a503de0488037001a1a8c07b813b0fc604a42a180531c6a0a3a09dc8030e1e04a207bc0070cce1a8c04880370966085c386870f02ce16847594091806e00344778803012223bc01b8005001a0a2c440868d01ee0b8a095c1f7102503de14782c91a5d02464778037001a12cc07b87cf0e1e059c38680070cce1a8c01b8005001a1394048884522a1024636384b7161e203c109885d1e12461201bc037001a0eac048800d11de12cc08e4037806e03c4002888b01220b8c42b40f1800a001c069c6a3234100de048800d11de12cc01b4091801a00ac36186c501c6024401586c3000a003400380d306ae093c12586670e2a0bc42bd885f02c5034e362801100320bdc05bcfb502c5024601586c50d860034071802b0d1a001c04881670e2a199c16e409180561a3436280070b4e1b0c3818005001a1c3c05b866b11de09540338501081a1ac415340659c8216042bf86b70a6e46842b140298a021442002c005096600d40148005096600341d58752805300142598035001a0014259811d00521d4c36186c500ce02cc1328333018a4032014c005005209d2029c64705aa1b5a014c007000a00a4006805304fe019436186c500ce0244255811d04ca031420b84ab01be3fd4277900d0e1e4bc419b82d1205102463628303082e058a032c0051139014e0038005005200340298065024e0472032c06512aa0a3a032c6b30d8a1b0c47780670e06090412a828f107a12ac2ad87150606140c28082a680a70014006812706b50016014800700ca014c069800500be34dc2e88d6304a10016006800501221f82074c89511a21fea069c091000a085a048c007001a00a4032805300be02448fe8d3710c20942048c007001a00a4032805311d602442ad81630d52030e44a820911a2240a048c05f060e030c69b91fd1052058a002c00700a6017c0328029001a49bc1288669265609ec8fe800480a700a40328053024e024205ec077202613cc1004091801a09f4048405380ca003401480d323c209c402981270a3d014e01480d300a602f438a8543001a0c62069c0650052003447780d301cf09f428f40d3805202f4032800705e20012067c8ef23c209c205ec065005202f447791e104e2033a05ec05300521c14032800d04fa28d2029c00d000e199c18880bd0e1e059c09484ab00a6206205ec0070cce1a8c03280bd003a1874128926f127d02f60328029001a02f48f0827102b9033e032800d02b902f600383070cce1a8c0328029001a23bc0b186470c56386c1458141086d0196014800d000e019413f80bd019e156c38a80d30a86039425b80e281cb495c3fd872c81a7001c006802900ca02f4067855b048212cc3bb889504fe08fc0b186a90c562344104873524ae1fec3a18cf7021a490406984c1101e1b1c8ea40d3a29e216c42140cf8eee09fc11f870f060e059c68a816324ae1fec2ee40bd8052001c0328777112a09fc120800d096602f42ad8217041223143cd8733234e46a4354806701ce058c7b488fb08b902f644a86a30456) (ReplayFast.packedGroup 6 0x4c946a1850e801b001c002800d0012018c0138357096600aa006c00700120014013806306ae12cc3cb800d23c2222c13880b3111a1b142d3871500ce129409b80bd10ea15ac02b400d800e00240028027245e188c0318357096600340b1827117521b1444640278966001c0028009060a009c8f08029006e00d4111821704e21a2c3a18039008a019c03b8071103101162598007004e00248f08029006e088c01a821704e21a2c389875f065a09243638b0f101e11a401a88a5109100e601c8034806f001c0028009004e478418284b3006e02cc3a982710d8a1c4c4a140378052009c00284b3006e1b0c36280e3007304044954037806e001c01482490012009c8f084b3000a2234138863b0d2e17343af83050ef21ccc3cd825b0d72019c198807707f2137a01bc009004e12cc00380050f2e00a408081372436255c14d8eca8053002401391e1000e001418284b300c63d0407982710166223411185a70d8a129403380bd05b2015a013c0290966001c0028009060a058c1248037006a1d7c10b830f0446011493d84cd04fa1d0c04f91d722a218e401c8067004e01cc15b85d10c8100e6259832d0072085a022c005005212cc0038009060a058c1248037006a1d7c1968217242a484c01cc6b50d8e2c3c259832d042e0024111803504fa03a4452871300aa461201bc647096600dc3148627002e39bc17b889e806f002401b86c5144e1cec90a4037896600240038753111a191c13e819b0d2e1ae42e68d43242900a600280070966002403180f3005200ae13e822280530014003830502c6002403180f31e82188c006c4b3001209f444686c50549002600380050012003413f84b3113a014c0158038801b00240038005006e00a4032800d00a600e64a88034801b019401b800d000e00140318039008a3c0a032c009096600d401b8005000e002401484b300a6058c09b894680a72ea43628034808b12b478c4039806e00340198004806f00240028037007202ac259803505aa1b0c9824039806e001405582d5000e0a0400491c7000a04dc12f84b3053638cc8c6876f22dd00de01b800904e900de0148009001a1b0c3628067096600dc10d811d022e099201bc007000a0034004802909661b140338065006e086c19490010a4a4032014c89d00130034003800500c60024346802904fe248403785cd007204d43964039800e0014014800d04fe00ce8da8162805300243468005051e00a401c8715008a00ca01cc02900121a34147800512be014a014c02900121a341478d49096600140038039026e353438a87370cce0cb4582406f91c6239a019c0090d1a00e4003800500c6003449084b30065014e01c802900121a3414784b3000a001c37d8149025e0bec4718091122603d201cc007000a0024346828f00ca00a444a84b30e06003412a8063023e00dc38a865b0aea15dc98f80530072015436b85c90c3e238c129406585922ea202ac85d101d00e634682a0806f001c00286fb028d00a60048d490d1a0a3c003800500c6003449084b304aa1b0c36286b312e2169c92e82f700ca1ccc3ca879b0c9a019c5d480150cce09146b18f0b004e0d9c2d48029006704c414d802f8f02280a014c71518f2004c381811f0ade014c14d8c6f0a5217d40ea8673005e048401c84f31bca37041f08b44804f01547d940098966085c00380090506009c00680370e0a001403189210b85009e0038009112a0a0c3bb827f04aa001408f802b027204d404780870d522ea4259825f05360abc4d68e1711a21df42e4925b1c5600cc26384c504c64542004c00d000a00a478c8ee9051e009c25984211c3646d40b1800924360a6c4ab8e1700de2d32014c4b3042e001c1408027096625c40988e1a804f003400280271e323ba40038245051e12cc210893b00520f3c8da81631f3e04dc4ab921b091a2d348a881a105bd00a610b8895000a00a40b1813712ae065c14d869f118a1054252823723521c1c8c24029842e1aa4459893f04c1009e003800500c6003414089210eee12cc10b893b01a61d0438280270052091459a807f014618f203fce37169a370c23683e122d500a641682810eee085c3998253234e1d7c3be91bd1df1009e00382810eee12cc10b879b12e2047c0068005004e19a4122877d0906173408181d5028e01fc29b8578804f001c140800d01a61c1441682170e821ccc39f897104aa001403182530c12469c8d48ee90d5223344868053082a130438381f7181d00360028007060a0c4c1878241004e0034141827f0e0a058c25580a9007602ac4728029016b1d4c944803480531ddc01480e50e2a4a243ad8543065a2c3c0704029842e20b439987950f36469c8d4922a801b00140038313001a00a43a9802704820c1405a828f0e261c2205ac255000e0a0401a86470ea61c0c00286c30d8a1acc38c8e6f023a0994033862b0a06031438b864d2002409c811902925e2081435084b48053001c002800d004e0c14014828f02c61a4434680091c363f1409991508053009c002800706260a040148715016a0116022897a816b001c120828100520194002830f001a009c098848d107d019616e801705ed00a600382810eee00141898705001a009c1208217105a1cfc4b88733235200a431b400d800e00340024027800e0014182802b004e003408280030482)) (q (ReplayFast.packedGroup 6 0x79c00087ad1951026621c809900ad0246031800101420bb2032c06501210286000807300ae17ac3d6855108d5018e03180011572302c3f48001136201cc638803480c7018c0508035000202ac3d68e10815704943c38073000210e40338057067e0d7405587ad08d637dc5f58c730eae32f472780bd91aa3932055c35d0f3e46ca050c063000202843d68852814301cc069812480c701cc0008063015601cc2e88001017a019c21c89b1014102f6039818910020e941d485d103622a940008057055e111424c8d490242181434580bd0d5e007426b803f06dd02f60c480de815701cc030805680e701cc0fb8001117d01ce0008c57015601cc0008c570002020c02b80010872019c05e80e503e625e4235805700021d640f9878717de030c21c8067052602fa061c5770aea15bc6088c190fa2307205fc057000210e40338d2f2226449c190819d01ee2e7a05ecb41166e2b3458d80e90f0e1d5c2c18cbd11aa39343d48b610db607d410789f08157000455c808280e70004055806708722d4400080728157000407a808281473abc2838f45020a1bcc04591c1019a0c6a050c47d0312341a030c61324360ea41cd80608133174419f84b1154a062c090811710d21a1c04c8507020a1bcc8e0831a8133000c01280fd0ae61bb457d40778ade3d140828eaf037613ac04c4001800201dc3d580aa813f2e2c0fb8c9080ef1eac0008077150607d45fe40778f5600044d18077168631c43d98e1280ef1eac00080a280d702f40fa81f313c900ee4ca8c708003000401a87ab007602fc01d87ab00024d5201dc03b0ba21eac03581f7126a3bf4062406b807617443d58001181a26cc77e8b7a80c317440c4860b0ebe22d48ff83db0d1a197a01dc7ab007607dc061403b8f56033c000c0010075003e0c68e9f01bd000615784450f56028409380a10f5600043d9809e8003003c0c482af00ae2ae424c84b107820a4c00084490cf2002c2c28601014204bc3d583fd0d3a0484035838102de0e9433786870d1a1a2c31680970572018401f801d0e261d442cd8ce3174233e403b8cfc8143003c09781330252015c2588485067e0abc08b8121011621a42478343175a1a1c045807d154a17442b781390e220284001831b0cb20a8c2b94133801e1eac097805709620f040c482af077a1264037813305261fb419f87b3053a37e4190834722263d3c1a84133877a04c61ae8c70825f3c1c02b800f044e04a63d587b3174611aa093c12703ce07b45064127971607d4512412588d607d44014121a6561ddc1d48eb4822f17447a885e3035101160228b7e821b06241c092310351003e00780ef8f560ed2007c2af088a2ae400740c7818e07cc0fd8a0c818f2b3c0fa89f2801f03d43d582af0f0a015c207810d03e607ec4998931178e2fc42358a0d0526045c2bb85750ade304c60d8c1f001e1e4c3908fcb1a921ddc5d0862d09320d1a007c51b08be0a4c46588cf108e21ec43c8de1080a22ac2a685330a5e06fc0de835501de1b9c37280c70986003a08bcbc7055e015c6979113224e0c840ce8ba101ef03dc835410d8f661eac3c2805716722b3c58e87fd03ea160c4f9884d108e21dc465810d0aea15bc5ae8b6301923f52086c293055e1e1402b840f1a5e444c19087d9186a352207bc3a91a9103d61578f07088903a62318467161902ce71e81f71865015e02b80b301d203ce5d28c3281d3015c05987af1069015e3f280e90166174402b87af1866276477e80f183ea2aca02bc0e90ba202cc61589d11dfa015a031c5d117f6268477e806281d302cc3b280b30f5e039e61981f316ed03965fd81f31681026e0fe809a81c324445a640df8fda0d746b840d388ee0cfc25040cf981a07cc5a940c583fe2832061c1fd159d02fe0fb81ef171502ce05987b50f56383a05ec1cd158102ce3f282170f5602ca05bc0b518aa2e1205ac1e715b902ce3da88090fee1ed44e988090872019c05987b503e62022059cb710d3a0d34638815908920f040bf8aac81572ff4054c1e71901028e0f98bfc813f2e3c618409b83e6301a048cb8903da282a015c0bf0055023e190910a810f30e462c81fb03e627d2041c07f02f62b3203fc1f30f9101de27084f910da219c1dd87d280e707cc605402f84ce00ba038c2af088901be21c925301160e9478c8a41028a04f400c857503d101960f3819e80c707d4540405783ea2aaa02ac5cf1e2a023404181ab01a9014e0f38218808b07d450a403f85260c8484d910b04b2436201dc43900cd00e63018882806f032491f92d680671e0c3c38bfa8057498c438853080531e1c2054027991207dc5c1400d94f207dc50040099676118c5994007a56a134a002c007000a018c0048797001a009c49b8357096600ac01482170e2a04e4464816300a609a469b856b013500a600380050012003401384b30056018c1ab879700521c543628139112623240b14029800e00240028027001a12cc0158753005200ca015d22f0cd2185c0318357090209ec01a86c50ea5009e0068007000a002418284b3004e058c01d80ab026a02d4014c13508a2239401d80a9005206344928d36805304d422888611e81009e0038005001200342598027042e191c24086b5007e3bec0318035065a4c942b940278012003401f8efb0c8e120400380050966018c362875311d6) (ReplayFast.packedGroup 6 0x3de0fa886281e7009c0708754804f07cc01340e983ee026c0028301085e029620d8e02804f07dc05282b701c22c8c0138b3b0836001436280a0814b07cc013803101e6029478380e101ee2d0c074800501462ae401880e9000a06e45bb878516722c7410a87d90d1a033407dc2d3254103de07080ed00621eac5b092af16822cdc0dc84630f0e106c3bf8d2b000a1ba442880a30d8e0f045ad92b50a360d8c7a685d8814b009c01880e103e6029207ac5551bb103ce61e87fc81db15bc07685c1031e064a076c1030fda16ba013c1f3004e07dc167402783e62ae478380ed01c2009c5958b71166a2c5c59f8d2b0efe212c36d86e90fce1f045af81030a0a2d5c025800b0c0e49fc7b88b58804f03840768f0706ba1ebc58e8b4316722cc420d8005087a2c241628b5d0bf603cc081856904863dbc2d984e906f2231401340f3963a2d0c5848293064e2cc459c834f0dfa2d8c371913d0732445a078c75708da35fa076c1f316e901ce77f824d0b0e01ca074cb77085e2cc2070c1f301c1039e0fb8e010846214a072c90d0f5e3892070c0e1008207dc16786c5056d03860fb804112ce0004002841f1e75035e1ae88ec81a700142188066819f035c17940cd8d0a1d3a062c0010759030e000872a817f1d2c24b40bd8eb62292059c0010ce102ae00083b28147000422340a18002110204dc001088502663c4823680db01b40ba4097831a194a048c03d0349023e00081c680ef0e241dc40738eba1aaa037c36d07e501a694b841080c70444001810680c347547f4405b9c1e1eb470640579506107c5274055800212a2020c001096500ae20f8004804f14842b492b907ae070c02040258eba46a2007c68b1a25002671087b91c3d0006000843b001e00240f780248013000421d800f05220a7c0048027180e016c1af40278012000421d88a28013003c000843b053e10fc4b382910e96132c00481e7004e00ac64580551906015c643805b191a13d43618c8480b7351400040578bfe3dcc7a2856f0a0e04142d985df0bde050c0dd8f5a80ab000421f80548057000421d800f03ce00a63d78c90801f003c0fb81ff0052015c004802b001e07dc03088ae80af015c007402b801e07dc3de8272801f000421d800f123e016c017802b1a8a0d7a02dc0010876003c48f80091d3e00ac02d800108762f8460687571586060c1af80010876002448f874124ba0e8c03b8bff1806018c95186d880c70f0c361823a8057000421d800f0056301a02dcc7106bd00ae000843b1146003e000843b03ea003c02d802b11da351408e402b8002002402d800f0e9610ec21f896723de040474f84270146018416381810852161401587ad1c52157c27a8e24805703b40e081b50202109c0c487ed1c4e38ec3c38d710abe04f4710825700550186080842718e1016e000843b03ea386c000843b0ea6003c000843b00b61ebc4d98c7080b726b4638402d934a31c2007c1f3000210ec5a981f3000210ec03981f3000210ec004802f16761e1c0dc8907087e259c3a087af01c249741d1807716924a8c5a585850d862d1c06488868013003c0f78009000210ec012c7b1013d0026004800f03fe07dc01280298f622832012c00103ee10ec098835e801f0004004843b001e0a7c0128029181a000421d87ad1a8a3022014c025000210ec007829f0012079c648800108761eb46a28c8c804b000421d800f115a079c64887af1915003e000843b001e016c012400f8002016c21d81810012062402d800f005200b43d68001087610fc4b382930312126423e835d03be03ec0c481df256a37b41f8845f19ea24dc0484029805a000421d843f12ce103c6048e01052606e47008de908be11f471d81df0eae00a40818cbd017a389a016c0010876316a007c05b000210ec0078025804a2dec60640258a3a01ba007c001005a00240b5805b031210ec3a591ef0fda0d740308063181a38c471d8e1d001e3a3c03481a90b5a33d40b7802501f6133c2f883691c52148c3618e2480c7000421d806300df1eb46044063a3de00040b5843b087e259c3a5840f0f5a06042148e190526119c0dc800f005206a442581590f8249fc3618e2080c3000421d805b18b500b602d802d0001016e000843f0012062424c843b0ba22004926816f07360e94030847d03be016c2ed813100c6025c689406392ce0ae408a8541076e379a030c18910020e6c2e8924d00021d043af806107210026004805783fa07dc3d88ace80130024000843b011d00260378001087610fc148847d03ba002403981f3089a116c6048be107ce4492004c001087e10ec148806f08fa0774017835d001207cc2268bbd08b62f848d9801100c649741258091172d0026000843f087611f40ee835d12ce00245888b3b00ae2ccc14991b324ba00441258ae9012308c486e406f800210ec037808f811e07cc606408f800210ec5a9406f80de000421d807303e60d7a039c7ad169d01be000843b019e000421d82910e821cec017835d0a96015c031c7af0135015e3d780e080ab015414b400180c600040798063000202cc0318001186603c4031800100e6399407380011c2a10e40338057157236c4149818901a601bc24c8dfb1a160f94047407380c600044ec8c7101cd018e3d8800100c60bb4031800100ca0244039809908d601cc03180910132))) (q (q (ReplayFast.packedGroup 6 0x2d42e48009001e25340128173017a358c587802a80db079c211800501461eac004800f001202d42e48d63129e02f4587402b814601b401540a981524a2c655406d80da001205ac1f5001900ae051806701a600ac6de40a98f5a1ebc651400f801e32b43d78ca48123002410e4063801200ea007c7b50f56329a006c00d001e079c0048a171902002401887ab18fd003e0f3800f001a0024031803114421eb45124063801e00e600484650f661aea007c1e7001a002c0208009001e089c0dc8039006204545128a1502c2106c6958005109e10f43fa806725ae1b0c50d4039801e00241138039037216146568c6918ea1e1c2598161083634ac051884b109e1f043fa88970d8e16540e7852d192d00e600487850f5631ac63b81610e4e12c42cb84490071003e048800900c600c40074091801203ba042c4c9123206a2036c42d00cd018e0048082807702dc3dc8aca806b030c259402580120642006c009001a0094013c1e718f5009600487af01510036005806303ce00340dc800918ca2524653816108361eac3d68005194a328c21e8067004e069c1848b35013234ac425884f0f821fd42cb8f670e42324c0129228804f002405a400d83ce1ee43da87af001231ac6568a251956106c002843d00ce00340d38c7706120d3c3ce8c6b24521ddc7e58f51128a3d7c83c8c40801f07cc4ee400d876a00260fa802700ae0024006800e805b0abc071400d83ee0604006803b0109003e02b8035001e015c074400f83ea07dc0138057001200ec53c4009804e002402b800f005a01b436280e880db1d2c0b98034805b009c004858700ae003c0fb8eef0ea61d2c4b0873f214205b41ce841b06c6001404c81f50ea60e74016400983ea015c007800901d21b1402b8753001203a401380851c3500b670d875312de22342e882d305ae1b2c35c802d0202171c3118c4c805b062430080d70206037c8d3928f0b31003e0508855000900260fa802d001e015c000800510aa1b143dc87670002001402b802703ee02442dc86cd1c2e002438381c90396222493f402d801e1d9c02b8034801f07d402b8001000a215401381f700da00b4048800f23de2a32048d1ef1c3500b636686c500ae009c0fb87531c3610540728d1305321f6c016406d884607dc0368a8e810b02442e88189249a06b404285ed012f008c25c931502f902460c487ed0c02025c73482e480db07dc0738423083617446e389b11df9018e1b689230221015e0fa806d0122015c53f87ad1505015e0fa806d0122018c0138ab90f9a3c1c07a805701fa200c0c4841b08be0d3c002843d0932019c14980db080a32f446a80f715620e5c1f1800b2236172c36e81ac81ef0624553843d00ce0a4c55c84990f5a1e1c0788a9f0212043407b8fbb1ffa1b0c60b40f7952a150436e86111f2a1b0c2cf82890e7a2a6c0058713098244e207aca730f5a29da06dc067100e0894105909f07be0fac53940578002248c002806700ae107c3d68a7e812301b40fa80631e0e009c0c485d107fa358c55c929d01220c2406d8e790932019c248838101e603d41e080f714da297c516823125c503de0158541007e0d3c51540f587fa1a7401e8189256a077c0be81190cee15ac36185a481b70c241fe8ab90ba2358c94e888101b603d407b81070a3e48d454187ab150103de47a87ab11e503d653a87ab14ed036e53587ab14d102460008cb7124600140698067083e2a02036c063004e023401380630062045c7838091008203d41de897501da0d740c487ed23de12cc20780a301ee033c045925324a2036c0ac8011114e16a4520800b00920e5c0be81c100da094c146866f0242394471f85b71c9104863d584350efd045e94c8e110f56384a07bc1b9042a1e143c38e65114e0e5c005409181ee1ecc07b87ab1bf1023602080ed00620ef41ae86010ba21a741fe84b30316358c04680a309da12dc048400788f2001a083c4b324ae12dc051406d8c02185c30f8621045a1e3436385fd253d018e0fa806306b6045c08380631e0e009c0c483bd0fda0d740368063004e0494046869b077a3c1c3028117019e04841cf825c824b009c03181171e0e033c1de835d03121fb48f781a90d361b44008824a80db2a9c0459253002229040248a3f0c2e39e411640118022006c03641219cf2041a08bccb7020f018c3f241038c0224dc1e48efe81c3028c2594063804e1a741fe8f070312041c1b6809d01c2045c081841b000a10f41c0869d07fa00f409084791cc24ad4031412187fa0db421e849100ce062434e809d093204762a082b90f3a075a08bc3bd06ba39e4033842d000a0ef40c48e7909320ff41b6869d1ebe0e346f98bf90382076409a854105721e741ba837121a90386013869d07fa00f4083836d1bba174478381890c020a2c1de8f5f03160dac78e838d01c204e45d641078082375408381159cf20442070c1d90382037a013c1f7004e00bc0f980e0822300ac03341079b7e1ebc6dc405b80b61ebc3dc8e1282072a0c3d78a7c8057030c01540fd94d61eb453340f79bf61eb46fb40f39a921a34950864b045a124400882531cf50386079802701c203dc02580fc81e7009c079806a81fb07d406387ad13dd03ce079841b000a002c01380f7087a019c783841b037205840fa80c713c61ebc69585c3109e1fd40e786c313d1) (ReplayFast.packedGroup 6 0x79c63681b903e62b5c2cf8fdb02b212fc29a8f66804f00cc36a879d00b2000430d806306ca1e8405a8061004e12c4004803300ce02242078449014e05643d781e7190206e41a78f67006e1fc42ea81b2804f002401980670112029c0ac8027001200cc03381b91ece1fc442381e71a56329a030c1651eb1016602c80610012079c64940618f5e00240f38c9880b330543d78c1a80af01a488c90b680ab00cc0618066804b00cc051402397ae002463281e717ad00860fb8009235d007600e81f7235d00760668b7c801f01f400781a8803300cc929808b001e003452082530c2e466a00bc547018900460198067011212ca007c00300320042006c28d22860a1a003c02b001e018c00680030d3a02741fe803d031200cc033805717fa30b45ee834f09ae001c193829309324422006c7af004a018c614800d17ae003e65b8072801b000c0198189069a11e424c8bf700ce135c14983fd0d3a174459a836d069e027488d83df092215045cd92510701000e00e800d096600842fc80030bfe12e400b84bd0b1200043ce91751fb647e42d1400d804600344d7800f125d008e3d9800d071d0086006801d022a00843d6892c804302d400ece6f001b0084019801d001a189c30e86d2803b003400e8003002e189c01186230ad2059c0cb81050df100860068629004207dc2454021923e002414f400d8976000c00e8f4506ba047c010805903320a7c0188055079600340f240598976000c00e8f4506ba01ec01084bb000600747a2835d0bd60a7a02ac03301c1008625d8003003a3d141ae8bc0803b007404b802111ee241a010c01d004223740fb88ec804307c400e81f9123d007600e80970c3a189c31486231cce035a00ec097003a18d4043401d800612f425d801d10e6044c3878562803b0184313803300420aa404b80170c46187402a822d003a1a340798ee91d9900761a980970006005c311801d0126093c7cb80950ad61c4c02c4095803a188c1278017012e024c0cb8e6d084201662cc805880c300cc00b80970c46187400e847704a601843878e6d012a39ec114842105f101860198017004203740338097000617fc25e85890c3a00740cb855b1756159c0ea80951cf608a4070917500420182070c6270c3a1b5a06bc90b03f623c204bc0d701c206dc00b869d196e025a070c05f01af06dc00480d711b9036e24f800481af07fc48f40cd83de2f32054c42d083210945f9406380c603340d3802b0012079c05440cd80be018c7838031034e024602987ad024d018e02f806300be00c4073406380c6456c78380b50121018e031802a8123045c0f580e4811b0acc7ee85912009021616082bb20c61644888407f97ee10645eb405f80660382020c49d0c9100ce0208033011a0244019805f024200c427d4033811a02140198f0700be048401880828067017c0908031001e02146198033011a2b345fd8bef00fe1d5c23180ed15721cbc60e8bc5107203c2042c08d010a3c1c0774085810a017c090812f0d1a00c4066808d01de2ae407d84b2811b017c0908031001e02140458f5124ae11aa042c05f024200c404680851572020c090808d1572021402f8031001e298c1a088c1026601fc0748ac0810b017c0908031025e023400784b30ba202141de840f14c6358c0c581091042094427d80d70f5603d206bcbfd17e204944b4408d8242017c018800f00be0484097803101b603b425884b308ee0f04098834101fa1a2c363808d18322fbc6198c11183a00cc3e8408d80be048401884fb00be0484018834100be048409780db096612c423b81310782023401888170f562ff45f880d72486040206dc05f024200c404680da82670fa41ef8abe811b017c090812f011a17aa098c2d706a104be097805f024200c4007412f80be0484018846a825304a45e483eb17d904a61ef83e517b104965ee83df17e1048673c800f00e503162fb8fda803f007c97d80c4820b041431f411997421ebc5cd411797161ebc5c24115816a24d2088c00917b9043600489fe80af015c5f841078012282207bc0571591035e5f88bfd246a2f7202fce7900bd031e0f38a0680bf031c06b800f01ee031c02f892f020e01ca06bc00f01ad04261b286110e3a1de2081c0eb013a0cf2063c00f00e611ac02f87ab078e041c0634101801602f41b240fd8eee1b4448c825c81eb2e245fd80f517dd039e07384b080e7202407e87af1865017e02f800f104a07ec40b405f80be003c1a0405f81ee1744039818d0c26486c3af8ae314c6017c2f24073801e03dc080892f00e60b6c26b806480e72fbc07b85d1178a12cc0008bdb17f60f7c1a78309246a3d2c039410182022ae408140f587be03d2081c7ab024d02162e880850eee1de44a28f50820303dc2e884b30002209427d830901fa358c258824d090a1e7c94081890d3a0ff4195803d1bba0e3412e8277058503f63da880881ef003c23540f58f0e03d2078c8d701e103d63ab818480ff03bc03f40e9959e2ad455e8abf0eae1182073c477010d039656487af159d036e06d8b8b0f562e2206dc1eb102d014e02980da81bf00245ce40db941207b45c340d7835e2b32069c0d3267a2de2069c4e7186d01b60fa8a1e8073079c0ed402b804a30c43d78c28804b1ee43f7400f83ce00e4004800f02ee003c0f380090f563202007c1e700da)) (q (ReplayFast.packedGroup 6 0x402a8bcc807b000401e87b102210076000801c807b07bc01cc001007a2df401c8210807b00040b48c628073000400780fe806f2f2c0fb8db6804f183c36c4007807e00e40138007016d009e01c8073007e00e40138cb717ad009e01f8063166a00e45648037001630b40af83e106da060c2c28757125200cc5fb807f069e118c3c3872f0fbe001441b883b10721ca43918027106632f433e810b111e235c2958395080a16540d187a9041a0a542788655113500de01c802b007200fc01e8b85000e019c01180630066172405e85f90e7e02843498036817b00e4039403d807e074401e40b7807a2e12033c03900e632dc01f4039807e00e401f8009007900e600481f300722b6a01fc03f180e100401f8009180d00fe3d8803e801b0abc0064059855e0162019c03300cd0176157805c81670abc3e340a3855e1e2a050c2af09110266157839881270abc54c4091855e4752047c2af01650236157920a81170abc7824089855e34ba042c2af23b902061578fba80f71ae403340778592019a03ac2af045101b615786d680c30abc155405b855e0aa2025c6cb00cd011615780a280830abc050403f9c6e07dc616403d816e003c0f680c68073003c0364015829a00542498515056a41a42c8912e802b021404688ba800700cc0009215002a00c40078063000600cc033808901a600e419a80b6807304cc1ef83e903ce2b5a00ac063000600cc03380890672082c00a90ad07be00e4022401580060ce4031803300ce0224199801507be00e450a40158066019c044800300c60ce4199820b010e00040488309217200f400a80b4807b27fc1a78a00802b28440204003802a006c00184b0803700cc03a802680070f0400a800100664bb401e80670112006c30080030b1a07041fb800f006200fc02583650f1214ea025c79d058500fe0198067064e0c8417580f6800700cc976806706c6000c03b837b06420c9402d401b800200cc0338089003609b41b1800f04421e74053403d800211dc55c8194806b020484e90a906ea427a00ac033000248542a7803300ce0224000879d00ae3c1c01f811f0096082c1998feb0246030409690331f1e018401a8ef1002a00f41b1905306fe1502030c03300ce000409482b8809700cc03380570aa600d406f876b057100d634e807b006900fe01f808b00b6003c025405b801227da01fcf070066019c044803f00b604341ef82b880b70184025403f9e0e00cc0338089011e00c418f835110ae00fc02d408f8066019c08383eb0571022e067880680f700cc03384770dba00ea03bc3f7008648c46248175015a0cea001c00301a901be001813e80bf000c468403580060d3200cc0270965003e0078011806600d4033400f80be12cc1b68031004e12c400785cb00de02d4015400f80060044007808b24a600cc0068ea524a200640c3830f01aa3b9a037c0310022022c9298033001a080c7a885d1034e46c4258877d245221840c383a10e7e21bc96c830300f5004603b8011016a018408c401180be018403b801100de05c404740418e9600cc05f873f08e6040c3bb80270eba0102047c0030066019c2168587000a009c179873f017a4c540498fcb0eee13748d4406f80c201dc08c4061896601dc12a803300ce023c258802501121e7403081a71e86298c34d825d079e0b0c190885680c301dc12a8033011e12c4012879d01ba009c2fd879900ce0224105806f01ae1b24000800f00c21884128825d0d2a1744084809880c3000c019806700c20d9406a853b02a2029a06ec2550b7a024c2ac8f5c81af14fc26d8a9880ef01dc259402f8dfe00ba066c0250135025e04b8ee11ec20df47a44097812e0f74779409786e20e247a9404f8856013c06140618572015c01d838b0712465c04b806120a50326064901f06fa405a064c37107124062027c38b06fe013a061c4330bad025e8cb836720ce41b400a83892416414204ac473245205e2049c5ab0b761de2040c08122560dc4890408187120df488d407d912a204203dc03300ce3fa415c800100f61f94087879d00d2015c01d876b013a0f3c23b814b159501ee01980671fd201ec2e8808b02963b9c752830f1e3101ee03d804b8066019c7f480010112012c0bc806880f700cc03380a31fd101de0198031014501a615c879d00ae01dc1c580f880c30ad47ec4059800205946f7920a809f4bac89d4037874e029a013c00300661b5403380890f3a186c000806306ca009c01b800b009e191c9848d4d02ca485490586d32492004c00a842b01020164000803300ce00ac072877702be0e842eb84b1056a0f0482f82f520e90166353879d0f421e640e2838500c21a942da805880c316ec02cc7790055013e01b80010066186c03183650daa019c044879d009e0ffc8ea404f809e0004019861b00c60d9403386d5023a0222027c037000200cc30d806306ca1b5403380890f3a056c0534037800600cc36a879d0f421e6401b887d009e016407184fd1e7d016601986d50f421e7401b887d09a21aa403080010c36018c1b2803300ce022401dc4530a8100de01b81d100661b54000804b007500de01986d50f421e74013879900b2191436986a7022e001c01b405980661b540139315005500de00086010056126c2e4864e804f018c02c803300ce1b54044879d0f42032405a8009004e) (q (ReplayFast.packedGroup 5 0x9400e8001006601ec6a6808b0032018c040400b807e002c02280408017000c01f807b0002485c046808b1a9a009400e804f001e3524026800d0062002c0b0906d1fce0ad483b400d805601142354003807e03343ce8041019a000c00d801d001a150c039400d80820334001801b011e000402187990a8e011c01a81510059000e02080cd0962000c012801d00020ae4034800f0d921e74361803b00ae0274780804b079e1dac23b8621012a0a240068acb0a92014a016c025003a00ec01680970a7500d60ba80c502f9009601f80410002014401280351cfa483201ac6a9003a1e843ce84b1006a024c02e8039005901463cc80cc806f00dc0528c0a805304ac02a40078052001a027c041007d012600486d8808f00040a98fdb11710116361800e8007000c0664035803a0004023402d806a00b47a5403d972e01f408d4031803a002c3938725016a30ba014c7bd0f5e30340f381f7001200a200bc031002d004e0098074806f10742178bf28033013c21580c300320ad489f8373229500660278019203d00c628c82b5058244ba00cc04f0bae0dcc80c40178a320acc802400f801e005c012400f80621aa4019801700da190c3238037095e036401e80050f2201940078082802f005c00c403d806611e4044401780621aa403f80b90176004c01984b3000200741668003210202242588475007a00e43408051002e00d48ba40318966012400c803700660ae402c8031008a003c019879d0d6601bc02b876b00a50166024801d000200dc01980250f3a01a4258803b08ee0272018c0310065012600c803300b20124018c08700620112024c033003201ec02c8165003a009401884b100d611dc1e08293010a10aa01bc4b300360332011c0ab067a0042010c647009201d2008c023002200845e640238f7a008c00e81f7090e1edc0028bdb006e311a02cc059007d017602e803280ff0184019407d80122e5a03dc79d008901c6604806708b100de0548037083e104c5e640678012302201ac03507120dc47aa40359dea0dd476f402d9ec60df4771401781d600fc04b82c3002e226405d80af00ce3b8c8ba804501d5005e16180eb007e025c053836d006a0ae415880ad01623b8c1fa820722ea01c400780170059019e15f80c880ab323c3d58c90807f015401f4047808e025a025c71d1e0100fe019803f019a1e7403d804b0ea6017c91482910012019a039c07320b643541c590c080e701cc847838920fd01ce1c3839322f9019e3de88a280ab00cc623809a8097311c003403f8066012c03e40398002026200ec0550072074400e403d81220c0c009808d051100e601c8009007a) (ReplayFast.packedGroup 4 0xe000c00780010d661af402f8779000e000c007874100190006003800f0d86000c2e486bd188e1744008925d0e82000405180b30015000600185d10002005c011800f000600443a0801d000e497435e86b3188e17442e4800901a20184009801e8003003c003800300221d0492e86c30b9a17247848c470ba2001400b80190002008400d801503ee009a011c00f000600443a0801d000e497401686c30b9a172478486b3188e17442d88009000a005c3f681d900b6127c015801b0642000409b9158802300340034009800e00340038003001e0f340084003804a01e400187ad0012008c018400f805e00240f3800e802748340098076801f003c0144031801e027a017c00f0fd50096007835e80370094017801a8047003c6cf4003804607bc01181f7170e003c0018066805f1304024401b8006003c00d8238805b003c4a0800f007900ae00780091779006e007801a8023003c017400d801e00440068c4701520012006c00f001a0012012c00f00123002003c00f000d008e0078070802f003c14840018002005a00ac0010029007600085f2803700245ff40198002058a007c001096500160008004801b0c04065803680170004011400381b6000600580070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32075 : (runProg 6 (evenMask 217) (s32075,get4 s32075 0) p32075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  intro h16 h48 h64 h78 h81 h88 h92 h93 h112 h118 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u46 := (R u64 (R u48 (R u16 Z2451 16) 48) 64)
  have u44 := (R u64 (R u48 (R u16 Z2454 16) 48) 64)
  have u40 := (R u64 (R u48 (R u16 Z2455 16) 48) 64)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32075 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,Z6962,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4757 u78 78) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1477,(R Z5149 u78 78),Z1477,Z1477⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5714 u93 93),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z175,Z3688,(R Z7255 u92 92),Z175⟩,⟨Z1019,(R Z4857 u93 93),Z1019,Z1019⟩,⟨(R (R Z1622 u93 93) u127 127),(R (R Z5267 u93 93) u127 127),(R (R Z1622 u93 93) u127 127),(R (R Z1622 u93 93) u127 127)⟩,⟨Z2661,Z6012,Z2661,Z2661⟩⟩,⟨⟨Z334,Z4072,Z7536,Z334⟩,⟨Z1174,Z4960,Z1174,Z1174⟩,⟨Z1875,Z5412,Z1875,Z1875⟩,⟨(R Z2839 u127 127),Z6372,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z512,Z4460,(R Z7770 u40 40),Z512⟩,⟨Z1318,(R Z5063 u78 78),Z1318,Z1318⟩,⟨(R Z2101 u112 112),Z5529,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z3105,(R Z6725 u40 40),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3540,Z7001,(R u65 Z30 65)⟩,⟨Z926,Z4781,Z926,Z926⟩,⟨Z1528,(R Z5179 u78 78),Z1528,Z1528⟩,⟨(R u113 Z2512 113),Z5765,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3763,Z7414,(R u1 Z195 1)⟩,⟨Z1071,Z4890,Z1071,Z1071⟩,⟨(R u16 Z1642 16),(R Z5302 u127 127),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2694 49),Z6072,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z354,(R Z4156 u78 78),Z7586,Z354⟩,⟨Z1202,(R Z4980 u93 93),Z1202,Z1202⟩,⟨(R u109 Z1918 109),Z5433,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2946,Z6424,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z582 16),(R Z4548 u93 93),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1342,(R (R Z5087 u78 78) u127 127),Z1342,Z1342⟩,⟨Z2205,Z5573,Z2205,Z2205⟩,⟨(R u118 Z3204 118),(R Z6800 u40 40),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3583,Z7125,(R u65 Z65 65)⟩,⟨Z969,Z4801,Z969,Z969⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z5207 u127 127),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u113 Z2552 113),(R Z5816 u127 127),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z261,Z3849,(R (R Z7447 u40 40) u92 92),Z261⟩,⟨Z1109,(R (R Z4910 u78 78) u93 93),Z1109,Z1109⟩,⟨Z1742,(R Z5326 u127 127),Z1742,Z1742⟩,⟨(R u118 Z2773 118),Z6160,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R Z402 u88 88),Z4216,(R (R Z7643 u88 88) u92 92),(R Z402 u88 88)⟩,⟨Z1222,(R Z5010 u93 93),Z1222,Z1222⟩,⟨(R u118 Z1983 118),(R (R Z5463 u93 93) u127 127),(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨Z2985,(R (R Z6472 u40 40) u88 88),Z2985,Z2985⟩⟩,⟨⟨(R u109 Z657 109),Z4664,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1368,(R Z5111 u78 78),Z1368,Z1368⟩,⟨(R u107 Z2239 107),Z5608,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3319,(R (R Z6842 u40 40) u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,Z7206,(R u65 Z118 65)⟩,⟨Z995,Z4828,Z995,Z995⟩,⟨Z1584,(R Z5236 u93 93),Z1584,Z1584⟩,⟨(R u113 Z2604 113),(R Z5870 u127 127),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z296,Z3988,(R (R Z7502 u88 88) u92 92),Z296⟩,⟨Z1151,(R Z4936 u127 127),Z1151,Z1151⟩,⟨(R u43 Z1789 43),Z5360,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2796,(R Z6310 u92 92),Z2796,Z2796⟩⟩,⟨⟨Z478,Z4319,(R Z7688 u92 92),Z478⟩,⟨Z1296,Z5040,Z1296,Z1296⟩,⟨Z2047,Z5503,Z2047,Z2047⟩,⟨(R u107 Z3041 107),(R Z6562 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z776,Z4738,Z776,Z776⟩,⟨Z1416,(R Z5128 u78 78),Z1416,Z1416⟩,⟨(R u109 Z2317 109),(R Z5660 u93 93),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3376,Z6906,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R Z6971 u88 88),(R u1 Z9 1)⟩,⟨Z883,(R Z4765 u78 78),Z883,Z883⟩,⟨Z1489,(R Z5154 u78 78),Z1489,Z1489⟩,⟨(R u49 Z2493 49),(R Z5739 u93 93),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z181,Z3712,Z7260,Z181⟩,⟨(R (R Z1037 u88 88) u92 92),Z4862,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1626,Z5271,Z1626,Z1626⟩,⟨Z2669,Z6033,Z2669,Z2669⟩⟩,⟨⟨Z341,Z4096,(R Z7567 u88 88),Z341⟩,⟨Z1188,(R Z4965 u127 127),Z1188,Z1188⟩,⟨Z1882,(R Z5416 u127 127),Z1882,Z1882⟩,⟨(R u64 Z2849 64),Z6392,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4484,Z7779,(R u107 Z545 107)⟩,⟨Z1322,(R Z5071 u78 78),Z1322,Z1322⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5536 u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3137 109),Z6755,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3550,Z7006,(R u1 Z36 1)⟩,⟨(R Z932 u81 81),Z4785,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1532,(R Z5187 u78 78),Z1532,Z1532⟩,⟨(R u113 Z2518 113),(R Z5773 u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3793,Z7421,(R u1 Z213 1)⟩,⟨(R Z1091 u81 81),Z4898,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),Z5310,(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6092,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z359,(R Z4173 u78 78),(R Z7594 u92 92),Z359⟩,⟨Z1206,Z4985,Z1206,Z1206⟩,⟨Z1939,(R Z5442 u127 127),Z1939,Z1939⟩,⟨Z2966,Z6432,Z2966,Z2966⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4564,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1352,(R (R Z5091 u78 78) u93 93),Z1352,Z1352⟩,⟨(R u107 Z2226 107),Z5582,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3237 u47 47),Z6809,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R Z7139 u40 40),(R u65 Z69 65)⟩,⟨Z980,Z4809,Z980,Z980⟩,⟨Z1572,Z5212,Z1572,Z1572⟩,⟨(R u113 Z2556 113),(R Z5836 u127 127),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z267,Z3868,Z7454,Z267⟩,⟨(R u118 Z1128 118),(R Z4917 u78 78),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1754,Z5330,Z1754,Z1754⟩,⟨(R u118 Z2777 118),(R Z6186 u88 88),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z406,Z4240,(R (R Z7649 u88 88) u92 92),Z406⟩,⟨Z1226,Z5014,Z1226,Z1226⟩,⟨(R u118 Z1989 118),Z5469,(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨Z2990,(R Z6494 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z683 16),Z4684,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1381,(R Z5115 u78 78),Z1381,Z1381⟩,⟨(R u107 Z2271 107),(R Z5616 u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3324,Z6853,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z139,Z3653,Z7218,Z139⟩,⟨Z999,Z4836,Z999,Z999⟩,⟨Z1588,Z5245,Z1588,Z1588⟩,⟨(R u113 Z2616 113),Z5960,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z4004,(R Z7509 u88 88),Z300⟩,⟨Z1155,Z4942,Z1155,Z1155⟩,⟨(R u107 Z1827 107),Z5374,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2807,Z6320,Z2807,Z2807⟩⟩,⟨⟨Z485,Z4348,Z7703,Z485⟩,⟨(R (R Z1305 u81 81) u93 93),Z5045,(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2079,(R Z5507 u127 127),Z2079,Z2079⟩,⟨(R u64 Z3063 64),(R Z6580 u40 40),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u16 Z782 16),Z4743,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1427,(R Z5132 u78 78),Z1427,Z1427⟩,⟨(R u109 Z2322 109),Z5669,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3415,Z6933,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R Z6975 u88 88),(R u65 Z19 65)⟩,⟨Z905,Z4769,Z905,Z905⟩,⟨Z1520,(R Z5163 u78 78),Z1520,Z1520⟩,⟨(R u49 Z2497 49),(R Z5750 u93 93),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z187,Z3721,(R Z7399 u88 88),Z187⟩,⟨Z1042,(R Z4867 u127 127),Z1042,Z1042⟩,⟨(R u16 Z1631 16),(R Z5276 u127 127),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2674,Z6048,Z2674,Z2674⟩⟩,⟨⟨Z346,(R Z4124 u78 78),(R Z7571 u88 88),Z346⟩,⟨Z1192,Z4969,Z1192,Z1192⟩,⟨Z1886,(R Z5420 u93 93),Z1886,Z1886⟩,⟨Z2872,Z6406,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z554 107),Z4508,(R Z7785 u40 40),(R u107 Z554 107)⟩,⟨Z1326,(R Z5075 u78 78),Z1326,Z1326⟩,⟨Z2175,Z5547,Z2175,Z2175⟩,⟨(R u64 Z3171 64),Z6784,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3559,Z7044,(R u1 Z40 1)⟩,⟨Z941,Z4791,Z941,Z941⟩,⟨Z1539,(R (R Z5191 u78 78) u127 127),Z1539,Z1539⟩,⟨(R u49 Z2525 49),(R Z5778 u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3800,(R Z7426 u88 88),(R u65 Z227 65)⟩,⟨Z1096,(R Z4902 u127 127),Z1096,Z1096⟩,⟨(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),Z5314,(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2726 113),Z6118,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4185 u78 78) u127 127),(R Z7599 u40 40),(R u16 Z367 16)⟩,⟨Z1212,(R Z4990 u127 127),Z1212,Z1212⟩,⟨(R (R Z1965 u40 40) u46 46),Z5451,(R (R Z1965 u40 40) u46 46),(R (R Z1965 u40 40) u46 46)⟩,⟨Z2972,Z6444,Z2972,Z2972⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4584,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1356 u92 92),(R Z5099 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2230 107),(R Z5586 u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 (R u48 Z3274 48) 64),(R (R Z6819 u88 88) u92 92),(R u64 (R u48 Z3274 48) 64),(R u64 (R u48 Z3274 48) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3596,Z7189,Z88⟩,⟨(R Z986 u81 81),Z4813,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1576,(R Z5221 u127 127),Z1576,Z1576⟩,⟨(R u49 Z2576 49),(R Z5851 u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z272,Z3880,Z7459,Z272⟩,⟨Z1138,Z4921,Z1138,Z1138⟩,⟨Z1771,Z5337,Z1771,Z1771⟩,⟨(R u118 Z2782 118),Z6208,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u65 Z437 65),Z4256,(R (R Z7654 u40 40) u88 88),(R u65 Z437 65)⟩,⟨Z1260,Z5019,Z1260,Z1260⟩,⟨(R (R Z2020 u40 40) u47 47),Z5478,(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨Z2999,Z6524,Z2999,Z2999⟩⟩,⟨⟨Z724,Z4716,Z724,Z724⟩,⟨Z1403,(R Z5119 u78 78),Z1403,Z1403⟩,⟨(R u107 Z2278 107),(R Z5642 u127 127),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3337,(R Z6869 u40 40),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z160,Z3671,(R (R Z7228 u88 88) u92 92),Z160⟩,⟨Z1003,Z4845,Z1003,Z1003⟩,⟨Z1592,Z5254,Z1592,Z1592⟩,⟨Z2645,Z5978,Z2645,Z2645⟩⟩,⟨⟨Z320,Z4036,(R Z7522 u92 92),Z320⟩,⟨Z1159,Z4949,Z1159,Z1159⟩,⟨Z1841,Z5379,Z1841,Z1841⟩,⟨Z2820,Z6340,Z2820,Z2820⟩⟩,⟨⟨Z500,(R Z4380 u93 93),(R Z7736 u92 92),Z500⟩,⟨Z1309,(R Z5053 u127 127),Z1309,Z1309⟩,⟨Z2087,Z5511,Z2087,Z2087⟩,⟨Z3080,(R Z6608 u40 40),Z3080,Z3080⟩⟩,⟨⟨(R u16 Z788 16),Z4749,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1433,(R (R Z5137 u78 78) u127 127),Z1433,Z1433⟩,⟨(R u109 Z2326 109),(R Z5697 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,Z6937,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3522,Z6990,(R u65 Z24 65)⟩,⟨Z920,Z4774,Z920,Z920⟩,⟨Z1524,(R Z5170 u78 78),Z1524,Z1524⟩,⟨(R u113 Z2507 113),Z5758,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z191,Z3735,Z7406,Z191⟩,⟨Z1062,Z4877,Z1062,Z1062⟩,⟨(R u16 Z1637 16),(R Z5291 u127 127),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2678,(R Z6064 u92 92),Z2678,Z2678⟩⟩,⟨⟨Z350,(R Z4140 u78 78),(R Z7576 u88 88),Z350⟩,⟨(R Z1196 u88 88),Z4976,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1890,Z5429,Z1890,Z1890⟩,⟨(R u49 Z2902 49),Z6416,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z565,(R Z4524 u93 93),Z565,Z565⟩,⟨Z1338,(R Z5082 u78 78),Z1338,Z1338⟩,⟨Z2201,Z5556,Z2201,Z2201⟩,⟨(R u118 Z3193 118),(R Z6794 u88 88),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,Z7086,(R u1 Z45 1)⟩,⟨Z959,Z4797,Z959,Z959⟩,⟨Z1556,(R Z5197 u93 93),Z1556,Z1556⟩,⟨(R u49 Z2532 49),Z5786,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3843,(R Z7434 u92 92),(R u65 Z237 65)⟩,⟨Z1101,(R Z4906 u78 78),Z1101,Z1101⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5321,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u118 Z2769 118),Z6136,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z386,Z4200,(R Z7612 u40 40),Z386⟩,⟨Z1216,(R Z5001 u127 127),Z1216,Z1216⟩,⟨(R u118 Z1975 118),(R Z5458 u93 93),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨Z2978,(R Z6460 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u45 Z628 45),Z4616,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1362,(R Z5103 u78 78),Z1362,Z1362⟩,⟨(R u107 Z2235 107),(R Z5604 u93 93),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 (R u48 Z3281 48) 64),(R Z6824 u88 88),(R u64 (R u48 Z3281 48) 64),(R u64 (R u48 Z3281 48) 64)⟩⟩⟩,⟨⟨⟨Z113,Z3606,Z7193,Z113⟩,⟨Z991,Z4823,Z991,Z991⟩,⟨Z1580,Z5225,Z1580,Z1580⟩,⟨(R u49 Z2590 49),Z5860,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z286,Z3884,(R Z7489 u88 88),Z286⟩,⟨(R Z1142 u88 88),Z4927,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1779,Z5348,Z1779,Z1779⟩,⟨(R u118 Z2786 118),Z6300,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z459,Z4280,(R (R Z7667 u40 40) u88 88),Z459⟩,⟨Z1278,Z5032,Z1278,Z1278⟩,⟨Z2038,Z5492,Z2038,Z2038⟩,⟨(R u43 Z3019 43),(R Z6540 u92 92),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4732 u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1409 u92 92),(R Z5124 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),Z5650,(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨Z3357,Z6902,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z166,Z3677,(R Z7238 u92 92),Z166⟩,⟨Z1007,(R Z4849 u93 93),Z1007,Z1007⟩,⟨Z1606,(R Z5258 u93 93),Z1606,Z1606⟩,⟨Z2652,Z5996,Z2652,Z2652⟩⟩,⟨⟨Z330,Z4056,Z7531,Z330⟩,⟨Z1164,Z4954,Z1164,Z1164⟩,⟨(R (R Z1862 u40 40) u44 44),(R Z5389 u127 127),(R (R Z1862 u40 40) u44 44),(R (R Z1862 u40 40) u44 44)⟩,⟨(R Z2835 u127 127),Z6352,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z508 u78 78),Z4416,(R (R Z7754 u40 40) u92 92),(R Z508 u78 78)⟩,⟨Z1314,(R Z5057 u78 78),Z1314,Z1314⟩,⟨(R Z2096 u112 112),(R Z5520 u127 127),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6664 u40 40),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u16 Z794 16),(R Z4753 u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1467,(R (R Z5145 u78 78) u93 93),Z1467,Z1467⟩,⟨(R u109 Z2361 109),(R Z5706 u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3464,Z6950,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,Z6963,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4758 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1481,(R Z5150 u78 78),Z1481,Z1481⟩,⟨(R u49 Z2490 49),(R Z5715 u93 93),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z176,Z3707,Z7257,Z176⟩,⟨Z1025,(R (R Z4858 u93 93) u127 127),Z1025,Z1025⟩,⟨(R Z1623 u127 127),Z5268,(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨Z2662,Z6020,Z2662,Z2662⟩⟩,⟨⟨Z335,Z4076,(R Z7540 u40 40),Z335⟩,⟨Z1185,Z4962,Z1185,Z1185⟩,⟨Z1876,Z5413,Z1876,Z1876⟩,⟨Z2840,Z6376,Z2840,Z2840⟩⟩,⟨⟨(R u43 Z522 43),(R Z4468 u127 127),Z7773,(R u43 Z522 43)⟩,⟨Z1319,(R Z5067 u78 78),Z1319,Z1319⟩,⟨Z2102,Z5530,Z2102,Z2102⟩,⟨(R u45 Z3108 45),Z6739,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3545,Z7002,(R u65 Z32 65)⟩,⟨Z927,Z4782,Z927,Z927⟩,⟨Z1529,(R Z5180 u78 78),Z1529,Z1529⟩,⟨(R u113 Z2513 113),Z5766,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3765,Z7415,(R u1 Z200 1)⟩,⟨Z1084,Z4891,Z1084,Z1084⟩,⟨(R u64 Z1643 64),Z5307,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6076,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4160 u78 78),(R Z7588 u92 92),(R u16 Z355 16)⟩,⟨Z1203,Z4981,Z1203,Z1203⟩,⟨(R u109 Z1925 109),Z5439,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2956,(R Z6426 u40 40),Z2956,Z2956⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4552 u93 93) u127 127),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1343,(R Z5088 u78 78),Z1343,Z1343⟩,⟨Z2206,Z5574,Z2206,Z2206⟩,⟨(R Z3207 u128 128),Z6801,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,(R Z7134 u92 92),(R u65 Z66 65)⟩,⟨Z970,(R Z4802 u93 93),Z970,Z970⟩,⟨(R (R Z1568 u78 78) u93 93),Z5208,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z5832,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z262,Z3854,(R Z7448 u92 92),Z262⟩,⟨Z1112,(R Z4911 u78 78),Z1112,Z1112⟩,⟨Z1743,Z5327,Z1743,Z1743⟩,⟨(R u118 Z2774 118),Z6176,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4220,(R (R Z7644 u88 88) u92 92),(R (R Z403 u80 80) u88 88)⟩,⟨Z1223,(R (R Z5011 u93 93) u127 127),Z1223,Z1223⟩,⟨(R u118 Z1985 118),Z5464,(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨Z2986,(R Z6476 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u109 Z659 109),Z4668,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1369,(R Z5112 u78 78),Z1369,Z1369⟩,⟨(R u107 Z2240 107),Z5613,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3320,(R Z6843 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R Z7215 u88 88),(R u65 Z126 65)⟩,⟨Z996,Z4832,Z996,Z996⟩,⟨Z1585,Z5237,Z1585,Z1585⟩,⟨(R u113 Z2605 113),(R Z5871 u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3992,(R Z7503 u88 88),(R Z297 u78 78)⟩,⟨Z1152,Z4937,Z1152,Z1152⟩,⟨(R u107 Z1815 107),(R Z5362 u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2797,(R Z6312 u92 92),Z2797,Z2797⟩⟩,⟨⟨Z480,Z4320,(R (R Z7691 u40 40) u92 92),Z480⟩,⟨(R (R Z1301 u81 81) u93 93),(R Z5041 u127 127),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2048,Z5504,Z2048,Z2048⟩,⟨(R u107 Z3045 107),(R Z6564 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z778 16),Z4739,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1417,(R Z5129 u78 78),Z1417,Z1417⟩,⟨(R u109 Z2319 109),(R (R Z5662 u93 93) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3378,(R Z6907 u92 92),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R (R Z6972 u88 88) u92 92),(R u1 Z12 1)⟩,⟨Z894,(R Z4766 u78 78),Z894,Z894⟩,⟨Z1490,(R Z5155 u78 78),Z1490,Z1490⟩,⟨(R u49 Z2494 49),(R (R Z5742 u93 93) u127 127),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z184,Z3713,Z7263,Z184⟩,⟨(R Z1038 u88 88),Z4864,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1627,Z5273,Z1627,Z1627⟩,⟨Z2671,Z6034,Z2671,Z2671⟩⟩,⟨⟨Z342,Z4108,(R (R Z7568 u88 88) u92 92),Z342⟩,⟨Z1189,Z4966,Z1189,Z1189⟩,⟨Z1883,(R Z5417 u127 127),Z1883,Z1883⟩,⟨(R u64 Z2858 64),Z6396,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4492,Z7780,(R u107 Z547 107)⟩,⟨Z1323,(R (R Z5072 u78 78) u127 127),Z1323,Z1323⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5539 u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3139 109),(R Z6758 u40 40),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3553,Z7007,(R u1 Z37 1)⟩,⟨(R Z933 u81 81),Z4787,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1535,(R Z5188 u78 78),Z1535,Z1535⟩,⟨(R u113 (R Z2521 u81 81) 113),Z5775,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R Z7423 u88 88),(R u65 Z221 65)⟩,⟨(R (R Z1093 u81 81) u93 93),Z4899,(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z5311 u127 127),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2718 113),Z6096,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4176 u78 78),(R Z7595 u92 92),(R u16 Z361 16)⟩,⟨Z1207,Z4987,Z1207,Z1207⟩,⟨Z1943,Z5444,Z1943,Z1943⟩,⟨Z2968,Z6438,Z2968,Z2968⟩⟩,⟨⟨(R Z613 u80 80),Z4568,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1353,(R Z5092 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2227 107),(R Z5583 u127 127),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 (R u48 Z3267 48) 64),Z6810,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,Z7140,(R u65 Z70 65)⟩,⟨(R Z983 u81 81),Z4810,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1573,Z5218,Z1573,Z1573⟩,⟨(R u113 Z2557 113),(R Z5837 u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z268,Z3873,(R Z7455 u40 40),Z268⟩,⟨Z1129,(R Z4918 u78 78),Z1129,Z1129⟩,⟨Z1755,Z5331,Z1755,Z1755⟩,⟨(R u118 Z2778 118),(R Z6188 u88 88),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u1 Z414 1),Z4244,(R (R Z7650 u88 88) u92 92),(R u1 Z414 1)⟩,⟨Z1227,Z5015,Z1227,Z1227⟩,⟨Z1991,Z5470,Z1991,Z1991⟩,⟨Z2991,(R Z6496 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z685 16),Z4688,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1382,(R (R Z5116 u78 78) u93 93),Z1382,Z1382⟩,⟨(R u107 Z2272 107),Z5635,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3325,(R Z6857 u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3654,(R Z7221 u40 40),Z141⟩,⟨Z1000,(R Z4837 u127 127),Z1000,Z1000⟩,⟨Z1589,(R Z5246 u127 127),Z1589,Z1589⟩,⟨(R u113 Z2617 113),Z5964,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z309,(R Z4008 u93 93),(R Z7512 u92 92),Z309⟩,⟨Z1156,Z4943,Z1156,Z1156⟩,⟨(R u107 Z1828 107),Z5375,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2816,Z6324,Z2816,Z2816⟩⟩,⟨⟨Z488,Z4360,(R Z7733 u92 92),Z488⟩,⟨(R (R Z1306 u81 81) u93 93),(R Z5046 u127 127),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2081,(R Z5508 u127 127),Z2081,Z2081⟩,⟨(R u64 Z3065 64),Z6584,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),Z4745,(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1428,(R Z5134 u78 78),Z1428,Z1428⟩,⟨(R u109 Z2323 109),Z5670,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3417,(R Z6934 u88 88),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R Z6977 u88 88),(R u65 Z20 65)⟩,⟨Z906,Z4771,Z906,Z906⟩,⟨Z1521,(R (R Z5164 u78 78) u127 127),Z1521,Z1521⟩,⟨(R u49 Z2499 49),(R (R Z5751 u93 93) u127 127),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z188,Z3722,(R Z7401 u92 92),Z188⟩,⟨Z1044,Z4870,Z1044,Z1044⟩,⟨(R u16 Z1633 16),Z5288,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2675,Z6050,Z2675,Z2675⟩⟩,⟨⟨Z347,(R Z4128 u78 78),(R (R Z7572 u40 40) u88 88),Z347⟩,⟨Z1193,Z4971,Z1193,Z1193⟩,⟨Z1887,Z5421,Z1887,Z1887⟩,⟨(R u118 Z2878 118),(R Z6410 u92 92),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4512 u127 127),Z7788,(R u107 Z556 107)⟩,⟨Z1327,(R Z5076 u78 78),Z1327,Z1327⟩,⟨(R (R Z2176 u44 44) u46 46),Z5548,(R (R Z2176 u44 44) u46 46),(R (R Z2176 u44 44) u46 46)⟩,⟨(R (R Z3183 u46 46) u54 54),(R Z6787 u40 40),(R (R Z3183 u46 46) u54 54),(R (R Z3183 u46 46) u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,(R Z7070 u88 88),(R u1 Z41 1)⟩,⟨Z956,Z4793,Z956,Z956⟩,⟨Z1540,(R (R Z5192 u78 78) u127 127),Z1540,Z1540⟩,⟨(R u49 Z2526 49),Z5783,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3823,(R (R Z7428 u40 40) u88 88),(R u65 Z231 65)⟩,⟨Z1097,(R Z4903 u127 127),Z1097,Z1097⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),Z5315,(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128)⟩,⟨(R u118 Z2762 118),Z6120,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4187 u78 78) u127 127),Z7600,(R u16 Z370 16)⟩,⟨Z1213,Z4992,Z1213,Z1213⟩,⟨(R (R (R Z1967 u40 40) u46 46) u54 54),Z5452,(R (R (R Z1967 u40 40) u46 46) u54 54),(R (R (R Z1967 u40 40) u46 46) u54 54)⟩,⟨Z2973,(R Z6452 u88 88),Z2973,Z2973⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4588 u127 127),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1359 u92 92),(R Z5100 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2232 107),Z5595,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 (R u48 Z3276 48) 64),(R Z6820 u88 88),(R u64 (R u48 Z3276 48) 64),(R u64 (R u48 Z3276 48) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3598,(R Z7190 u88 88),(R u1 Z89 1)⟩,⟨(R Z988 u81 81),Z4816,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1577,Z5222,Z1577,Z1577⟩,⟨(R u49 Z2579 49),Z5857,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z276,Z3881,Z7472,Z276⟩,⟨(R u118 Z1139 118),Z4922,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1772,Z5338,Z1772,Z1772⟩,⟨(R u118 Z2783 118),Z6216,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u65 Z440 65),Z4260,(R Z7655 u88 88),(R u65 Z440 65)⟩,⟨Z1266,(R Z5020 u127 127),Z1266,Z1266⟩,⟨(R (R Z2021 u40 40) u47 47),Z5479,(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨(R u43 Z3009 43),Z6526,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z750 u47 47),(R Z4720 u127 127),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1404,(R Z5120 u78 78),Z1404,Z1404⟩,⟨(R Z2294 u112 112),Z5647,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3349,(R Z6871 u40 40),Z3349,Z3349⟩⟩⟩,⟨⟨⟨Z161,Z3672,(R Z7229 u88 88),Z161⟩,⟨Z1004,Z4846,Z1004,Z1004⟩,⟨Z1593,Z5255,Z1593,Z1593⟩,⟨Z2648,Z5980,Z2648,Z2648⟩⟩,⟨⟨Z321,Z4044,(R (R Z7525 u40 40) u92 92),Z321⟩,⟨Z1160,Z4950,Z1160,Z1160⟩,⟨Z1853,Z5380,Z1853,Z1853⟩,⟨Z2823,Z6342,Z2823,Z2823⟩⟩,⟨⟨Z501,Z4384,(R Z7738 u92 92),Z501⟩,⟨Z1310,Z5054,Z1310,Z1310⟩,⟨Z2088,Z5515,Z2088,Z2088⟩,⟨Z3092,Z6612,Z3092,Z3092⟩⟩,⟨⟨(R u48 (R u16 Z790 16) 48),(R Z4750 u127 127),(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,⟨Z1434,(R (R Z5138 u78 78) u93 93),Z1434,Z1434⟩,⟨(R u109 Z2327 109),Z5702,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3455,Z6938,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R Z6992 u92 92),(R u65 Z25 65)⟩,⟨Z921,Z4776,Z921,Z921⟩,⟨Z1525,(R (R Z5171 u78 78) u127 127),Z1525,Z1525⟩,⟨(R u113 Z2508 113),Z5759,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z192,Z3739,(R Z7411 u88 88),Z192⟩,⟨Z1063,Z4880,Z1063,Z1063⟩,⟨(R u16 Z1639 16),Z5295,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2679,Z6066,Z2679,Z2679⟩⟩,⟨⟨Z351,(R Z4144 u78 78),(R Z7578 u92 92),Z351⟩,⟨(R Z1197 u88 88),Z4977,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z1892 45),(R Z5430 u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2928 113),Z6418,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4532 u93 93),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1339,(R Z5084 u78 78),Z1339,Z1339⟩,⟨Z2202,Z5563,Z2202,Z2202⟩,⟨(R u118 Z3201 118),(R Z6796 u92 92),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,Z7092,(R u65 Z62 65)⟩,⟨Z960,(R Z4798 u127 127),Z960,Z960⟩,⟨Z1558,Z5198,Z1558,Z1558⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z5787 u127 127),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3845,Z7435,(R u65 Z239 65)⟩,⟨Z1103,(R Z4907 u78 78),Z1103,Z1103⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5323,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u118 Z2770 118),Z6144,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z392,Z4204,(R (R Z7633 u88 88) u92 92),Z392⟩,⟨Z1217,(R Z5002 u93 93),Z1217,Z1217⟩,⟨(R u118 Z1979 118),(R Z5460 u93 93),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨Z2979,(R Z6464 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u45 Z634 45),(R Z4620 u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1363,(R (R Z5104 u78 78) u93 93),Z1363,Z1363⟩,⟨(R u107 Z2236 107),(R Z5605 u93 93),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 (R u48 Z3283 48) 64),(R Z6826 u88 88),(R u64 (R u48 Z3283 48) 64),(R u64 (R u48 Z3283 48) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R Z7196 u40 40),(R u65 Z115 65)⟩,⟨Z992,Z4824,Z992,Z992⟩,⟨Z1581,Z5231,Z1581,Z1581⟩,⟨(R u49 Z2591 49),(R Z5861 u127 127),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z289,Z3885,Z7492,Z289⟩,⟨Z1148,Z4933,Z1148,Z1148⟩,⟨Z1780,Z5349,Z1780,Z1780⟩,⟨Z2787,(R Z6304 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z471,Z4304,(R (R Z7673 u40 40) u88 88),Z471⟩,⟨Z1279,Z5034,Z1279,Z1279⟩,⟨Z2043,Z5495,Z2043,Z2043⟩,⟨(R u107 Z3028 107),(R Z6544 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4733 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1410 u92 92),(R Z5125 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2313 109),(R Z5651 u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3372,Z6903,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z167,Z3680,Z7246,Z167⟩,⟨Z1008,(R Z4853 u93 93),Z1008,Z1008⟩,⟨Z1615,(R Z5264 u93 93),Z1615,Z1615⟩,⟨Z2653,Z6000,Z2653,Z2653⟩⟩,⟨⟨Z331,Z4060,Z7532,Z331⟩,⟨Z1166,(R Z4955 u93 93),Z1166,Z1166⟩,⟨(R (R Z1863 u40 40) u44 44),Z5400,(R (R Z1863 u40 40) u44 44),(R (R Z1863 u40 40) u44 44)⟩,⟨Z2836,(R Z6356 u88 88),Z2836,Z2836⟩⟩,⟨⟨Z509,(R Z4420 u127 127),(R (R Z7756 u40 40) u92 92),Z509⟩,⟨Z1315,(R Z5058 u78 78),Z1315,Z1315⟩,⟨(R Z2097 u112 112),(R Z5521 u93 93),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R Z3102 u92 92),Z6680,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(R Z4754 u78 78),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1468,(R (R Z5146 u78 78) u93 93),Z1468,Z1468⟩,⟨(R u109 Z2363 109),(R Z5707 u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3465,(R Z6959 u88 88),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,Z6964,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4762 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1487,(R Z5151 u78 78),Z1487,Z1487⟩,⟨(R u49 Z2491 49),(R (R Z5716 u93 93) u127 127),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z178,Z3708,Z7258,Z178⟩,⟨Z1031,Z4859,Z1031,Z1031⟩,⟨(R (R Z1624 u93 93) u127 127),Z5269,(R (R Z1624 u93 93) u127 127),(R (R Z1624 u93 93) u127 127)⟩,⟨Z2663,Z6024,Z2663,Z2663⟩⟩,⟨⟨Z336,(R Z4080 u93 93),(R Z7552 u40 40),Z336⟩,⟨Z1186,Z4963,Z1186,Z1186⟩,⟨Z1877,(R Z5414 u127 127),Z1877,Z1877⟩,⟨(R u64 Z2845 64),(R Z6380 u40 40),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u43 Z531 43),Z4476,(R Z7776 u40 40),(R u43 Z531 43)⟩,⟨Z1320,(R Z5069 u78 78),Z1320,Z1320⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5531 u127 127),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u45 Z3115 45),(R Z6742 u40 40),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3546,(R Z7003 u40 40),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z930 u81 81),(R Z4783 u127 127),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1530,(R Z5181 u78 78),Z1530,Z1530⟩,⟨(R u113 Z2515 113),(R Z5767 u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3767,(R Z7417 u40 40),(R u1 Z206 1)⟩,⟨(R (R Z1089 u81 81) u93 93),Z4892,(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨(R u64 (R u16 Z1644 16) 64),Z5308,(R u64 (R u16 Z1644 16) 64),(R u64 (R u16 Z1644 16) 64)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6080 u40 40),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z356,(R Z4164 u78 78),(R Z7589 u92 92),Z356⟩,⟨Z1204,Z4982,Z1204,Z1204⟩,⟨(R u109 Z1930 109),Z5440,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2962,(R Z6428 u40 40),Z2962,Z2962⟩⟩,⟨⟨Z593,Z4556,Z593,Z593⟩,⟨Z1350,(R Z5089 u78 78),Z1350,Z1350⟩,⟨(R u43 Z2224 43),(R Z5576 u127 127),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 Z3216 64),(R Z6806 u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3587,Z7137,(R u65 Z67 65)⟩,⟨Z971,Z4803,Z971,Z971⟩,⟨(R (R Z1569 u78 78) u93 93),Z5210,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z5834 u127 127),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z263,Z3861,(R Z7451 u92 92),Z263⟩,⟨(R Z1119 u54 54),(R Z4913 u78 78),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1745,Z5328,Z1745,Z1745⟩,⟨(R u118 Z2775 118),Z6182,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4228,(R (R (R Z7646 u40 40) u88 88) u92 92),(R (R Z404 u80 80) u88 88)⟩,⟨Z1224,Z5012,Z1224,Z1224⟩,⟨(R u118 Z1986 118),Z5465,(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨Z2987,(R Z6484 u88 88),Z2987,Z2987⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4672 u127 127),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1371,(R Z5113 u78 78),Z1371,Z1371⟩,⟨(R u107 Z2241 107),Z5614,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3321,(R Z6850 u40 40),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,Z7216,(R u65 Z128 65)⟩,⟨Z997,Z4834,Z997,Z997⟩,⟨Z1586,Z5243,Z1586,Z1586⟩,⟨(R u113 Z2612 113),(R Z5872 u127 127),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3996,(R (R Z7506 u40 40) u88 88),(R Z298 u78 78)⟩,⟨Z1153,Z4938,Z1153,Z1153⟩,⟨(R u107 Z1818 107),(R Z5370 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2803,Z6314,Z2803,Z2803⟩⟩,⟨⟨Z483,(R Z4328 u93 93),(R Z7695 u92 92),Z483⟩,⟨(R (R Z1302 u81 81) u93 93),Z5043,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2076,(R Z5505 u127 127),Z2076,Z2076⟩,⟨(R Z3047 u127 127),Z6572,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u16 Z779 16),(R Z4740 u93 93),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1422,(R Z5130 u78 78),Z1422,Z1422⟩,⟨(R u109 Z2320 109),Z5663,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3382,Z6908,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,(R Z6973 u88 88),(R u1 Z14 1)⟩,⟨Z900,(R (R Z4767 u78 78) u127 127),Z900,Z900⟩,⟨Z1492,(R (R Z5156 u78 78) u127 127),Z1492,Z1492⟩,⟨(R u49 Z2495 49),(R Z5747 u93 93),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z185,Z3716,Z7269,Z185⟩,⟨(R (R Z1040 u88 88) u92 92),Z4865,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u16 Z1628 16),Z5274,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2672,Z6036,Z2672,Z2672⟩⟩,⟨⟨Z343,Z4112,(R Z7569 u88 88),Z343⟩,⟨Z1190,Z4967,Z1190,Z1190⟩,⟨Z1884,Z5418,Z1884,Z1884⟩,⟨(R u118 Z2867 118),(R Z6402 u88 88),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u107 Z548 107),Z4500,(R Z7782 u40 40),(R u107 Z548 107)⟩,⟨Z1324,(R Z5073 u78 78),Z1324,Z1324⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5540 u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3153 u93 93) u127 127),Z6779,(R (R Z3153 u93 93) u127 127),(R (R Z3153 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3555,Z7009,(R u1 Z38 1)⟩,⟨(R Z934 u81 81),(R Z4788 u93 93),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1536,(R (R Z5189 u78 78) u127 127),Z1536,Z1536⟩,⟨Z2522,Z5776,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z225 65),Z3795,(R (R Z7424 u88 88) u92 92),(R u65 Z225 65)⟩,⟨(R (R Z1094 u81 81) u93 93),(R Z4900 u127 127),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u128 128),(R Z5312 u127 127),(R (R (R Z1674 u80 80) u92 92) u128 128),(R (R (R Z1674 u80 80) u92 92) u128 128)⟩,⟨(R u113 Z2719 113),Z6112,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4180 u78 78),Z7597,(R u16 Z364 16)⟩,⟨Z1208,Z4988,Z1208,Z1208⟩,⟨Z1950,Z5448,Z1950,Z1950⟩,⟨Z2970,Z6440,Z2970,Z2970⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4576,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1354 u92 92),(R Z5096 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2228 107),Z5584,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 (R u48 Z3270 48) 64),(R Z6812 u40 40),(R u64 (R u48 Z3270 48) 64),(R u64 (R u48 Z3270 48) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3594,Z7142,(R u65 Z71 65)⟩,⟨(R Z984 u81 81),Z4811,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1574,Z5219,Z1574,Z1574⟩,⟨(R u113 Z2558 113),Z5847,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z269,Z3875,Z7456,Z269⟩,⟨(R u118 Z1130 118),(R Z4919 u78 78),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1756,Z5333,Z1756,Z1756⟩,⟨(R u118 Z2780 118),(R Z6196 u92 92),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u1 Z420 1),Z4248,(R Z7652 u88 88),(R u1 Z420 1)⟩,⟨Z1254,Z5017,Z1254,Z1254⟩,⟨(R (R Z2017 u40 40) u47 47),Z5471,(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨Z2996,Z6501,Z2996,Z2996⟩⟩,⟨⟨Z688,(R Z4692 u127 127),Z688,Z688⟩,⟨Z1383,(R Z5117 u78 78),Z1383,Z1383⟩,⟨(R u107 Z2276 107),Z5639,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3326,Z6860,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z158,Z3656,Z7225,Z158⟩,⟨Z1001,(R Z4838 u93 93),Z1001,Z1001⟩,⟨Z1590,(R Z5247 u93 93),Z1590,Z1590⟩,⟨Z2626,Z5972,Z2626,Z2626⟩⟩,⟨⟨Z310,Z4012,(R Z7516 u40 40),Z310⟩,⟨Z1157,Z4946,Z1157,Z1157⟩,⟨Z1833,Z5376,Z1833,Z1833⟩,⟨Z2817,(R Z6328 u40 40),Z2817,Z2817⟩⟩,⟨⟨Z489,Z4364,(R Z7734 u92 92),Z489⟩,⟨Z1307,Z5051,Z1307,Z1307⟩,⟨Z2082,Z5509,Z2082,Z2082⟩,⟨Z3067,Z6592,Z3067,Z3067⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),Z4747,(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1429,(R Z5135 u78 78),Z1429,Z1429⟩,⟨(R u109 Z2324 109),(R Z5671 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3418,Z6935,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R Z6980 u88 88),(R u65 Z21 65)⟩,⟨Z907,Z4772,Z907,Z907⟩,⟨Z1522,(R Z5168 u78 78),Z1522,Z1522⟩,⟨(R u49 Z2505 49),(R (R Z5752 u93 93) u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z189,Z3724,Z7402,Z189⟩,⟨Z1051,Z4873,Z1051,Z1051⟩,⟨(R u64 Z1634 64),Z5289,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2676,Z6052,Z2676,Z2676⟩⟩,⟨⟨Z348,(R Z4132 u78 78),(R Z7573 u88 88),Z348⟩,⟨Z1194,Z4973,Z1194,Z1194⟩,⟨Z1888,Z5427,Z1888,Z1888⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z6412 u92 92),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4516 u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1328,(R (R Z5077 u78 78) u93 93),Z1328,Z1328⟩,⟨(R (R Z2177 u44 44) u46 46),Z5549,(R (R Z2177 u44 44) u46 46),(R (R Z2177 u44 44) u46 46)⟩,⟨(R u118 Z3189 118),Z6788,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3569,Z7073,(R u1 Z43 1)⟩,⟨Z957,Z4795,Z957,Z957⟩,⟨Z1541,Z5193,Z1541,Z1541⟩,⟨(R u49 Z2530 49),Z5784,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R Z7429 u88 88),(R u65 Z232 65)⟩,⟨Z1098,(R Z4904 u78 78),Z1098,Z1098⟩,⟨Z1678,(R Z5316 u93 93),Z1678,Z1678⟩,⟨(R u118 Z2764 118),(R Z6124 u88 88),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z380,(R (R Z4188 u78 78) u127 127),Z7602,Z380⟩,⟨Z1214,Z4998,Z1214,Z1214⟩,⟨(R (R (R Z1969 u40 40) u46 46) u54 54),(R Z5453 u127 127),(R (R (R Z1969 u40 40) u46 46) u54 54),(R (R (R Z1969 u40 40) u46 46) u54 54)⟩,⟨Z2975,(R (R Z6456 u88 88) u92 92),Z2975,Z2975⟩⟩,⟨⟨Z618,Z4600,Z618,Z618⟩,⟨Z1360,(R (R Z5101 u78 78) u127 127),Z1360,Z1360⟩,⟨(R u107 Z2233 107),(R Z5597 u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 (R u48 Z3278 48) 64),(R Z6821 u88 88),(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3601,Z7191,(R u1 Z91 1)⟩,⟨Z989,Z4820,Z989,Z989⟩,⟨Z1578,Z5223,Z1578,Z1578⟩,⟨(R u49 Z2587 49),Z5858,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z277,Z3882,(R Z7477 u40 40),Z277⟩,⟨(R u118 Z1140 118),Z4924,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1774,(R Z5339 u127 127),Z1774,Z1774⟩,⟨(R u118 Z2784 118),Z6296,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R u65 Z449 65),Z4268,(R Z7657 u88 88),(R u65 Z449 65)⟩,⟨Z1267,Z5023,Z1267,Z1267⟩,⟨Z2026,Z5485,Z2026,Z2026⟩,⟨(R u43 Z3015 43),Z6528,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z764,Z4724,Z764,Z764⟩,⟨(R Z1407 u92 92),(R Z5121 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2309 45),Z5648,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3351,(R Z6872 u40 40),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z162,Z3674,(R Z7235 u88 88),Z162⟩,⟨Z1005,Z4847,Z1005,Z1005⟩,⟨Z1603,Z5256,Z1603,Z1603⟩,⟨Z2650,(R Z5984 u88 88),Z2650,Z2650⟩⟩,⟨⟨Z328,(R Z4048 u127 127),(R Z7526 u92 92),Z328⟩,⟨Z1161,(R Z4951 u127 127),Z1161,Z1161⟩,⟨(R (R Z1858 u40 40) u44 44),(R Z5381 u127 127),(R (R Z1858 u40 40) u44 44),(R (R Z1858 u40 40) u44 44)⟩,⟨Z2832,Z6344,Z2832,Z2832⟩⟩,⟨⟨(R Z506 u78 78),Z4400,(R Z7739 u92 92),(R Z506 u78 78)⟩,⟨Z1311,(R Z5055 u127 127),Z1311,Z1311⟩,⟨Z2091,Z5518,Z2091,Z2091⟩,⟨(R Z3099 u128 128),Z6620,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u48 (R u16 Z792 16) 48),(R Z4751 u78 78),(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,⟨Z1435,(R (R Z5142 u78 78) u93 93),Z1435,Z1435⟩,⟨(R u109 Z2328 109),(R Z5704 u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3456,Z6941,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3527,(R Z6996 u92 92),(R u65 Z27 65)⟩,⟨Z923,Z4778,Z923,Z923⟩,⟨Z1526,(R Z5176 u78 78),Z1526,Z1526⟩,⟨(R u113 Z2509 113),(R Z5760 u127 127),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z193,Z3741,Z7412,Z193⟩,⟨Z1064,(R Z4882 u127 127),Z1064,Z1064⟩,⟨(R u64 Z1640 64),Z5299,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2680,Z6068,Z2680,Z2680⟩⟩,⟨⟨Z352,(R (R Z4148 u78 78) u93 93),(R Z7582 u40 40),Z352⟩,⟨(R Z1198 u88 88),(R Z4978 u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z1904 45),Z5431,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2934 113),Z6420,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4540 u93 93),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1340,(R Z5085 u78 78),Z1340,Z1340⟩,⟨Z2203,Z5568,Z2203,Z2203⟩,⟨(R u118 Z3202 118),Z6797,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3581,Z7098,(R u65 Z63 65)⟩,⟨Z967,Z4799,Z967,Z967⟩,⟨Z1560,Z5205,Z1560,Z1560⟩,⟨(R u113 Z2550 113),(R Z5788 u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z244,Z3847,Z7442,Z244⟩,⟨Z1106,(R Z4908 u78 78),Z1106,Z1106⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5324,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u118 Z2771 118),(R Z6148 u40 40),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4208,(R Z7640 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1218,(R Z5006 u93 93),Z1218,Z1218⟩,⟨(R u118 Z1981 118),(R Z5461 u93 93),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2983,(R Z6466 u88 88),Z2983,Z2983⟩⟩,⟨⟨(R u45 Z637 45),Z4640,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1364,(R Z5105 u78 78),Z1364,Z1364⟩,⟨(R u107 Z2237 107),(R Z5606 u93 93),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 (R u48 Z3284 48) 64),(R Z6833 u40 40),(R u64 (R u48 Z3284 48) 64),(R u64 (R u48 Z3284 48) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,Z7200,(R u65 Z116 65)⟩,⟨Z993,(R Z4825 u127 127),Z993,Z993⟩,⟨Z1582,Z5232,Z1582,Z1582⟩,⟨(R u113 Z2602 113),(R Z5862 u127 127),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z3980 u78 78),Z7493,(R Z294 u78 78)⟩,⟨Z1149,Z4934,Z1149,Z1149⟩,⟨Z1781,(R Z5351 u127 127),Z1781,Z1781⟩,⟨Z2794,Z6306,Z2794,Z2794⟩⟩,⟨⟨Z472,Z4308,(R (R Z7675 u40 40) u88 88),Z472⟩,⟨Z1283,(R Z5035 u127 127),Z1283,Z1283⟩,⟨Z2044,Z5496,Z2044,Z2044⟩,⟨(R u107 Z3033 107),(R Z6552 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z774 u80 80),Z4734,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1411 u92 92),(R (R Z5126 u78 78) u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2314 109),(R Z5652 u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3373,Z6904,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z172,Z3684,(R Z7248 u92 92),Z172⟩,⟨Z1009,(R Z4855 u93 93),Z1009,Z1009⟩,⟨(R (R Z1620 u93 93) u127 127),(R Z5265 u93 93),(R (R Z1620 u93 93) u127 127),(R (R Z1620 u93 93) u127 127)⟩,⟨Z2654,(R Z6006 u40 40),Z2654,Z2654⟩⟩,⟨⟨Z332,Z4064,(R Z7533 u40 40),Z332⟩,⟨Z1167,Z4956,Z1167,Z1167⟩,⟨Z1866,(R Z5402 u127 127),Z1866,Z1866⟩,⟨(R Z2837 u127 127),(R Z6364 u92 92),(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4428 u93 93),(R (R Z7757 u40 40) u92 92),(R Z510 u78 78)⟩,⟨Z1316,(R Z5060 u78 78),Z1316,Z1316⟩,⟨(R Z2099 u112 112),Z5526,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R (R Z3103 u92 92) u128 128),Z6684,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R Z4755 u78 78),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1471,(R (R (R Z5147 u78 78) u93 93) u127 127),Z1471,Z1471⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z5710 u93 93),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3488,Z6960,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,Z6969,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4764 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1488,(R Z5153 u78 78),Z1488,Z1488⟩,⟨(R u49 Z2492 49),(R (R Z5737 u93 93) u127 127),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z179,Z3710,(R Z7259 u40 40),Z179⟩,⟨(R (R Z1036 u88 88) u92 92),Z4860,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1625,Z5270,Z1625,Z1625⟩,⟨Z2665,Z6032,Z2665,Z2665⟩⟩,⟨⟨Z340,Z4084,(R Z7554 u40 40),Z340⟩,⟨Z1187,Z4964,Z1187,Z1187⟩,⟨Z1879,Z5415,Z1879,Z1879⟩,⟨Z2847,Z6384,Z2847,Z2847⟩⟩,⟨⟨(R u107 Z542 107),Z4480,Z7777,(R u107 Z542 107)⟩,⟨Z1321,(R Z5070 u78 78),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5532 u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u45 Z3121 45),Z6751,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z35,Z3547,Z7004,Z35⟩,⟨(R Z931 u81 81),Z4784,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1531,(R (R Z5182 u78 78) u127 127),Z1531,Z1531⟩,⟨(R u113 Z2516 113),Z5771,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3773,Z7418,(R u1 Z211 1)⟩,⟨(R (R Z1090 u81 81) u93 93),(R Z4893 u127 127),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨(R u64 (R u16 Z1645 16) 64),(R Z5309 u127 127),(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6084,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4168 u78 78),(R (R Z7591 u40 40) u92 92),(R u16 Z358 16)⟩,⟨Z1205,Z4984,Z1205,Z1205⟩,⟨(R u109 Z1931 109),Z5441,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2965,Z6430,Z2965,Z2965⟩⟩,⟨⟨Z606,Z4560,Z606,Z606⟩,⟨Z1351,(R Z5090 u78 78),Z1351,Z1351⟩,⟨(R (R (R u43 Z2225 43) u44 44) u47 47),Z5581,(R (R (R u43 Z2225 43) u44 44) u47 47),(R (R (R u43 Z2225 43) u44 44) u47 47)⟩,⟨(R u64 Z3220 64),(R Z6808 u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,Z7138,(R u65 Z68 65)⟩,⟨Z979,Z4807,Z979,Z979⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z5211 u93 93),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z5835,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z266,Z3866,Z7453,Z266⟩,⟨Z1127,(R Z4915 u78 78),Z1127,Z1127⟩,⟨Z1746,(R Z5329 u93 93),Z1746,Z1746⟩,⟨(R u118 Z2776 118),Z6184,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4232,(R (R Z7647 u88 88) u92 92),(R (R Z405 u80 80) u88 88)⟩,⟨Z1225,Z5013,Z1225,Z1225⟩,⟨(R u118 Z1988 118),Z5466,(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2988,(R Z6488 u88 88),Z2988,Z2988⟩⟩,⟨⟨(R u16 Z682 16),Z4680,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1375,(R (R Z5114 u78 78) u127 127),Z1375,Z1375⟩,⟨(R u107 Z2270 107),Z5615,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3322,Z6851,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3652,(R Z7217 u92 92),(R u65 Z130 65)⟩,⟨Z998,Z4835,Z998,Z998⟩,⟨Z1587,Z5244,Z1587,Z1587⟩,⟨(R u113 Z2614 113),Z5956,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4000,(R Z7507 u88 88),(R Z299 u78 78)⟩,⟨Z1154,Z4939,Z1154,Z1154⟩,⟨(R u107 Z1819 107),Z5373,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2806,Z6316,Z2806,Z2806⟩⟩,⟨⟨Z484,Z4332,Z7697,Z484⟩,⟨(R Z1304 u81 81),Z5044,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2078,Z5506,Z2078,Z2078⟩,⟨Z3052,Z6576,Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u16 Z781 16) 48),Z4741,(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,⟨Z1423,(R Z5131 u78 78),Z1423,Z1423⟩,⟨(R u109 Z2321 109),Z5668,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3412,Z6915,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,(R Z6974 u88 88),(R u1 Z18 1)⟩,⟨Z904,Z4768,Z904,Z904⟩,⟨Z1519,(R Z5161 u78 78),Z1519,Z1519⟩,⟨(R u49 Z2496 49),(R (R Z5749 u93 93) u127 127),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z186,Z3718,(R Z7281 u40 40),Z186⟩,⟨(R (R Z1041 u88 88) u92 92),Z4866,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1630,Z5275,Z1630,Z1630⟩,⟨Z2673,Z6044,Z2673,Z2673⟩⟩,⟨⟨Z345,(R Z4120 u127 127),(R Z7570 u88 88),Z345⟩,⟨Z1191,(R Z4968 u93 93),Z1191,Z1191⟩,⟨Z1885,Z5419,Z1885,Z1885⟩,⟨(R u118 Z2869 118),(R Z6404 u88 88),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u107 Z551 107),Z4504,(R Z7784 u40 40),(R u107 Z551 107)⟩,⟨Z1325,(R Z5074 u78 78),Z1325,Z1325⟩,⟨Z2155,(R (R Z5541 u93 93) u127 127),Z2155,Z2155⟩,⟨Z3158,(R Z6781 u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3557,Z7029,(R u1 Z39 1)⟩,⟨Z936,Z4789,Z936,Z936⟩,⟨Z1538,(R Z5190 u78 78),Z1538,Z1538⟩,⟨(R u49 Z2524 49),Z5777,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3799,(R Z7425 u88 88),(R u65 Z226 65)⟩,⟨Z1095,Z4901,Z1095,Z1095⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),Z5313,(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2720 113),Z6116,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z365,(R Z4184 u78 78),Z7598,Z365⟩,⟨Z1209,Z4989,Z1209,Z1209⟩,⟨(R (R (R Z1964 u40 40) u46 46) u54 54),Z5450,(R (R (R Z1964 u40 40) u46 46) u54 54),(R (R (R Z1964 u40 40) u46 46) u54 54)⟩,⟨Z2971,Z6442,Z2971,Z2971⟩⟩,⟨⟨(R Z615 u92 92),Z4580,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1355 u92 92),(R Z5098 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2229 107),(R Z5585 u127 127),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 (R u48 Z3272 48) 64),Z6815,(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩⟩,⟨⟨⟨Z87,Z3595,(R Z7160 u40 40),Z87⟩,⟨(R Z985 u81 81),(R Z4812 u127 127),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1575,Z5220,Z1575,Z1575⟩,⟨Z2575,Z5850,Z2575,Z2575⟩⟩,⟨⟨Z270,Z3878,Z7458,Z270⟩,⟨(R u118 Z1131 118),(R (R Z4920 u78 78) u127 127),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1768,Z5334,Z1768,Z1768⟩,⟨(R u118 Z2781 118),Z6204,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4252 u127 127),(R Z7653 u88 88),(R u1 Z423 1)⟩,⟨Z1255,Z5018,Z1255,Z1255⟩,⟨(R (R Z2018 u40 40) u47 47),(R Z5472 u127 127),(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨Z2997,Z6508,Z2997,Z2997⟩⟩,⟨⟨(R Z696 u46 46),Z4712,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1397,(R Z5118 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2277 107),Z5640,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3328,(R Z6863 u40 40),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z159,Z3660,(R Z7227 u88 88),Z159⟩,⟨Z1002,Z4843,Z1002,Z1002⟩,⟨Z1591,Z5248,Z1591,Z1591⟩,⟨Z2628,Z5976,Z2628,Z2628⟩⟩,⟨⟨Z319,Z4028,Z7519,Z319⟩,⟨Z1158,Z4948,Z1158,Z1158⟩,⟨Z1837,Z5378,Z1837,Z1837⟩,⟨Z2819,Z6332,Z2819,Z2819⟩⟩,⟨⟨Z499,(R Z4368 u127 127),(R (R Z7735 u40 40) u92 92),Z499⟩,⟨Z1308,Z5052,Z1308,Z1308⟩,⟨Z2085,(R Z5510 u93 93),Z2085,Z2085⟩,⟨(R u64 Z3070 64),Z6604,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),Z4748,(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1432,(R Z5136 u78 78),Z1432,Z1432⟩,⟨(R u109 Z2325 109),Z5689,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3437,(R Z6936 u92 92),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R Z6982 u92 92),(R u65 Z23 65)⟩,⟨Z908,(R Z4773 u93 93),Z908,Z908⟩,⟨Z1523,(R Z5169 u78 78),Z1523,Z1523⟩,⟨(R u113 Z2506 113),Z5757,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z190,Z3733,(R Z7405 u40 40),Z190⟩,⟨Z1057,Z4874,Z1057,Z1057⟩,⟨Z1636,Z5290,Z1636,Z1636⟩,⟨Z2677,(R Z6056 u88 88),Z2677,Z2677⟩⟩,⟨⟨Z349,(R Z4136 u78 78),(R Z7575 u88 88),Z349⟩,⟨(R Z1195 u88 88),Z4975,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1889,Z5428,Z1889,Z1889⟩,⟨Z2893,Z6414,Z2893,Z2893⟩⟩,⟨⟨(R u107 Z558 107),(R Z4520 u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1330,(R Z5078 u78 78),Z1330,Z1330⟩,⟨(R (R Z2178 u44 44) u46 46),(R Z5550 u127 127),(R (R Z2178 u44 44) u46 46),(R (R Z2178 u44 44) u46 46)⟩,⟨Z3191,Z6793,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R Z7083 u88 88),(R u1 Z44 1)⟩,⟨Z958,Z4796,Z958,Z958⟩,⟨Z1545,Z5194,Z1545,Z1545⟩,⟨(R u49 Z2531 49),(R Z5785 u127 127),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3842,(R Z7432 u88 88),(R u65 Z233 65)⟩,⟨Z1100,(R Z4905 u78 78),Z1100,Z1100⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5317,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u118 Z2768 118),(R Z6132 u92 92),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z383,Z4192,Z7603,Z383⟩,⟨Z1215,Z5000,Z1215,Z1215⟩,⟨(R u118 Z1972 118),(R Z5454 u93 93),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨Z2976,(R Z6458 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u45 Z622 45),Z4612,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1361,(R Z5102 u78 78),Z1361,Z1361⟩,⟨(R u107 Z2234 107),(R Z5598 u93 93),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 (R u48 Z3280 48) 64),(R (R Z6823 u40 40) u88 88),(R u64 (R u48 Z3280 48) 64),(R u64 (R u48 Z3280 48) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3602,(R Z7192 u92 92),(R u1 Z100 1)⟩,⟨Z990,Z4822,Z990,Z990⟩,⟨Z1579,(R Z5224 u93 93),Z1579,Z1579⟩,⟨(R u49 Z2588 49),(R Z5859 u127 127),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z285,Z3883,Z7481,Z285⟩,⟨(R u118 Z1141 118),Z4925,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1778,(R Z5341 u93 93),Z1778,Z1778⟩,⟨(R u118 Z2785 118),Z6298,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z455,(R Z4272 u93 93),(R Z7658 u88 88),Z455⟩,⟨Z1276,Z5025,Z1276,Z1276⟩,⟨Z2032,(R Z5487 u127 127),Z2032,Z2032⟩,⟨(R u43 Z3018 43),(R Z6536 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z767,(R Z4728 u127 127),Z767,Z767⟩,⟨(R Z1408 u92 92),(R Z5123 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2311 45),(R Z5649 u127 127),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3353,Z6892,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z164,Z3675,(R Z7236 u88 88),Z164⟩,⟨Z1006,(R Z4848 u127 127),Z1006,Z1006⟩,⟨Z1604,(R Z5257 u127 127),Z1604,Z1604⟩,⟨Z2651,(R Z5992 u92 92),Z2651,Z2651⟩⟩,⟨⟨Z329,(R Z4052 u78 78),(R Z7529 u92 92),Z329⟩,⟨Z1163,Z4953,Z1163,Z1163⟩,⟨(R (R Z1859 u40 40) u44 44),Z5384,(R (R Z1859 u40 40) u44 44),(R (R Z1859 u40 40) u44 44)⟩,⟨(R Z2834 u127 127),Z6350,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R Z507 u78 78),Z4412,(R Z7745 u92 92),(R Z507 u78 78)⟩,⟨Z1312,(R Z5056 u127 127),Z1312,Z1312⟩,⟨Z2094,Z5519,Z2094,Z2094⟩,⟨(R (R Z3100 u92 92) u128 128),Z6648,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u48 (R u16 Z793 16) 48),(R Z4752 u78 78),(R u48 (R u16 Z793 16) 48),(R u48 (R u16 Z793 16) 48)⟩,⟨Z1439,(R (R Z5144 u78 78) u93 93),Z1439,Z1439⟩,⟨(R u109 Z2360 109),Z5705,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3462,Z6944,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3533,(R Z6999 u92 92),(R u65 Z28 65)⟩,⟨Z924,Z4780,Z924,Z924⟩,⟨Z1527,(R (R Z5177 u78 78) u127 127),Z1527,Z1527⟩,⟨(R u113 Z2511 113),Z5764,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3756,(R Z7413 u92 92),Z194⟩,⟨Z1065,Z4886,Z1065,Z1065⟩,⟨(R u64 (R u16 Z1641 16) 64),Z5301,(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,⟨Z2681,Z6070,Z2681,Z2681⟩⟩,⟨⟨Z353,(R Z4152 u78 78),Z7585,Z353⟩,⟨(R Z1199 u88 88),Z4979,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z1905 45),(R Z5432 u93 93),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2942,Z6422,Z2942,Z2942⟩⟩,⟨⟨Z579,(R Z4544 u93 93),Z579,Z579⟩,⟨Z1341,(R Z5086 u78 78),Z1341,Z1341⟩,⟨Z2204,(R Z5571 u127 127),Z2204,Z2204⟩,⟨Z3203,Z6798,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3582,(R Z7109 u88 88),(R u65 Z64 65)⟩,⟨Z968,Z4800,Z968,Z968⟩,⟨Z1563,Z5206,Z1563,Z1563⟩,⟨(R u113 Z2551 113),(R Z5815 u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z3848,(R Z7444 u92 92),Z247⟩,⟨Z1107,(R Z4909 u78 78),Z1107,Z1107⟩,⟨Z1731,Z5325,Z1731,Z1731⟩,⟨(R u118 Z2772 118),Z6152,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4212 u93 93),(R Z7641 u88 88),(R Z401 u80 80)⟩,⟨Z1219,(R Z5008 u93 93),Z1219,Z1219⟩,⟨Z1982,(R Z5462 u93 93),Z1982,Z1982⟩,⟨Z2984,(R Z6468 u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u45 Z638 45),Z4644,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1365,(R Z5109 u78 78),Z1365,Z1365⟩,⟨(R u107 Z2238 107),(R (R Z5607 u93 93) u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3318,(R Z6839 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R Z7203 u88 88),(R u65 Z117 65)⟩,⟨Z994,(R Z4827 u93 93),Z994,Z994⟩,⟨Z1583,(R Z5234 u127 127),Z1583,Z1583⟩,⟨(R u113 Z2603 113),Z5869,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3984,Z7498,(R Z295 u78 78)⟩,⟨Z1150,Z4935,Z1150,Z1150⟩,⟨Z1782,Z5359,Z1782,Z1782⟩,⟨Z2795,Z6308,Z2795,Z2795⟩⟩,⟨⟨Z475,(R Z4312 u127 127),(R Z7680 u88 88),Z475⟩,⟨Z1284,Z5038,Z1284,Z1284⟩,⟨Z2046,(R Z5498 u127 127),Z2046,Z2046⟩,⟨(R u107 Z3035 107),(R Z6560 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z775 u80 80),Z4737,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1415,(R (R Z5127 u78 78) u93 93),Z1415,Z1415⟩,⟨(R u109 Z2315 109),(R Z5653 u93 93),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3375,(R Z6905 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z173,Z3686,(R (R Z7251 u40 40) u92 92),Z173⟩,⟨Z1018,(R Z4856 u93 93),Z1018,Z1018⟩,⟨(R (R Z1621 u93 93) u127 127),(R Z5266 u93 93),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨Z2659,(R Z6008 u40 40),Z2659,Z2659⟩⟩,⟨⟨Z333,Z4068,Z7534,Z333⟩,⟨Z1168,Z4958,Z1168,Z1168⟩,⟨Z1873,Z5405,Z1873,Z1873⟩,⟨(R Z2838 u127 127),Z6368,(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨(R Z511 u78 78),Z4448,Z7769,(R Z511 u78 78)⟩,⟨Z1317,(R Z5061 u78 78),Z1317,Z1317⟩,⟨(R Z2100 u112 112),Z5528,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6722,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(R Z4756 u78 78),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨Z1475,(R Z5148 u78 78),Z1475,Z1475⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5713 u93 93),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3489,(R Z6961 u92 92),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32075 ok32075)
