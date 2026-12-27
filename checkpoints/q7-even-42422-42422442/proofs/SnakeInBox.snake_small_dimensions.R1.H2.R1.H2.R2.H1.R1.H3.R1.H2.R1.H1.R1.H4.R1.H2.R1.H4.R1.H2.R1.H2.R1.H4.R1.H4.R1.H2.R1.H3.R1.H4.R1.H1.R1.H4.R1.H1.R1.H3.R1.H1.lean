import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s37530 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 7674638261661448142890) (lf 57349)) (node (lf 130303739125925) (lf 1144021520621748288) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769540) (lf 8855392005370522796062) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282160193960349040680) (lf 1071972721200316458) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 900803497552822404) (lf 3342661) (lf 9003074055346641010738) (lf 900803497552822404)) (node (lf 91882494649641645491191848) (lf 105564659515436) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62128917192777) (lf 7822239236948668891180) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 7674593206973476683784) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10268893319) (lf 3219847) (lf 10268893319) (lf 10268893319)) (node (lf 34638710399019) (lf 13422788680) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288921) (lf 8265060179407863906358) (lf 6510288921) (lf 6510288921)) (node (lf 9445818463007429755056) (lf 6493992585651732906004) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 94569074278532) (lf 819744752982736926) (lf 94569074278532) (lf 94569074278532)) (node (lf 4362592317) (lf 8855392002071987912728) (lf 4362592317) (lf 4362592317)) (node (lf 1153045214564909264) (lf 1080987064193646688) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 70926889558077) (lf 8560081973902582349860) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1335435) (lf 3162411) (lf 936842186350641194) (lf 1335435)) (node (lf 26941189349391) (lf 10200875032) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551710789) (lf 1144009971319816232) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960491) (lf 116011093704764) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624500363) (lf 3424597) (lf 8707800054874742849596) (lf 13624500363)) (node (lf 32439284441139) (lf 116559910174766) (lf 32439284441139) (lf 32439284441139)) (node (lf 1080987069898670280) (lf 8264961095818015064110) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1974385) (lf 8781442887394336833544) (lf 1974385) (lf 1974385))) (node (node (lf 972861642219094152) (lf 10939990040) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1126003273486450842) (lf 139652204838996) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1007699) (lf 8855446063959214129210) (lf 1007699) (lf 1007699)) (node (lf 13724904574675183108148) (lf 6567833605142233874452) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1035927981531652258) (lf 107215269134376) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663171) (lf 774706000816341022) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 950352989393338382) (lf 1990891) (lf 1990891)) (node (lf 115457101795695841518534718) (lf 8781496945983028166692) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1351813) (lf 3375413) (lf 846773491130138672) (lf 1351813)) (node (lf 61026049777679) (lf 94568603549726) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 102262903357480) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 1153044112770859068) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198697607) (lf 3162467) (lf 1153035862406725694) (lf 113811198697607)) (node (lf 64325524299827) (lf 102266795671606) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002018649834406036) (lf 9371954891426951331886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722499121) (lf 1044909887320473608) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1810581) (lf 12886237248) (lf 1810581) (lf 1810581)) (node (lf 11658900736126696767532) (lf 954846689523728408) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2056395) (lf 8265096213702441074752) (lf 2056395) (lf 2056395)) (node (lf 16577880247) (lf 9002857866071852417044) (lf 16577880247) (lf 16577880247))) (node (node (lf 32438747504683) (lf 95668451377198) (lf 32438747504683) (lf 32438747504683)) (node (lf 1630279) (lf 837756396002246686) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 1004400584444756004) (lf 7852564517) (lf 7852564517)) (node (lf 70926889525313) (lf 6494019617145101828134) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 10134610055) (lf 3244349) (lf 8707908134668730171440) (lf 10134610055)) (node (lf 8781442908838841073806) (lf 426024) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532717199) (lf 1144030862041055272) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080994218401956012) (lf 6125057697579801018376) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 46732801155093) (lf 3244399) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503578662) (lf 131953878499386) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777815) (lf 116556554731572) (lf 1777815) (lf 1777815)) (node (lf 141303419363505) (lf 6936741461720796839950) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 319523) (lf 878288798956634136) (lf 319523) (lf 319523)) (node (lf 69823350956063) (lf 83571205636120) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810637) (lf 8855365006862502707272) (lf 1810637) (lf 1810637)) (node (lf 1908953) (lf 8781397866791225835556) (lf 1908953) (lf 1908953))) (node (node (lf 1417261) (lf 1008913531129298998) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 8264979101420431556638) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 1004406082137194534) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 7674692302657953431590) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548883) (lf 3178789) (lf 9002803834970951778346) (lf 548883)) (node (lf 11879686309) (lf 1008922877850550356) (lf 11879686309) (lf 11879686309)) (node (lf 8560262142083443769480) (lf 9371954882630858309662) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282160193960214593576) (lf 846773492539424816) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 109961364447364) (lf 3375437) (lf 936852081955291196) (lf 109961364447364)) (node (lf 11216124835161333661736) (lf 116559775957036) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 132505178595533) (lf 837764097012875308) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735759) (lf 6494019600652427411464) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546503) (lf 3441021) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550665770) (lf 123158993305676) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777877) (lf 9371954895824997842998) (lf 1777877) (lf 1777877)) (node (lf 16846332147) (lf 7674584206371291693076) (lf 16846332147) (lf 16846332147))) (node (node (lf 1026915284114751620) (lf 878307491057238046) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8657575999) (lf 9372026936926361485336) (lf 8657575999) (lf 8657575999)) (node (lf 876647) (lf 116009886015530) (lf 876647) (lf 876647)) (node (lf 114852675792889672658419772) (lf 9445525689442251440164) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 9002947950159027896362) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 100065759117336) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249052440094493458500) (lf 116553870114856) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15906726091) (lf 950373883201585212) (lf 15906726091) (lf 15906726091))) (node (node (lf 1679493) (lf 3359063) (lf 8707908141265799938108) (lf 1679493)) (node (lf 92487031301390908245950482) (lf 139649654702126) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1745107) (lf 8264979110216524578862) (lf 1745107) (lf 1745107)) (node (lf 62129856946225) (lf 7674647250169005228040) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269907) (lf 13087522846) (lf 1269907) (lf 1269907)) (node (lf 35738222026805) (lf 16107143280) (lf 35738222026805) (lf 35738222026805)) (node (lf 104576584825608356753915930) (lf 9372026955618059157562) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443547861) (lf 9002803822876323872788) (lf 16443547861) (lf 16443547861))) (node (node (lf 26940786663461) (lf 107213926858796) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681115941660810297348) (lf 8264916051025648255006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 1071979316391034894) (lf 1990819) (lf 1990819)) (node (lf 1153061709118619870) (lf 1098968476817014820) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 8707709976285125509168) (lf 13221798021)) (node (lf 97318524510375) (lf 102265185058846) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132676) (lf 105561438289960) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824881924623630630988) (lf 130856849883198) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 927837190347636870) (lf 3178857) (lf 1153055653616320574) (lf 927837190347636870)) (node (lf 33538661720085) (lf 113261912113206) (lf 33538661720085) (lf 33538661720085)) (node (lf 974937) (lf 864791188308672564) (lf 974937) (lf 974937)) (node (lf 70926083956785) (lf 8560226073697495678984) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 2080595983) (lf 13691805772) (lf 2080595983) (lf 2080595983)) (node (lf 12685107373) (lf 1143997876691861528) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 8855446067257749012544) (lf 1810525) (lf 1810525)) (node (lf 2023669) (lf 1153002877057744916) (lf 2023669) (lf 2023669))) (node (node (lf 90068884532266470469812234) (lf 102265520603188) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13490512007) (lf 1008893184392462366) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 950373881590972452) (lf 15638241477) (lf 15638241477)) (node (lf 17249067233) (lf 9445498668943998795814) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13356032135) (lf 3277119) (lf 9445795912016963928112) (lf 13356032135)) (node (lf 1450033) (lf 13422362664) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 131949717749800) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574827) (lf 6936714436824497684488) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10268876947) (lf 3375473) (lf 10268876947) (lf 10268876947)) (node (lf 12282388631) (lf 112163071557696) (lf 12282388631) (lf 12282388631)) (node (lf 1827015) (lf 131949717749812) (lf 1827015) (lf 1827015)) (node (lf 141303419347153) (lf 8781442890692871716878) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1368227) (lf 107212584681496) (lf 1368227) (lf 1368227)) (node (lf 34638576082975) (lf 819738703387082776) (lf 34638576082975) (lf 34638576082975)) (node (lf 778271) (lf 8855365009061525962828) (lf 778271) (lf 778271)) (node (lf 8389615731) (lf 6936741473815424745508) (lf 8389615731) (lf 8389615731))) (node (node (lf 33538124898341) (lf 864793393975787578) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035271) (lf 7379562407478526738462) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 1004399485335765034) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 9445579733737291612198) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 8707664936990316838954) (lf 1204357)) (node (lf 15906250925) (lf 123156242071648) (lf 15906250925) (lf 15906250925)) (node (lf 5167996939) (lf 819750793317302312) (lf 5167996939) (lf 5167996939)) (node (lf 16175145189) (lf 116010288398384) (lf 16175145189) (lf 16175145189))) (node (node (lf 1171595) (lf 3359055) (lf 1098981670956548156) (lf 1171595)) (node (lf 132504104607917) (lf 139649520484396) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085556937) (lf 8855446056262632734764) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452463) (lf 8707628889501600137224) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (node (lf 103916399648923) (lf 116562057658446) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272217) (lf 7822284280641524072506) (lf 15101272217) (lf 15101272217)) (node (lf 9224480056519836713138) (lf 9445471637450629873684) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88859811120685952419553314) (lf 89620801880094) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11806492703664705601584) (lf 819741997224230942) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1892581) (lf 1004399483054063624) (lf 1892581) (lf 1892581)) (node (lf 114852675792886373586534460) (lf 8707664933691781955620) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483200005) (lf 3178801) (lf 9445795908718429044778) (lf 2483200005)) (node (lf 34637770743847) (lf 112160387203096) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027432139) (lf 139646432870440) (lf 14027432139) (lf 14027432139)) (node (lf 16040943787) (lf 1062952873400885308) (lf 16040943787) (lf 16040943787))) (node (node (lf 43433863667727) (lf 3359067) (lf 9003074060844199149628) (lf 43433863667727)) (node (lf 133603213598867) (lf 13422362676) (lf 133603213598867) (lf 133603213598867)) (node (lf 1744981) (lf 8855301942174068244526) (lf 1744981) (lf 1744981)) (node (lf 70926084202577) (lf 7674692286165279014920) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10671579275) (lf 13087637548) (lf 10671579275) (lf 10671579275)) (node (lf 68723570860085) (lf 6715326495137909162008) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056413) (lf 900825486912454720) (lf 2056413) (lf 2056413)) (node (lf 8523800679) (lf 7674647256766074994708) (lf 8523800679) (lf 8523800679))) (node (node (lf 57727649128487) (lf 1008900885470511148) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111478853765) (lf 6715398556030482104350) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 116008409350164) (lf 7315726437) (lf 7315726437)) (node (lf 2105473) (lf 8707800041680603316260) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 1044931877553029168) (lf 2617319431)) (node (lf 131403519221927) (lf 113260301500446) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644900102929465414) (lf 109959484866600) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873101) (lf 1153051261139943532) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3422724115) (lf 3342697) (lf 8781713142954398154832) (lf 3422724115)) (node (lf 11363716799950764785700) (lf 12214829110) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 974919) (lf 102262903357492) (lf 974919) (lf 974919)) (node (lf 111225898279995991730552880) (lf 9445669789237164769288) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 122056462254222) (lf 15033720928) (lf 122056462254222) (lf 122056462254222)) (node (lf 35738356244527) (lf 6862963498122637312024) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241820749) (lf 9372026958916594040896) (lf 6241820749) (lf 6241820749)) (node (lf 17248985305) (lf 9445831925420820168724) (lf 17248985305) (lf 17248985305))) (node (node (lf 129205167038635) (lf 131952334995508) (lf 129205167038635) (lf 129205167038635)) (node (lf 8486430125394151096454) (lf 6863008537417445982238) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676901) (lf 1062972118612672548) (lf 15906676901) (lf 15906676901)) (node (lf 141304358772929) (lf 7674638259462424887334) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9740205143286557491204) (lf 3473729) (lf 8707709977384637136946) (lf 9740205143286557491204)) (node (lf 35737416622121) (lf 15033172008) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750412365) (lf 8264925065921484406828) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438094895) (lf 8707601867903835865096) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14295408773) (lf 3482023) (lf 14295408773) (lf 14295408773)) (node (lf 1107986125593821334) (lf 131954281152576) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1630359) (lf 8264979114614571089974) (lf 1630359) (lf 1630359)) (node (lf 141303419314353) (lf 8560136005003482988558) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 29140078370853) (lf 954870333587488792) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216672815) (lf 7379562404179991855128) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826975) (lf 1080976069077368908) (lf 1826975) (lf 1826975)) (node (lf 17114816755) (lf 8707628904894762926116) (lf 17114816755) (lf 17114816755))) (node (node (lf 59926672416805) (lf 918839888039215168) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455598217) (lf 8265006123018195828766) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 116009885745194) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 1153012772662394918) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 8560136020396645777450) (lf 1204359)) (node (lf 8707709976289488486564) (lf 131954482577520) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772278987) (lf 954858784151683112) (lf 15772278987) (lf 15772278987)) (node (lf 1080992019110461640) (lf 1071972721602969648) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10403045515) (lf 3490127) (lf 8707746011679214305340) (lf 10403045515)) (node (lf 1080969475564880044) (lf 105564793733166) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8855446076609906966728) (lf 1008901980485484590) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8855513644349823500462) (lf 792708305369038856) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268893321) (lf 3473791) (lf 10268893321) (lf 10268893321)) (node (lf 102816351084699) (lf 139651802185806) (lf 102816351084699) (lf 102816351084699)) (node (lf 761931) (lf 9371810782835944980538) (lf 761931) (lf 761931)) (node (lf 64329148440629) (lf 6936741465019331723284) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 100617059360903) (lf 95668450738216) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441906352) (lf 1080950779504033822) (lf 140750441906352) (lf 140750441906352)) (node (lf 1876131) (lf 950373879711924232) (lf 1876131) (lf 1876131)) (node (lf 115457138711704186634747998) (lf 7231970443788607258660) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 10000343173) (lf 3162419) (lf 8560090987698906873904) (lf 10000343173)) (node (lf 61027123585067) (lf 131951596797976) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306155323589) (lf 954863182198259752) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 1071979319478042684) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955787) (lf 3408225) (lf 936856480001851454) (lf 113810124955787)) (node (lf 1089973376418857106) (lf 15033172020) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704738771141) (lf 8265069182209072152622) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722695761) (lf 9002857859474782650376) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269909) (lf 12215148598) (lf 1269909) (lf 1269909)) (node (lf 68723839311917) (lf 783709901133512728) (lf 68723839311917) (lf 68723839311917)) (node (lf 1826971) (lf 918839885421969472) (lf 1826971) (lf 1826971)) (node (lf 2089207) (lf 846758097967349780) (lf 2089207) (lf 2089207))) (node (node (lf 57727112224777) (lf 837765199141748782) (lf 57727112224777) (lf 57727112224777)) (node (lf 7822338331541218279556) (lf 8855220868584682405918) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852630117) (lf 1004396186398179364) (lf 7852630117) (lf 7852630117)) (node (lf 70927023743073) (lf 8781713118765142343716) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 9597689991) (lf 3473723) (lf 8560226095687728234544) (lf 9597689991)) (node (lf 131403384971407) (lf 10604216350) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405666967755) (lf 1144026463994478632) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057627309) (lf 6051198663690790535176) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013756563) (lf 3309933) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 112162668904506) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777875) (lf 105561438289972) (lf 1777875) (lf 1777875)) (node (lf 132507192107185) (lf 6936714440123032567822) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6509813785) (lf 1335420) (lf 6509813785) (lf 6509813785)) (node (lf 35738356211743) (lf 864774695634239512) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305037) (lf 8265060189303468556360) (lf 15101305037) (lf 15101305037)) (node (lf 2007257) (lf 747687702258040868) (lf 2007257) (lf 2007257))) (node (node (lf 8633913991695816810658) (lf 139648916504628) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 57729796874309) (lf 819742001921966110) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 1153044111160246308) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1157564758318907584) (lf 6936777503711955402790) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 9740205152083657170948) (lf 3195205) (lf 1098976173398409266) (lf 9740205152083657170948)) (node (lf 62125695672361) (lf 95669054717996) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192783) (lf 1008900880973856812) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332567638062) (lf 6272640657369000624136) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3691192343) (lf 3309941) (lf 3691192343) (lf 3691192343)) (node (lf 1581209) (lf 113263120072776) (lf 1581209) (lf 1581209)) (node (lf 6510288981) (lf 8265006136212335362102) (lf 6510288981) (lf 6510288981)) (node (lf 9445818464107210014896) (lf 1152999578522861582) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 88255274414894044227608610) (lf 1144003925751349272) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 96114251527134608856891438) (lf 9371846792941266337816) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 9445746397716005191888) (lf 1008922873085821012) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 16846250171) (lf 6567833613938326896676) (lf 16846250171) (lf 16846250171))) (node (node (lf 97318390292645) (lf 1080971125838446656) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668971721) (lf 8265060166213724373022) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 1004417077522071594) (lf 1908841) (lf 1908841)) (node (lf 3293455) (lf 9445831935316424818726) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 90117) (lf 3522841) (lf 8560081977201117233194) (lf 90117)) (node (lf 12684992683) (lf 109964250021960) (lf 12684992683) (lf 12684992683)) (node (lf 7969930299079227113608) (lf 9371900839435329765406) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807456308923179341512744) (lf 1071979318270083114) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 109960357789828) (lf 3375433) (lf 9445795913116475555890) (lf 109960357789828)) (node (lf 11216124826914795126824) (lf 109962706092076) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12396716465226540220488) (lf 8264961094718503436332) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 140203907735783) (lf 8560036922513145774088) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12282175639) (lf 3375485) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487979) (lf 139651399532616) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973286937) (lf 927841587118587958) (lf 5973286937) (lf 5973286937)) (node (lf 1990771) (lf 6567779561946705330196) (lf 1990771) (lf 1990771))) (node (node (lf 125355869642914) (lf 878301993499017246) (lf 125355869642914) (lf 125355869642914)) (node (lf 70922862583869) (lf 8855446045267516456984) (lf 70922862583869) (lf 70922862583869)) (node (lf 843877) (lf 9372026976508780085344) (lf 843877) (lf 843877)) (node (lf 70926889492541) (lf 8707655926492527198244) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1597579) (lf 3195179) (lf 1062942977796063274) (lf 1597579)) (node (lf 61026184060971) (lf 94568200896536) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162629) (lf 100059182432296) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 122608163471420) (lf 7181262891) (lf 7181262891))) (node (node (lf 1417355) (lf 3473749) (lf 8781587031169715273788) (lf 1417355)) (node (lf 63225878454323) (lf 123156980039726) (lf 63225878454323) (lf 63225878454323)) (node (lf 1080987069898653896) (lf 819750798014988334) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946281) (lf 9002803816279254106120) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269787) (lf 10201096216) (lf 1269787) (lf 1269787)) (node (lf 1126003273486385306) (lf 131956428636256) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1007691) (lf 1008908579434659898) (lf 1007691) (lf 1007691)) (node (lf 112434676543674628493180980) (lf 6936768486617095995412) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1035923583015338118) (lf 123158389325864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613893) (lf 6715389548831227346974) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1004396184921784334) (lf 1925315) (lf 1925315)) (node (lf 141304358985975) (lf 9002857874867945439268) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 1613957) (lf 3424565) (lf 7231970450385677025328) (lf 1613957)) (node (lf 61027123585039) (lf 95668115193886) (lf 61027123585039) (lf 61027123585039)) (node (lf 14832738501) (lf 1144016568389681192) (lf 14832738501) (lf 14832738501)) (node (lf 68727060930605) (lf 116011630624830) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198828687) (lf 3195235) (lf 1153049056546455614) (lf 113811198828687)) (node (lf 29140480991253) (lf 105565330604086) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 1080959576402952238) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 70926084153425) (lf 1071931485487349768) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1810621) (lf 13087801408) (lf 1810621) (lf 1810621)) (node (lf 11658900734477227950124) (lf 1008889885857480728) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1663131) (lf 8855392024062220468288) (lf 1663131) (lf 1663131)) (node (lf 17114783975) (lf 9445579723841686962196) (lf 17114783975) (lf 17114783975))) (node (node (lf 90067113590792198824411146) (lf 95665833664558) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302198343) (lf 864777994169122846) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 950362886474530852) (lf 6778560549) (lf 6778560549)) (node (lf 70926889394241) (lf 6567806593440074252326) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11208351879) (lf 3162431) (lf 8781695110963702595632) (lf 11208351879)) (node (lf 1071953480082866318) (lf 12214255656) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8781650092566125297862) (lf 1080987063388209192) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1067481769849749676) (lf 6272631650169745866760) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10182836929063844724740) (lf 3285391) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437512784544503578646) (lf 12483264570) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728711) (lf 1080987063388209204) (lf 1728711) (lf 1728711)) (node (lf 132507191877809) (lf 8707628892800135020558) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 352291) (lf 89620398538776) (lf 352291) (lf 352291)) (node (lf 34638576148527) (lf 6863008534118911098904) (lf 34638576148527) (lf 34638576148527)) (node (lf 794719) (lf 1008916276016054344) (lf 794719) (lf 794719)) (node (lf 1153056760913527000) (lf 9445480653445977653284) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 26941055131685) (lf 100066497888310) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485877768) (lf 8855274911780210950174) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927719) (lf 116009617309734) (lf 7449927719) (lf 7449927719)) (node (lf 3318163) (lf 8560136018197622521894) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 9445525692740786323498) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 116561319788628) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443753096) (lf 1080950780309930014) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175145191) (lf 950362887279837232) (lf 16175145191) (lf 16175145191))) (node (node (lf 1138699) (lf 3391821) (lf 1044938474622795836) (lf 1138699)) (node (lf 106114751783085) (lf 123156845821996) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573321) (lf 7527172396562072010796) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735727) (lf 6936741458422261956616) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12282224791) (lf 3473789) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558541550665754) (lf 131955086458956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 1144014369366966326) (lf 14564368537) (lf 14564368537)) (node (lf 16443662515) (lf 8560027921910960783380) (lf 16443662515) (lf 16443662515))) (node (node (lf 1368103) (lf 954870333990141982) (lf 1368103) (lf 1368103)) (node (lf 4362575921) (lf 1143997876692549656) (lf 4362575921) (lf 4362575921)) (node (lf 942183) (lf 950349690455752712) (lf 942183) (lf 942183)) (node (lf 114852675792889672658288700) (lf 6936777502612443775012) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1089541) (lf 3326251) (lf 9445669807928862441514) (lf 1089541)) (node (lf 34637904994319) (lf 102264782405656) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249124497688531386436) (lf 123151745187880) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906726059) (lf 1004417078730031164) (lf 15906726059) (lf 15906726059))) (node (node (lf 1679533) (lf 3408215) (lf 8781695117560772362300) (lf 1679533)) (node (lf 92487031319405306755432466) (lf 12214255668) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728707) (lf 837765196524503086) (lf 1728707) (lf 1728707)) (node (lf 70926084202601) (lf 9445534681248343408648) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1269899) (lf 1335336) (lf 1269899) (lf 1269899)) (node (lf 35738222026797) (lf 139654083887216) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827037) (lf 1144016568390221882) (lf 1827037) (lf 1827037)) (node (lf 134706416615636) (lf 9445525680646158417940) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 22542605918217) (lf 819749701120606252) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 774706005648179230) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1597603) (lf 950349691261059092) (lf 1597603) (lf 1597603)) (node (lf 1153061709118554334) (lf 1153011673150767140) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 1105927) (lf 3424567) (lf 8781496952580097933360) (lf 1105927)) (node (lf 97318524510351) (lf 105563719991326) (lf 97318524510351) (lf 97318524510351)) (node (lf 1695823) (lf 1144019866924613672) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630956) (lf 134154579509310) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 927837191354310794) (lf 3211625) (lf 8707800059272789360708) (lf 927837191354310794)) (node (lf 64325524299813) (lf 116560447045686) (lf 64325524299813) (lf 64325524299813)) (node (lf 729111) (lf 1008906378532012084) (lf 729111) (lf 729111)) (node (lf 111225898279995991999184976) (lf 8707800026287440527368) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 4228112399) (lf 13826023502) (lf 4228112399) (lf 4228112399)) (node (lf 12953559213) (lf 6420241640352802766872) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 1008911877969543232) (lf 6510321749) (lf 6510321749)) (node (lf 17249001705) (lf 9002947938064399990804) (lf 17249001705) (lf 17249001705))) (node (node (lf 90068884532267569981440010) (lf 123156241842228) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15503843527) (lf 1080950779504132126) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 1004417077119418404) (lf 15638241445) (lf 15638241445)) (node (lf 17249067201) (lf 6567833615037838524454) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1122313) (lf 3350935) (lf 9445831940813982957616) (lf 1122313)) (node (lf 26941189365801) (lf 13690830888) (lf 26941189365801) (lf 26941189365801)) (node (lf 8781650092016033906830) (lf 1144046255204073512) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 738665109840494600) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295408787) (lf 3408241) (lf 14295408787) (lf 14295408787)) (node (lf 16577388723) (lf 113262583201856) (lf 16577388723) (lf 16577388723)) (node (lf 2023647) (lf 1144046255204073524) (lf 2023647) (lf 2023647)) (node (lf 141303419347121) (lf 846754799432466446) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1400995) (lf 878301993096364056) (lf 1400995) (lf 1400995)) (node (lf 69823216705583) (lf 8264979098121896673304) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843423) (lf 8855446073854818779212) (lf 1843423) (lf 1843423)) (node (lf 8389615675) (lf 765702100767555620) (lf 8389615675) (lf 8389615675))) (node (node (lf 59926403964965) (lf 1008908582051905594) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614601) (lf 7527136360068471586846) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 950357389318963242) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 1044926379994890278) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 846770192595255338) (lf 1335429)) (node (lf 12684992677) (lf 123158389555296) (lf 12684992677) (lf 12684992677)) (node (lf 7181295691) (lf 837765192095219752) (lf 7181295691) (lf 7181295691)) (node (lf 132506789388489) (lf 1044957720908464176) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1269899) (lf 3408207) (lf 1153024867290300476) (lf 1269899)) (node (lf 105564995961004) (lf 11677368366) (lf 105564995961004) (lf 105564995961004)) (node (lf 132505178579145) (lf 1008900882853265452) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773255855) (lf 8781415865796572561416) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1677893641) (lf 3383707) (lf 1677893641) (lf 1677893641)) (node (lf 138001394393267) (lf 123159127523406) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777865) (lf 8265006138411358617658) (lf 1777865) (lf 1777865)) (node (lf 2007157) (lf 9445480644649884631060) (lf 2007157) (lf 2007157))) (node (node (lf 88859811084653856798556166) (lf 107212987924510) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559217) (lf 837756396002148382) (lf 12953559217) (lf 12953559217)) (node (lf 1925349) (lf 950362884595482632) (lf 1925349) (lf 1925349)) (node (lf 2089087) (lf 9002812838871671652388) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3211569) (lf 9445831937515448074282) (lf 4630683653)) (node (lf 25841409253391) (lf 113259898847256) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871749) (lf 837769590141796392) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 1062965523153518652) (lf 16846250155) (lf 16846250155))) (node (node (lf 9961448981879698046982) (lf 3391835) (lf 9445795918614033694780) (lf 9961448981879698046982)) (node (lf 837769598262853778) (lf 13690830900) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135043605) (lf 864786794288775214) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084202545) (lf 8560136001704948105224) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 12550660251) (lf 13087653934) (lf 12550660251) (lf 12550660251)) (node (lf 68723570860077) (lf 7084261376612771282968) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810587) (lf 9371846814931498893376) (lf 1810587) (lf 1810587)) (node (lf 8523800631) (lf 8707664924895688933396) (lf 8523800631) (lf 8523800631))) (node (node (lf 57727112241161) (lf 94568939749420) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377247941) (lf 6862972508620426952734) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 1153044110086504468) (lf 7852597349) (lf 7852597349)) (node (lf 70927023841393) (lf 9002947946860493013028) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 1062946276330946608) (lf 4764803079)) (node (lf 131403519221903) (lf 116558836432926) (lf 131403519221903) (lf 131403519221903)) (node (lf 100948774286038799349235726) (lf 1144024264971190312) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873069) (lf 1153051261945249900) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 3178861) (lf 9445795929609149972560) (lf 10134659219)) (node (lf 11363716799950764785684) (lf 139650191573046) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 581655) (lf 900825483422728244) (lf 581655) (lf 581655)) (node (lf 111225898279994892218925104) (lf 8781695088973470040072) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 122056462221454) (lf 15033983072) (lf 122056462221454) (lf 122056462221454)) (node (lf 35738356244511) (lf 8264916047727113371672) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369941) (lf 1144019866925105216) (lf 8389369941) (lf 8389369941)) (node (lf 2105589) (lf 6272640672762163413028) (lf 2105589) (lf 2105589))) (node (node (lf 102816082649227) (lf 131954482479156) (lf 102816082649227) (lf 102816082649227)) (node (lf 1646665) (lf 7084369466302363254814) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 1098994318561935396) (lf 16443547845) (lf 16443547845)) (node (lf 17248952545) (lf 8560081975002093977638) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9740205152082650513412) (lf 3522881) (lf 9002857882564526833714) (lf 9740205152082650513412)) (node (lf 62125695688745) (lf 16107044904) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434573) (lf 9371729710346070769708) (lf 62127843434573) (lf 62127843434573)) (node (lf 110621361578709332567834702) (lf 8781388844198808289288) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 954846693886673028) (lf 3391859) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953510041) (lf 12885917760) (lf 12953510041) (lf 12953510041)) (node (lf 2023575) (lf 9371783759039157452854) (lf 2023575) (lf 2023575)) (node (lf 132506789224625) (lf 8707709957593427836942) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 24741763391493) (lf 1008913529116033048) (lf 24741763391493) (lf 24741763391493)) (node (lf 69823216672799) (lf 7822320290746845429784) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843297) (lf 1144026463994871884) (lf 1843297) (lf 1843297)) (node (lf 17114816747) (lf 8781415881189735350308) (lf 17114816747) (lf 17114816747))) (node (node (lf 59927477755949) (lf 1008911880586788928) (lf 59927477755949) (lf 59927477755949)) (node (lf 128107668906181) (lf 8855301933377975222302) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 122606955511850) (lf 16577781927) (lf 16577781927)) (node (lf 3162383) (lf 8560226090190170095654) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 8707709972986590625834) (lf 1335431)) (node (lf 1433647) (lf 139648916504700) (lf 1433647) (lf 1433647)) (node (lf 13893197963) (lf 1008901980485435432) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 1153037514895786032) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 3244369) (lf 8781532987974186729532) (lf 11476787339)) (node (lf 131954281685166) (lf 109962840309806) (lf 131954281685166) (lf 131954281685166)) (node (lf 1008921229322191048) (lf 1144009971319865390) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9372026984762365821102) (lf 7674638242969750470664) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10268876937) (lf 3506559) (lf 10268876937) (lf 10268876937)) (node (lf 138001260109995) (lf 123159530176596) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007709) (lf 900822188377571386) (lf 1007709) (lf 1007709)) (node (lf 68727329300565) (lf 8707628896098669903892) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 127005875364007) (lf 10939170856) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 86869740421150) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1004417075240370184) (lf 1925351) (lf 1925351)) (node (lf 115457138711704186634616894) (lf 7674692301558441803812) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11074084997) (lf 3195187) (lf 8707664940288851722288) (lf 11074084997)) (node (lf 61026049810447) (lf 10201563160) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027432133) (lf 1008906378532012072) (lf 14027432133) (lf 14027432133)) (node (lf 68727060930667) (lf 1153024867290472508) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 113811198697611) (lf 3473761) (lf 1044942872669356094) (lf 113811198697611)) (node (lf 8929061901273685835922) (lf 16107044916) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470204565) (lf 954858786836348974) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695729) (lf 9445579717244617195528) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12684845205) (lf 13087719478) (lf 12684845205) (lf 12684845205)) (node (lf 68723570810925) (lf 83566373699608) (lf 68723570810925) (lf 68723570810925)) (node (lf 1728715) (lf 9371864829330008408128) (lf 1728715) (lf 1728715)) (node (lf 2023655) (lf 7231970434992514236436) (lf 2023655) (lf 2023655))) (node (node (lf 57727649128457) (lf 864786796906020910) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412634141899923931268) (lf 783713204902936606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 950356289404665892) (lf 7315693637) (lf 7315693637)) (node (lf 70927023743041) (lf 9003074047650059616292) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 8707800048277673082928) (lf 10134560903)) (node (lf 131403384938639) (lf 139648580960286) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967751) (lf 1080977167783411752) (lf 131405666967751) (lf 131405666967751)) (node (lf 1080994218402152652) (lf 7674512142180183867400) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 113262180548666) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827033) (lf 1144019866924613684) (lf 1827033) (lf 1827033)) (node (lf 132507192074449) (lf 8707601871202370748430) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6510092319) (lf 1597564) (lf 6510092319) (lf 6510092319)) (node (lf 69823350956087) (lf 954846689523826712) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843421) (lf 8855355999663247949896) (lf 1843421) (lf 1843421)) (node (lf 17248887001) (lf 7674593222366639472676) (lf 17248887001) (lf 17248887001))) (node (node (lf 8633859947400709554314) (lf 837769597188259894) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 9371765731446508404766) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 950352991003951142) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 801731997298212902) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110511187370119) (lf 3227973) (lf 1153019369732161586) (lf 110511187370119)) (node (lf 62126769446957) (lf 11543150636) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 1080958476085526572) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332299202606) (lf 6494001586253917896712) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3691241495) (lf 3252619) (lf 3691241495) (lf 3691241495)) (node (lf 12886392984) (lf 116561655005256) (lf 12886392984) (lf 12886392984)) (node (lf 5973385289) (lf 864791192335286326) (lf 5973385289) (lf 5973385289)) (node (lf 8892402629997261095088) (lf 8781713106670514438158) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88255274378863047984037892) (lf 1144021517937393688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96114251527134608856825886) (lf 8265060162915189489688) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1013431976714764496) (lf 9371954912317672259668) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1144052310303654074) (lf 6936768495413189017636) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 11879686315) (lf 105564056027200) (lf 11879686315) (lf 11879686315)) (node (lf 119311039013001) (lf 8855355976573503766558) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129454227529) (lf 1044951123436044330) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277077) (lf 6567833617236861780010) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 8707655929791062081578) (lf 155653)) (node (lf 130304812884139) (lf 1008918479804039244) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560226109437932765320) (lf 8855446048566051340318) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282128667113555558440) (lf 1098994318964588586) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 900803497552822404) (lf 3424585) (lf 9445831941913494585394) (lf 900803497552822404)) (node (lf 11216124835161333678124) (lf 112161729380396) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 114912858317001) (lf 819749698503360556) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192058063) (lf 8781397851398063046664) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671546515) (lf 3391869) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115755) (lf 113263388508236) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272277) (lf 9371900852629469298742) (lf 15101272277) (lf 15101272277)) (node (lf 7852679219) (lf 6936714443421567451156) (lf 7852679219) (lf 7852679219))) (node (node (lf 1026915284114751620) (lf 837759151492251678) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592305) (lf 9371954879332323426328) (lf 4362592305) (lf 4362592305)) (node (lf 876645) (lf 1144037459111149664) (lf 876645) (lf 876645)) (node (lf 68727329366077) (lf 8781442902787499622436) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1335443) (lf 3244331) (lf 1153014971685650474) (lf 1335443)) (node (lf 34637904994343) (lf 95667712540696) (lf 34637904994343) (lf 34637904994343)) (node (lf 59929625468997) (lf 102258474123304) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040960235) (lf 950367286131720252) (lf 16040960235) (lf 16040960235))) (node (node (lf 1679499) (lf 3490133) (lf 9002947960054632546364) (lf 1679499)) (node (lf 92484965266054652776169490) (lf 131953073193006) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728595) (lf 9371765740242601426990) (lf 1728595) (lf 1728595)) (node (lf 70926084202605) (lf 9445525674049088651272) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 3959676955) (lf 13087473688) (lf 3959676955) (lf 3959676955)) (node (lf 1126002723126591642) (lf 15033401440) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 614427) (lf 9371954898024021098554) (lf 614427) (lf 614427)) (node (lf 13724936101521842143284) (lf 7674638249566820237332) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1035927981061849222) (lf 13087244328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412161093) (lf 7379472335485979164702) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 1004406080526581774) (lf 1925283) (lf 1925283)) (node (lf 141304358985967) (lf 9445579732637779984420) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11074183301) (lf 3506485) (lf 7674692308155511570480) (lf 11074183301)) (node (lf 91277957943850287122169894) (lf 10603626526) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15906480325) (lf 1008911876090232872) (lf 15906480325) (lf 15906480325)) (node (lf 62129722466349) (lf 127557509644350) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206178758790) (lf 3228003) (lf 1153051255569743934) (lf 783713206178758790)) (node (lf 64324987412517) (lf 109963377180726) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 9372026949020989390894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926084153393) (lf 1152996279987978248) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 120958896783508) (lf 13423370312) (lf 120958896783508) (lf 120958896783508)) (node (lf 106115557187757) (lf 1080947480969150488) (lf 106115557187757) (lf 106115557187757)) (node (lf 2056347) (lf 954868682440998976) (lf 2056347) (lf 2056347)) (node (lf 17114783927) (lf 1071938082557116436) (lf 17114783927) (lf 17114783927))) (node (node (lf 90068884532267570048622626) (lf 107214061666350) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13893181639) (lf 918821190502875166) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 1004406082002976804) (lf 15906709733) (lf 15906709733)) (node (lf 70926084087873) (lf 6936741474914936373286) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13355835527) (lf 3211583) (lf 8781713125362212110384) (lf 13355835527)) (node (lf 1071953480082833550) (lf 12482723880) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8191291231262545068174) (lf 123153624596520) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994217999302828) (lf 6493992579054663139336) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10182981059645083369476) (lf 3309935) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11437512784544503480342) (lf 139650460008506) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023635) (lf 123153624596532) (lf 2023635) (lf 2023635)) (node (lf 132507057856721) (lf 6936768483318561112078) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 417827) (lf 107212584583192) (lf 417827) (lf 417827)) (node (lf 34638576148511) (lf 7822239225953552613400) (lf 34638576148511) (lf 34638576148511)) (node (lf 778319) (lf 9371954905720602493000) (lf 778319) (lf 778319)) (node (lf 2056315) (lf 6494019616045590200356) (lf 2056315) (lf 2056315))) (node (node (lf 33538393350187) (lf 107214598537270) (lf 33538393350187) (lf 33538393350187)) (node (lf 128106595147973) (lf 837756400431480862) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 1044957720237375526) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 8707709970787567370278) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 6936777505910978658346) (lf 1106053)) (node (lf 12685025453) (lf 1080987066810892384) (lf 12685025453) (lf 12685025453)) (node (lf 1663051) (lf 9372026940224896368670) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 846773493344731184) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2885804043) (lf 3457357) (lf 1062952873400713276) (lf 2885804043)) (node (lf 132503030849709) (lf 131952938975276) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595529) (lf 8265060173910305767468) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191861423) (lf 765686707604766728) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 12282159239) (lf 3506557) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 13691224140) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272265) (lf 7379562422871689527354) (lf 15101272265) (lf 15101272265)) (node (lf 16577880243) (lf 8707601874500905631764) (lf 16577880243) (lf 16577880243))) (node (node (lf 30239724216359) (lf 1008913529518686238) (lf 30239724216359) (lf 30239724216359)) (node (lf 8657575997) (lf 783713199668396062) (lf 8657575997) (lf 8657575997)) (node (lf 942187) (lf 1004392885984198664) (lf 942187) (lf 942187)) (node (lf 114852675792889672121417788) (lf 801730897786585124) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2483101701) (lf 3457325) (lf 8781713122063677227050) (lf 2483101701)) (node (lf 61027123601455) (lf 105563317338136) (lf 61027123601455) (lf 61027123601455)) (node (lf 12249124504285802504266) (lf 131948911951912) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846282987) (lf 1044951124644003900) (lf 16846282987) (lf 16846282987))) (node (node (lf 112161729888388) (lf 3424599) (lf 9445777904215524180028) (lf 112161729888388)) (node (lf 133603213631667) (lf 12482723892) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990867) (lf 9371783754641110941742) (lf 1990867) (lf 1990867)) (node (lf 62129856913489) (lf 846751500897583112) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1532059) (lf 1597480) (lf 1532059) (lf 1532059)) (node (lf 68723839311931) (lf 17046683772) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810643) (lf 8265042170506912530496) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 6936777493816350752788) (lf 2023543) (lf 2023543))) (node (node (lf 57727112241189) (lf 878301994438541356) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 9371720695450234617886) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 1004392886789505044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153061708850118878) (lf 9445615761434799013924) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1006706695) (lf 3473719) (lf 9002857881465015205936) (lf 1006706695)) (node (lf 131403519221931) (lf 109961766567966) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535523106831) (lf 918844280247222312) (lf 44535523106831) (lf 44535523106831)) (node (lf 110016382146554406048989228) (lf 140751649374270) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 927837191354310790) (lf 3228009) (lf 8707908152260916215888) (lf 927837191354310790)) (node (lf 64325524299797) (lf 123157516910646) (lf 64325524299797) (lf 64325524299797)) (node (lf 974931) (lf 864793387331960884) (lf 974931) (lf 974931)) (node (lf 111225898279995991999184944) (lf 8781587002582412951560) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 86441664369572064459407374) (lf 14228414548) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105565801365676) (lf 774702702281457688) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510321741) (lf 9371954901322555981888) (lf 6510321741) (lf 6510321741)) (node (lf 2105591) (lf 9003074038853966594068) (lf 2105591) (lf 2105591))) (node (node (lf 102816082665643) (lf 123151745310772) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893165191) (lf 86869740519454) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 1044957720103157796) (lf 16443613413) (lf 16443613413)) (node (lf 141304358904033) (lf 6936768496512700645414) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 40134926082057) (lf 3375425) (lf 846774590641766450) (lf 40134926082057)) (node (lf 35737416622125) (lf 13825065000) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 139646433460264) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 7674584199774221926408) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10268876933) (lf 3441009) (lf 10268876933) (lf 10268876933)) (node (lf 12282290327) (lf 116561118134336) (lf 12282290327) (lf 12282290327)) (node (lf 1826967) (lf 139646433460276) (lf 1826967) (lf 1826967)) (node (lf 132507057660081) (lf 7231970431693979353102) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1466531) (lf 900827138058944536) (lf 1466531) (lf 1466531)) (node (lf 69823216705567) (lf 8855274908481676066840) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827023) (lf 1008918475039309900) (lf 1827023) (lf 1827023)) (node (lf 8523833459) (lf 7674611236765148987428) (lf 8523833459) (lf 8523833459))) (node (node (lf 59927477723179) (lf 102265521143866) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595147913) (lf 7600923336363444011038) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 950362886877184042) (lf 15638257863) (lf 15638257863)) (node (lf 3227913) (lf 1071947978161766438) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 7231970447087142141994) (lf 1597573)) (node (lf 15906218149) (lf 1144037463741677664) (lf 15906218149) (lf 15906218149)) (node (lf 13893214411) (lf 864786790262095912) (lf 13893214411) (lf 13893214411)) (node (lf 15638241481) (lf 1062965522348212272) (lf 15638241481) (lf 15638241481))) (node (node (lf 1400971) (lf 3440975) (lf 7674728343549600366652) (lf 1400971)) (node (lf 1080969475564880044) (lf 100067235512366) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132506252353741) (lf 1080958476891324460) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017742) (lf 9002776794681489833992) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330573011789929414664) (lf 3408255) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103916399583387) (lf 131955220676686) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564270233) (lf 8855301948771138011194) (lf 14564270233) (lf 14564270233)) (node (lf 68727329415253) (lf 6494019607249497178132) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88859811120682653817520134) (lf 1144003926154002462) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17248559293) (lf 864777994169024542) (lf 17248559293) (lf 17248559293)) (node (lf 1990885) (lf 1004406080123928584) (lf 1990885) (lf 1990885)) (node (lf 70927023825007) (lf 9445534696641506197540) (lf 70927023825007) (lf 70927023825007)))) (node (node (node (lf 4630814725) (lf 3244337) (lf 6936777509209513541680) (lf 4630814725)) (node (lf 61026049810471) (lf 116558433779736) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980293) (lf 864791188308672552) (lf 13758980293) (lf 13758980293)) (node (lf 15772246187) (lf 1062952873400983612) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961593105863866925062) (lf 3318163) (lf 9445804925813288452156) (lf 9961593105863866925062)) (node (lf 1089973376620322978) (lf 13825065012) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762974726248130400632900) (lf 9371810776238875213870) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856716849) (lf 8707709954294892953608) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12550627475) (lf 1335348) (lf 12550627475) (lf 12550627475)) (node (lf 35738221977645) (lf 8264852997332330070040) (lf 35738221977645) (lf 35738221977645)) (node (lf 1827019) (lf 8265060184905422045248) (lf 1827019) (lf 1827019)) (node (lf 7986798647) (lf 9002812830075578630164) (lf 7986798647) (lf 7986798647))) (node (node (lf 26940786647049) (lf 95668450787374) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747289221) (lf 7084333437505344225310) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 1004393987374891044) (lf 7047258181) (lf 7047258181)) (node (lf 70927023841377) (lf 8707908128071660404772) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 1071953475719905328) (lf 2617368583)) (node (lf 96218744414351) (lf 123155906297886) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465358) (lf 1008918473160097832) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823949) (lf 6936615357632695353352) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013707411) (lf 3195245) (lf 8781713156148537688168) (lf 12013707411)) (node (lf 11363716799950764670996) (lf 105565599039546) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 974871) (lf 918839882200645684) (lf 974871) (lf 974871)) (node (lf 132507192107241) (lf 9445831918823750402056) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 999886538786652302) (lf 16107462768) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823350956091) (lf 774702707113295896) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369933) (lf 7600977402648716738632) (lf 8389369933) (lf 8389369933)) (node (lf 16443580633) (lf 6494001601647080685604) (lf 16443580633) (lf 16443580633))) (node (node (lf 129205167055019) (lf 10939760692) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535120453701) (lf 8264961087021922041886) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 1099000915631702052) (lf 16443547813) (lf 16443547813)) (node (lf 17248952513) (lf 8707655927592038826022) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 79791760605869319544422404) (lf 3547567) (lf 9445579740334361378866) (lf 79791760605869319544422404)) (node (lf 62126769446959) (lf 1015848) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412361) (lf 819749693805723692) (lf 53331750412361) (lf 53331750412361)) (node (lf 110621361578709332567834670) (lf 9002749773083725561864) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1237015) (lf 3228021) (lf 1237015) (lf 1237015)) (node (lf 1581239) (lf 139650862661696) (lf 1581239) (lf 1581239)) (node (lf 9076798002143725928598) (lf 7379562420672666271798) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303419117745) (lf 8781496933888400261134) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 55528894308389) (lf 1080971123154092056) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216607263) (lf 8265042148516679974936) (lf 69823216607263) (lf 69823216607263)) (node (lf 8657838161) (lf 9371954909019137376334) (lf 8657838161) (lf 8657838161)) (node (lf 17114816699) (lf 9002776810074652622884) (lf 17114816699) (lf 17114816699))) (node (node (lf 59927477723173) (lf 1008913531800387648) (lf 59927477723173) (lf 59927477723173)) (node (lf 119310502109321) (lf 864777998195752990) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 950367284923760682) (lf 15503777959) (lf 15503777959)) (node (lf 3211535) (lf 8781695105466144456742) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 8781496949281563050026) (lf 1597575)) (node (lf 26941189349415) (lf 139651063988348) (lf 26941189349415) (lf 26941189349415)) (node (lf 8634004080183119200394) (lf 1080959575597105192) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 116010422616114) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 3342673) (lf 9445615774628938547260) (lf 13624270987)) (node (lf 131954281685164) (lf 112161863598126) (lf 131954281685164) (lf 131954281685164)) (node (lf 1080978823360118984) (lf 6863008546213539004462) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9372026984762097385646) (lf 8560081958509419560968) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14563877013) (lf 3539327) (lf 14563877013) (lf 14563877013)) (node (lf 846779546229620890) (lf 131955623329876) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 761883) (lf 927843786141843514) (lf 761883) (lf 761883)) (node (lf 68727329169461) (lf 9002776801278559600660) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 127005338427527) (lf 100066497314856) (lf 127005338427527) (lf 127005338427527)) (node (lf 1614019) (lf 1144001175226744862) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1044957718224109576) (lf 1990887) (lf 1990887)) (node (lf 115457138711704186097745982) (lf 8560136017098110894116) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13221568645) (lf 3227955) (lf 9002812845468741419056) (lf 13221568645)) (node (lf 34637770711055) (lf 139648178307096) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832771277) (lf 100063880069160) (lf 14832771277) (lf 14832771277)) (node (lf 68726792478765) (lf 1153037515701092412) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96217938911367) (lf 3490145) (lf 1071964470836232254) (lf 96217938911367)) (node (lf 33538661834789) (lf 1015860) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002018649834406084) (lf 8855446057362144362542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926084186193) (lf 882780298319216648) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1548443) (lf 12483584058) (lf 1548443) (lf 1548443)) (node (lf 11658630518499585720364) (lf 819738698689347608) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 2056403) (lf 8855365002464456196160) (lf 2056403) (lf 2056403)) (node (lf 2023607) (lf 7674692292762348781588) (lf 2023607) (lf 2023607))) (node (node (lf 10920688686960707141640) (lf 1008901984982138926) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8412670170696942895236) (lf 9371729702649489375262) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 1004399484933111844) (lf 7315693605) (lf 7315693605)) (node (lf 70927023611969) (lf 9445795905419894161444) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 8781587024572645507120) (lf 11208302727)) (node (lf 792729753094504590) (lf 11543085096) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 114912858267791) (lf 113258019799080) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080994218402152620) (lf 9002677715489687502856) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1220629) (lf 3162479) (lf 1220629) (lf 1220629)) (node (lf 65425170161703) (lf 116560715481146) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777863) (lf 112158508154932) (lf 1777863) (lf 1777863)) (node (lf 132507192074417) (lf 6936723447322287325198) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6510092313) (lf 17046986878) (lf 6510092313) (lf 6510092313)) (node (lf 35738356146207) (lf 1008889885857579032) (lf 35738356146207) (lf 35738356146207)) (node (lf 14832804045) (lf 918844283468480584) (lf 14832804045) (lf 14832804045)) (node (lf 2105577) (lf 8560036937906308562980) (lf 2105577) (lf 2105577))) (node (node (lf 8633913990596238000266) (lf 864791194952532022) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48933166948361) (lf 7084387480700872769566) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449944167) (lf 1004399485067329574) (lf 7449944167) (lf 7449944167)) (node (lf 3227907) (lf 846767993571999782) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110511187370117) (lf 3260741) (lf 9002947954557074407474) (lf 110511187370117)) (node (lf 62126769446953) (lf 100067101294636) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843418185) (lf 94566321913900) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 6936723444023752441864) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268893331) (lf 3449251) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 123158724870216) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 9371810780636921724982) (lf 5973385241) (lf 5973385241)) (node (lf 9445818464107209818288) (lf 9445795893325266255886) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 88255274414891845003001860) (lf 107212987236382) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 8855355973274968883224) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 1080980467123880020) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70926889607277) (lf 792723698531827748) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 130304007577771) (lf 107215269625920) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035209) (lf 918821193724297246) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129453998121) (lf 1062965521945559082) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293461) (lf 6936768498711723900970) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 8781442906086034505770) (lf 90119)) (node (lf 15906218155) (lf 1008922871206674499) (lf 15906218155) (lf 15906218155)) (node (lf 8560262138234951729288) (lf 1008893186271871006) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960348811304) (lf 1153037514493132842) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 109961364447366) (lf 3490121) (lf 882808885621538876) (lf 109961364447366)) (node (lf 11216124835161333678120) (lf 113261241024556) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 123709085573325) (lf 8264979109117012951084) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058031) (lf 9445480638052814864392) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12282159251) (lf 3416479) (lf 12282159251) (lf 12282159251)) (node (lf 94902964506261946789871642) (lf 116561923440716) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564368585) (lf 1008906380411404342) (lf 14564368585) (lf 14564368585)) (node (lf 111830139851395719213236274) (lf 738671706910261268) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 125355399856260) (lf 864780749256523806) (lf 125355399856260) (lf 125355399856260)) (node (lf 70922862583857) (lf 1080947481775046680) (lf 70922862583857) (lf 70922862583857)) (node (lf 942181) (lf 1144046255204171888) (lf 942181) (lf 942181)) (node (lf 114852675792889672658419804) (lf 9002803831672416895012) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1597587) (lf 3260715) (lf 8707800044979138199594) (lf 1597587)) (node (lf 26941189316623) (lf 10200973336) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 109955995041832) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 1004410481660166204) (lf 16846266603) (lf 16846266603))) (node (node (lf 1417349) (lf 3539285) (lf 9445669817824467091516) (lf 1417349)) (node (lf 92487031319406406334308386) (lf 11677958190) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 696403) (lf 7084387489496965791790) (lf 696403) (lf 696403)) (node (lf 62129856946257) (lf 6936777487219280986120) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1302683) (lf 10940039198) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 139653010145376) (lf 1548349) (lf 1548349)) (node (lf 1007643) (lf 1080966173472718906) (lf 1007643) (lf 1007643)) (node (lf 16443662549) (lf 8707655917696434176020) (lf 16443662549) (lf 16443662549))) (node (node (lf 8486322024707295297670) (lf 94568939159596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 7822194193255813709854) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 122605076463630) (lf 1990851) (lf 1990851)) (node (lf 9445881521099734106334) (lf 1062939679261179940) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13221666949) (lf 3522869) (lf 8560136023695180660784) (lf 13221666949)) (node (lf 91277957943850287122137102) (lf 100066161770526) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906611405) (lf 1080969471201902632) (lf 15906611405) (lf 15906611405)) (node (lf 68726792233005) (lf 129756532932670) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927828394254614662) (lf 3309923) (lf 1153052355081388094) (lf 927828394254614662)) (node (lf 64324987412501) (lf 112162400469046) (lf 64324987412501) (lf 64324987412501)) (node (lf 729159) (lf 1144009971320455214) (lf 729159) (lf 729159)) (node (lf 62129454063665) (lf 7674728314962298044424) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302559) (lf 13691543628) (lf 1302559) (lf 1302559)) (node (lf 12953559227) (lf 83571205537816) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956932425629850) (lf 9371900858127027437632) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249001717) (lf 1098959680723992596) (lf 17249001717) (lf 17249001717))) (node (node (lf 90068884478223274941366282) (lf 100066497314868) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503794375) (lf 927828389891833886) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 116009483092004) (lf 16443580645) (lf 16443580645)) (node (lf 17249067249) (lf 765703200279183398) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 11208417415) (lf 3244351) (lf 9003074054247129382960) (lf 11208417415)) (node (lf 1071952929991475342) (lf 12885426216) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781650092566125297806) (lf 1144037459110920232) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 6567779555349635563528) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645284720644) (lf 3342703) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12282388647) (lf 109964048269376) (lf 12282388647) (lf 12282388647)) (node (lf 1728663) (lf 1144037459110920244) (lf 1728663) (lf 1728663)) (node (lf 132507057856689) (lf 792711603903922190) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1351843) (lf 89620398637080) (lf 1351843) (lf 1351843)) (node (lf 69823216705591) (lf 8264961083723387158552) (lf 69823216705591) (lf 69823216705591)) (node (lf 1040479) (lf 1144024264971616328) (lf 1040479) (lf 1040479)) (node (lf 8523849851) (lf 6567806592340562624548) (lf 8523849851) (lf 8523849851))) (node (node (lf 59926672416811) (lf 1144014371850010678) (lf 59926672416811) (lf 59926672416811)) (node (lf 110514274869385) (lf 9371783745845017919518) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 950356289807319082) (lf 6912794663) (lf 6912794663)) (node (lf 3514795) (lf 8781496947082539794470) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 801734196321468458) (lf 1138821)) (node (lf 130304812916909) (lf 1080987068958376032) (lf 130304812916909) (lf 130304812916909)) (node (lf 5302231115) (lf 1144001175227432990) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 1004406082808283184) (lf 15638257865) (lf 15638257865))) (node (node (lf 2885902347) (lf 3490125) (lf 1071960072789671996) (lf 2885902347)) (node (lf 132504104607919) (lf 11543740460) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353743) (lf 8265096202707324796972) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485231) (lf 7674611221371986198536) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6715326495144419672198) (lf 3539325) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103916399648939) (lf 139651667968076) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843417) (lf 7527136375461634375738) (lf 1843417) (lf 1843417)) (node (lf 16846315699) (lf 9002749779680795328532) (lf 16846315699) (lf 16846315699))) (node (node (lf 88858040197222780681601030) (lf 1080971123556745246) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8657575985) (lf 86864908582942) (lf 8657575985) (lf 8657575985)) (node (lf 106994141370981130044981282) (lf 950352988990685192) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852565098911132447113276) (lf 7674647265562168016932) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 9003074050948594499626) (lf 4630585349)) (node (lf 61026184060943) (lf 109961363914776) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124504285802504260) (lf 8321925160) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040943819) (lf 1044957721713770556) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3490135) (lf 8781713131959281877052) (lf 1171471)) (node (lf 133602945163411) (lf 12885426228) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728659) (lf 8265006131814288850990) (lf 1728659) (lf 1728659)) (node (lf 62129856913457) (lf 7231970428395444469768) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671579283) (lf 11544059948) (lf 10671579283) (lf 10671579283)) (node (lf 33539064504365) (lf 6346391613663047041048) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810635) (lf 8855337980866691924032) (lf 1810635) (lf 1810635)) (node (lf 8523800691) (lf 801722101693562900) (lf 8523800691) (lf 8523800691))) (node (node (lf 26940786663433) (lf 837764099630121004) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907840344261) (lf 783713200071098398) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 950352989795991572) (lf 1876069) (lf 1876069)) (node (lf 1148555360443678942) (lf 8560226089090658467876) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1543577607) (lf 3506487) (lf 9445579739234849751088) (lf 1543577607)) (node (lf 97318524477583) (lf 112160789856286) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028331806735) (lf 1008916274136809512) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824868412175078228012) (lf 140752454680638) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1204243) (lf 3309929) (lf 8781695128555888640080) (lf 1204243)) (node (lf 64324987297813) (lf 131953610063926) (lf 64324987297813) (lf 64324987297813)) (node (lf 778263) (lf 1008908577555300404) (lf 778263) (lf 778263)) (node (lf 111225898279995991998988336) (lf 9002947931467330224136) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 122056462254230) (lf 14228676692) (lf 122056462254230) (lf 122056462254230)) (node (lf 35738356244535) (lf 6715389545532692463640) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389402717) (lf 1080969472007602240) (lf 8389402717) (lf 8389402717)) (node (lf 2023657) (lf 9445795896623801139220) (lf 2023657) (lf 2023657))) (node (node (lf 102815948431499) (lf 123158389325876) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503777927) (lf 1144001175226843166) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 1062965521542905892) (lf 15906676933) (lf 15906676933)) (node (lf 141304358904001) (lf 792724798043455526) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 9740061028098481635332) (lf 3408193) (lf 7674692309255023198258) (lf 9740061028098481635332)) (node (lf 62125695688749) (lf 14227767336) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523156041) (lf 783720896652492844) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438324303) (lf 8560027915313891016712) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14295441557) (lf 3457393) (lf 14295441557) (lf 14295441557)) (node (lf 16577388711) (lf 123158187999296) (lf 16577388711) (lf 16577388711)) (node (lf 2023623) (lf 7084387493895012302902) (lf 2023623) (lf 2023623)) (node (lf 141303419314385) (lf 7674692289463813898254) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1351717) (lf 918841536568459288) (lf 1351717) (lf 1351717)) (node (lf 34638307647519) (lf 837753101896597528) (lf 34638307647519) (lf 34638307647519)) (node (lf 2089183) (lf 9371954907919625748556) (lf 2089183) (lf 2089183)) (node (lf 8523833403) (lf 8560054952304818077732) (lf 8523833403) (lf 8523833403))) (node (node (lf 33538393350181) (lf 1144016570873266234) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035269) (lf 7822284265248361283614) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 1004406082405629994) (lf 15638257831) (lf 15638257831)) (node (lf 3293449) (lf 1098969576328642598) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 7674692304856976687146) (lf 1138823)) (node (lf 15906349229) (lf 131952335093872) (lf 15906349229) (lf 15906349229)) (node (lf 15772262603) (lf 918829986595848232) (lf 15772262603) (lf 15772262603)) (node (lf 16175145161) (lf 1062972119417978928) (lf 16175145161) (lf 16175145161))) (node (node (lf 1663115) (lf 3457359) (lf 8560172059089269456956) (lf 1663115)) (node (lf 131953275027628) (lf 102266258800686) (lf 131953275027628) (lf 131953275027628)) (node (lf 132506252353737) (lf 819750793317351470) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762366017710) (lf 6936768480020026228744) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268893333) (lf 3441023) (lf 10268893333) (lf 10268893333)) (node (lf 138001394393259) (lf 13825441870) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777817) (lf 864793391358541882) (lf 1777817) (lf 1777817)) (node (lf 68727329415221) (lf 6567806583544469602324) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88859811120685952352403462) (lf 1144021518340046878) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17248559281) (lf 954849988058611742) (lf 17248559281) (lf 17248559281)) (node (lf 1876163) (lf 116007604043784) (lf 1876163) (lf 1876163)) (node (lf 70927023726655) (lf 846766894060372004) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1122437) (lf 3326257) (lf 801737494856351792) (lf 1122437)) (node (lf 34637770743823) (lf 123155503644696) (lf 34637770743823) (lf 34637770743823)) (node (lf 15906480331) (lf 918834384642424872) (lf 15906480331) (lf 15906480331)) (node (lf 9224444023324234301610) (lf 1062972120223285308) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911371) (lf 3375457) (lf 9445831947411052724284) (lf 96217938911371)) (node (lf 1089971177395601554) (lf 14227767348) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632852) (lf 8265060175009817395246) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926084186217) (lf 8781496930589865377800) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12550627467) (lf 1597492) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311925) (lf 8855148807692109463576) (lf 68723839311925) (lf 68723839311925)) (node (lf 2056415) (lf 8855355995265201438784) (lf 2056415) (lf 2056415)) (node (lf 2023667) (lf 9445534687845413175316) (lf 2023667) (lf 2023667))) (node (node (lf 57727649128485) (lf 819750800632234030) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172896167502018) (lf 8264925058224903012382) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 950352990869733412) (lf 7047258149) (lf 7047258149)) (node (lf 70927023841345) (lf 8781695104366632828964) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4765048839) (lf 3440955) (lf 1153018270220533808) (lf 4765048839)) (node (lf 131403384971431) (lf 131951999451166) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929432590) (lf 1080976068271767592) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823917) (lf 7674485120582419595272) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013723795) (lf 3244397) (lf 9445831973799331790956) (lf 12013723795)) (node (lf 1499191) (lf 109963645616186) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 1080969471201902644) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507192107217) (lf 6272631653468280750094) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 4362330137) (lf 16107724912) (lf 4362330137) (lf 4362330137)) (node (lf 35738356211759) (lf 819738698689445912) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305045) (lf 7822338331533634011208) (lf 15101305045) (lf 15101305045)) (node (lf 2007273) (lf 6936723459416915230756) (lf 2007273) (lf 2007273))) (node (node (lf 6862972516324592599178) (lf 13087244340) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 40136939708425) (lf 8855256897381701435422) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 1153037514090479652) (lf 15369543845) (lf 15369543845)) (node (lf 17248821441) (lf 9445525690541763067942) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9740205152083657170950) (lf 3178821) (lf 1062947375842574386) (lf 9740205152083657170950)) (node (lf 35737416605737) (lf 17046683688) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843434569) (lf 918828887084269612) (lf 62127843434569) (lf 62127843434569)) (node (lf 110620845065368920025317422) (lf 9445471630853560107016) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2080579607) (lf 3277173) (lf 2080579607) (lf 2080579607)) (node (lf 1499289) (lf 112163608428616) (lf 1499289) (lf 1499289)) (node (lf 1777753) (lf 7527136373262611120182) (lf 1777753) (lf 1777753)) (node (lf 9445818464107210014928) (lf 9445579720543152078862) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 88253503491431971867082756) (lf 107212585271320) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 96111964126363120197550110) (lf 900803496679899160) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 106390194929471084095537232) (lf 1144027563506499662) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 16846315707) (lf 9445498667844487168036) (lf 16846315707) (lf 16846315707))) (node (node (lf 11068532865974057410602) (lf 1080969474624847936) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 128106595131529) (lf 9371810767442782191646) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 950373881993625642) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244303) (lf 8781713119864653971494) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204363) (lf 3457321) (lf 9445579735936314867754) (lf 1204363)) (node (lf 34637904994347) (lf 86871619387416) (lf 34637904994347) (lf 34637904994347)) (node (lf 1679437) (lf 95665833492520) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 1153044112099770418) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3391829) (lf 8560226102284798001212) (lf 11476885643)) (node (lf 1466419) (lf 113261375242286) (lf 1466419) (lf 1466419)) (node (lf 1080987069898670284) (lf 7084369475098456277038) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9372022478413690945710) (lf 8707655911099364409352) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14563877001) (lf 10200834072) (lf 14563877001) (lf 14563877001)) (node (lf 1126003273486450858) (lf 14228095060) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 680011) (lf 8855392020763685584954) (lf 680011) (lf 680011)) (node (lf 13724936101522781798452) (lf 9445498659048394145812) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 819750800901554310) (lf 102265520603176) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630403) (lf 6420241643651337650206) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 950349690858405902) (lf 1892547) (lf 1892547)) (node (lf 115457138711701987074490430) (lf 8707709969688055742500) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1220741) (lf 3277107) (lf 9445534703238575964208) (lf 1220741)) (node (lf 61027123585063) (lf 10603528222) (lf 61027123585063) (lf 61027123585063)) (node (lf 15906513101) (lf 1144014369366392872) (lf 15906513101) (lf 15906513101)) (node (lf 59930564993069) (lf 1153024867290570812) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 113810124955783) (lf 3514795) (lf 1044949469739221054) (lf 113810124955783)) (node (lf 33538661834773) (lf 17046683700) (lf 33538661834773) (lf 33538661834773)) (node (lf 8117540287063797563540) (lf 1008901982364893230) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 70926084186161) (lf 936823494652968968) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1548437) (lf 13087752250) (lf 1548437) (lf 1548437)) (node (lf 95509714830349899919687724) (lf 918817891967893528) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1728667) (lf 9371873836529263165504) (lf 1728667) (lf 1728667)) (node (lf 17114783987) (lf 8707709960891962720276) (lf 17114783987) (lf 17114783987))) (node (node (lf 1400875) (lf 95665833492515) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 819741997224329246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 950357388916310052) (lf 7852564549) (lf 7852564549)) (node (lf 70926889525345) (lf 9445831934216913190948) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13355786375) (lf 3178813) (lf 9002947953457562779696) (lf 13355786375)) (node (lf 1071953480082866342) (lf 11677319208) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 131405666967695) (lf 1008922871206674472) (lf 131405666967695) (lf 131405666967695)) (node (lf 8855504637150434525356) (lf 9445399573259522048008) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46732801122323) (lf 3211631) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437260579116744491030) (lf 123157785346106) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2023641) (lf 1008922871206674484) (lf 2023641) (lf 2023641)) (node (lf 141303419363537) (lf 8707610878401625505806) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 303139) (lf 17047249022) (lf 303139) (lf 303139)) (node (lf 69823350956079) (lf 1080947480969248792) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810645) (lf 9371864833728054919240) (lf 1810645) (lf 1810645)) (node (lf 2105561) (lf 8707610890496253411364) (lf 2105561) (lf 2105561))) (node (node (lf 8633913991695749628042) (lf 1008906383028650038) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57729259970569) (lf 7527109338470707314718) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 950362886608748582) (lf 7986815079) (lf 7986815079)) (node (lf 3252619) (lf 7231970444888118886438) (lf 3252619) (lf 3252619)))) (node (node (node (lf 83572078723204) (lf 3293509) (lf 9445669812326908952626) (lf 83572078723204)) (node (lf 11215908654132681343016) (lf 102266124582956) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 62128917192781) (lf 6863008545114027376684) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 747672309095251976) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671562903) (lf 3187075) (lf 10671562903) (lf 10671562903)) (node (lf 34638710399027) (lf 131954818023496) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288969) (lf 900819989354315830) (lf 6510288969) (lf 6510288969)) (node (lf 9445818464106941382832) (lf 6272631656766815633428) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 88255274414894044026257412) (lf 89620801290270) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738356260913) (lf 918817895189413912) (lf 35738356260913) (lf 35738356260913)) (node (lf 1153045214564942032) (lf 1144030862041382996) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926889558125) (lf 7674638258362913259556) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 11611234469) (lf 1144019869408149568) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906121) (lf 8265096195010743402526) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282160193960349040712) (lf 1062972119015325738) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424537) (lf 792726997066711082) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p37530 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fec47b91df236607748c58eb1040a3b2c07281831cda17046cc8d9b096212cc76383bd077e443c20f8ec90d7619328c5c1831cda0b3c2e091e11d961e148c5864ea3c3060c73682cf006236646cd80e5096212cc7638433077d46ce0c18e6d0062057c16785c102fa203c47187fb1042205474d8e8f236607140e385e1000e3b240c791e123ca08648c980e4a3cb060c736803102be0b3c2e0817d1016240441982171d964794140834f1d7d479635f91e38eba3b428f0cd9b1d7e0d940a78ba0a3bf060c73681e103c6077474751db830639b48ed91dd83de078c89551db85fa060c7368e5b0062057c0e28e8f061e3afc7588e9306fe476c0bb4c25830639b406a8e5b0062208440a8e811d36057c2c285890322064c0038c2505fa4764747830f1d7e3ac474981ef06fe05f48edc80d11f6218419e51d982be078c0e14c25830639b406a8e5b01ae03640b68d9b056a1c2c76782cf184a3afc1b2814f171d475e10381dca3ab060c736815f05ae0b9c74081a90321474e00c82b2a3a30ba406b82b6a39f141c27a51cd8e1a472e3b084f4a393171c30c51c78daa18628e2c7571d9d470e03481a4a3830b9c0b4870b0e920adc00c80d7034a46fe2fa84f4a37b011c88251bb82d2060c7368eb11d260af41658ea91d9e0b9c38590daa373024406251b7906a233647d88cca36b189432e4137826e04d401451b382c620544108193000e071a8d8c8250fbe20128d7c6211d9946b62d08696a357095403181db0b36069a8d4c22d0501469e315865ca34b205447f883104fd468e3858ecea343174432e519da33a3b3a8cfcecb233b1e141a1519b8c66151a8ccc8fb11ad465e0f0914aa32b459c1435193896212cc7639191873a437e22283be91f30e6c2df84b3075511060b390de886711042198546900723fc41c47e98fd2200a391c72301ca1f8c47c518b8e46107c8c5518f8c3a17748c7418782ce061a8c7c64b0b1e234c47f88c0830f172c0c3518d8ba21d6e0b381868e9717bc0d2806700d21d6c3a584f4a31712c425983bf1d8d462603284f4a30f0e741df518580d213d28c1c5e90c31460647188f690fb192c14087e1a2fa2352390c87d0fc223dc390418182ce01041098180a2ff018c0d1517d920220ca8bdc09b0d3945d60cf81a1002e166c0ef515d82ce45d28adc7531da1060e89b915d030607fc747915b11b70c0475f47e58fca236a8b4c8ff102945760b191531d1d16e60b385b8a2a707fc89b418382ce060c2dcc1e122a5060e0b385b90ba208540c147db8eae3b222dcc16722ea45dc767913703fe3a3c76585b922aa3a6c2e58ec90d76084c758878521ea234c8b487db104245728bcc1670092175c0c3517782ce17548bac041030d45ce0c980551cad457e8af8814a2e304fc72d47df8fbe2062895d12b1d1d45be30f81c4a2db196c8b5c6270c52151a8aec1e122b945a67478e9b043e3afa8b3c81511fe20c28b2c7df119a18023fec30f0ff9458e41087db22c320c4141515f8fb62324300515d838a187c10a8ecaa2b7084c758515987a6181a8a0c901104506160b3824922ae06142c885932281455e006800f0346166c0ed5155841244da8a9c04103010a9606882a4a24308c48908e8ea2a31bac32e514f825a0c82890c21b047e08f4890514d8baa452a0c4c1670311452e0b38041031145261ce80490bae0eea3fec62b03b91f8e3f187fca28f059c2e58182a28b23fc4105143902e240441d51418346005c0ed513f8a0e44f62af84c0a27723ec43d51398e160ae289bc041226b059c0c0510382ce0124881513391ae44c647d880ca25f16f4018817ea25b18d405081dca2570c3c75851299cb639b474982c31d520c3c893c393069944963158662a2471f7c462858ea243395c766809b223f18c40ed511d8c9a446e41088ff11a544662ee86009d87155c282857a8ccb085c330c6610b261992402c16300aa08cc0c940cd92262012065c0cb002e0332749ce6d1d620b2472d446f9d863a4c23e846f16293b0e7498aff08e62be2750c16d025204b415c4e93960a2c2c23b8af69d1b01442f081929cff39fc7468e9904723a82746c223043e3b0a73fce891d2608b47464e799cfe39e474482251d1939fe88c8e7f043e39ea88cc231043a3a6288bc0a10a8d445637a829aa22715ac254850509e939be0d881a91cdd39762b5850f0fa615f272cce591cba0b0c73a4e59858e0b1472c51118ada43fa887c3f307ca13d2886c6310d31442e31981daa213227c34a51078ef21ddc2d64131826200a2205c5e10329101620584dd080944161ce84bb0ba60efa881c5d70311227e317862d0a8d2266094812b00511826483889e8c0f18242c186068fcf241c45c44d3883611aa267c5270a4a135426984cf0f3619ac48d84510fce2262880c56d078a10542428464a1ff0f1423450fd878a15ac2458464a1f71dd43d550f9882a112234ec63103bd1a6e34e859b0d3543de40388bf12350c7e0eb81db025a18cc31a8546862b0c5404f81dc863b0c7c2a2831ca1eb187c32550f38bba188433b50f1820a04bc0aa50ef8266053a876c34f21d70a8417150e981f2038408a50e785420ca416950e58d5a1a9c85450e3824e053a870cecd1d961aa474d40938126025c2a350df808a062286ec16304720c040e250db81aa0ada86cc15f02f5) (ReplayFast.packedGroup 6 0x60c7368d991b3607a40fa8e8f1d960c6c8b9c0ad056310dc223854681cb060c06a8e5b055e0ac406782fd22e63ac4749917b1d96470476785cd030639b4018815f01c947060c18e6d0062057c2e0817f101a203c47d88e310c21fec071833d022246761be82faa2f703540c191731d263ac472d82af05fa39b40af912f101a23ec430919d01aa060c8b98e931cda057c72d912f101a23ec4308eb1055e0bf43a98ed10f060cfc1c18ebea2e7060c73680d51cb600c415782b101b2006417e804702da057c6cc8d9b23aa0c3c1898e8f1d7e1c8c3a582cf1d9e236c765916f104a23ec406817b0eae1d6476491c1224f06b474048db841e173439587590abe12fc2a384330c52198a3a5c1831cda057c0bf880911fe20848b781c503863b2c310808d041e3b3472b825318dd1c8e10d8231033e3a02157d127008e0abc1c983971da20bd4758816d030639b415a82b30e061c2c06780d901aa3b3c72d8e930b821e0401888db0e450abe893816d030639b40af91eb05ae0b9c75f8e81055e1d2c8b98ec90b6e17840d6817b101223fc40a81950322015410d8231047e395c747917b1d9945ce8e282af030639b416591da8e9705b40c18e6d0062396c06a813f22723ac41658ece855f47ac1738e811d7e0bac17482d7224e011c0b681831cda057c6cc8d9b055e0ae489c85950b4e1c3c76785c10e9605fc0bc802b006a00c40d68ec71cb63b24887814102720eec47bc4350a8d1d2e2d081831cda057c40488ff102a1d2c76485e1035a102c0c88055043608c472b8e8f0136077a3a5c80f11c623dc0c18e6d0b821c0c3a58eb10eba1c7c768877f069a083c76543bf8f2e19d2157d1eb05ce3a0475f82eb05d20b5c8938047030639b40af8011004e033c06a82af1cb600c41df8ecf22e6039639584b101ca1fec471880f23aa05fa8b9c1831cda057c2c985af0b8e05fc76488090bc206b447f881522e50efe0c18e6d006205b40af85c102fe202440788ff11c620543fd80e5096212cc76383bf0b26172476485e1035a45ce8b9819104623a3a1dfc1831cda057c6cc8d9b077e0ef48878ec90bc206b40c880ab224147ae893816d030639b40af82b505661c2c06780d51d9e396c2e08031059e05fc40788e30ff6038c08882faa24f011c0b681831cda07848f48e8f03d2449a8f4c1e123d2449e8938eb0a3d3060c73681f51d96025431591cca3cf092c7668e570bc6479602a8196a32708c418081c503861624003819691b7009c008801f1b32366c25884b31d8e464c46d8e8ea32707ec8e6912d0b2618cc1df84430a8d236e2598ec7030639b40af85c1006205fc40688fb10c2235c8c985cf1d961e1446d8342a32712cc76384b1004e00440c18e6d0b820efc8c9841f1d961e148eec61f0c9d474e2f585aca2e705b40c18e6d02be45cc0ef801f01360aec72b82d700aa06528b9c1831cda057c10d824b22e547360fd81dca31f1a8c8c747fd879200a23a5c703030639b42e0875d0e3e1e04768437f873612cc1d440479d36060c736804703523a04173816d036e3b242f781a500ce01a400c8d991b36473415b40479d3605b43fe82e723a60bf41bf8e8f008e06940c18e6d0b3a17c42f78ecd1d9216dc8f3404785fa018c8f28e570e16011c767437f9d361ff48e991dd04360b9c0b681831cda36646cd8257061e3b3475f8eb103de0dfc35786b31d921d2c76851dd85ce05b48ee91e5033d479e0b681831cda057c0f182230c42071441288fb101a05ec01890db1cb5479617391e182da006415b51df811a47628eec2fd05ce05b46cd859d0e16069c767806700c6395c0238e8f061e0c648dd8ebf02aa08ac0a58bae808f060c73685c102be08840f1808d0386209447d880d008e05e48edceb1059e45c28e9c7fd05ce05b48ee91d323b547763fe82e702da167415a51db8ffa0b9c0b681a4a1bb188486e4c25840607721bfc04706fe202c8be82808ffb3a6c74087fd044a3afa3fece9b030639b40af8c2511fe20240238eb10ffa475425dc4bb02f547560c18e6d0b82475476747fd82da060c73681e103c607c47478ecb012a1ff28eac1831cda47462db87daa367060c73684bb806245c2023c16d030639b40af832703de462c767870b008e3b2c2de817902f63a4c015803521b6035476384bb05ee03ca023c16d0e1647440c18e6d02be36646cd85cd21be05dc0bd8e930b8616dc86d8ec71d920bac1ce80470976443c1de50df8b9a060c736802b006a00c47638e5b073a12ec86f518b82be17041658178984b3a0474d8c2510c6208440a816d030639b40af82d723aa063c2ed85830b12178c75f8001000e01547668e57231605ec0e3880b1d1e24043188259013620cc0ef82fd061e3ac41bf828106f21a843c98696a31705b40c18e6d03c207bc0f18eb11d1e0254187825903ad30967408e9b02da060c7368c2505660adc2ca85a10e163b3c8ee81831cda170417e882102be46cc747830f1d7e3ac41bf82cb02f2202c406890111f620cc430828123161a8476582070cb946ce4108815038a070c2c480070325462e17e81831cda057c8b78e8f061e3afc758837f0f0a0cfa612c8211d023a6c0b681831cda057c00f8011004e033c06c80d701aa396c0188c2523b60ad42ca85a10e061c3c386870b1d9e1704167817d101a203c47d88e311ae)) (q (ReplayFast.packedGroup 6 0x219c758821b030639b40af82d9035a064440a88ff101231c40be440b9d7e086c0238ea9030639b40af824b049209343158e571d023b3432e805505b206b435086eb08163b4447ac8190f2e23ec470867490cf3afc0238ea9030639b40af82bd11ea07a4747824b0492395c740805505b206b420591eb02f90cfe86f8ebf0436011c75481831cda057c3738ec71d620bfc47a81e91d1e092c1248e571d02015416c8197103223ec43381e1067e0a7247ac0471d52060c73682bd1d7e0bfc10d815f02fe202447f88151042071447a8e8f1d02092c16c91e51cad3b1e10786e70b9a197431386611b32366c09e82b09d27065c00381ca8057011c75481831cda05dc1628ecf0586396c0af817b005600d486f8ec71d964384882841f0c9931ce0af880d103205ec000818e98e30b0c8b84205840a0d32637c62b012a475a5d6d17d10152e7e10b8b4b8b9a198a04fc09f0a8d0cfe1be833e91eb086c12490dd1d1d0dde28984f482ef060c736815f06ee05dc8d98eb091b7168432e4865a25e45c2430c37d0699217e310823b011a071a219c24f0bde45fa1bbc1831cda057c0bc918b02ee16f476790df1d950d0e06a82b382da0aca1a0ca7314e21efc53a433d8bd21a5a157c08d0466071a0e4c5570981039603481a2808f011c19e83770686039415783971da20df40e48eb105ce3a0416b82fd068207ec74743419d7e060c736815f225623fc42f82111d961e0c1a043778686366c07282af05d2011c19e90ef072e3b44179837d03923ac41738e811d7e0b5c17e816d224210cc747886121ba208c480886506ee0de40a587971cae094c766486196962e7c0ac8c710ab615fa219c16d01ca0b9c7408ebf22420d0c6cd82af05d2011c19e90ef072e3b44175831b0f5221840a58e5704960e046398631086521865cf8bad049a10ce3cb8ecc8703026c8f74343808e0cf40e48eb1055e05b40c18e6d1b32366c0f081f503d23b2c74780950c560c6418d81db05620a3c330433d83923ac407282e71d023afc15782d7008e05b40c18e6d02be36646cd833d1cb63a4c01883811d1e0c6418d91d5068607840fa91211d960254158862b03b609341258ecd2382395c2f1865f00aa17140cb8ec9102a06b447f880902f90d0e1c08e8f03063a4c75882fd1cda057c1a18809101a23fc47d881510c210cc76788db224231bc12691e691b707f48cf4433830639b40af87571d9206b42f0819103f644821a1c1831cda396c0188e9302be0d0a1c0c1831cda396c0188e931d62057c0f4912b11fe20241a1c38102fd0cf6023833d04220cf40e48eb1055e060c7368d991b3623d476384331d1e07a46cd8d99055e072419e88f51d8e10cc747816d01ca0b9c7408ebf22423ac416b82fd030639b40af912b11fe20241a188db070346ec2e083808687060c736815f0006070c4118445120221941a144338b9e0c6418d862b0866198a46dc1c911b523d60e48eb101ca0b9c7408ebf05ae060c736815f0b8600d447a8e8f03d2236c40488ff22572054410919291b73ac40c188db1cd943760c18e6d03d2057c86e81c31d9a02341298e5691eb0cf41578d991b360c6418d82b1007e1c8a19ec33d1d951d2e2c48196867b072475881831cda07d407282e71d023afc15782fd008e057c19e88fb104a1d2c0fd8e8f046245ba46dc15f11b50cf60e480e505ce3a04157804710320cf246dc17f23760b2c1c0d1c51d910cf675881831cda07d475f82d705fa057c3a581fb1d1e464c41088ff10be0e0419e834105961e0c8ad8ece8e97060c73681f51d7e0e045404723812a02b21a1c03f015a024472b8381067f052c1bb41c981ca0b9c7408ebf055e0ab417e8047030639b40af91d5061e0c4c1888e8f0462072419f8ecb22de209447d880d027e060c736815f1cb600c489782cf02f63b3c0d687da867f04fc0c18e6d1b32366c72d88db00623b3c167874a83930394157830f1d1e011c1888313055a060c7368d991b3607840f58ecb056204fc46d81c9015a396c76780431d8e12cc0c18e6d059e36640a184c5156d07260a1809281cb0abc0c18e6d22f63b2c07281f503d644aa072d17b1d96060c73680e523ea3b3c2e082af05fa011c0af833f041a3ac48d18785068645ec7658047067e07ec747861f01ca47d4767820d1d621e148d181831cda170415782fd02da057c00180310392396c41290db11f61c0c47a871e867f45ec76580e523ea3b3c0c18e6d067e00c472d813f1d62468c3c28c7c867f03948fa8ecf030639b419f91a323b50cfe8bd8ecb030639b407291f51d9e170415782fd02be05fc40688fb10c21c8c747830f1d623afc3c28381067d1c8e40488ff104245ec76581831cda0abc17e816d02be45bc3918ebea2f70abc8f9812d22f547d60b6870b056d1c8e11b82310e46395c0318e80a3e703948f8c16d0e1e0ada8bdcd991b360ac48bd487f916a21fa8f7c24b03b545ee023821122f5468e0b681831cda0b2c8d182b6a3db171432d51eba2d220228e0cecd1d7e060c7368d9b0dce1bac1478ec91da243ec0d683830f2e312a8ddc1831cda16dc0af91ba868705fc40688fb10c20d0a8ddc17f02f646ec893517b81ca05b415b91738b2a168433140e5855e060c7368d991b36007c00880d901ca07848bd8eb1061e0c4c74781eb22e63b2a8bdc1e1055e) (q (ReplayFast.packedGroup 6 0x3404448198c22206286fc5e90b8a471a86ec68f0d2216b2768c5c70e553b3e3b5832d0f153b36150906c9d9719f434185ac9d8719b43ce4ea98ae2042c0a74e9b8ab60512428c87510a1200619b8800907715ac287883a9d2718ac0ed4e8f92262442740c6170e01396e2b3873306b61e6a72bc1330ae243bc190810502160ada6cdc75307313666077814498e7159c39983730f3531c60ea85ac984b14743c549058c2e1bfa462c36320f52286399835b104d219607680e90051218e2ad857c90c30f14204483f920e241241ec8a10f1623f448442d385420b4a41dc55b0fae15f241cc10b21dd209e2b387670f6e20043cd8823920a241c48a48218eea1ce42b787cb0f511f9e3f3890490331ce42b7860b0b5a1dcc33e87a6902b12a4394889f0b59201e45f8806901b244c43648018f6e1fae3b3878a8fb703fc877474b8ad63b0a0bdc03502f517d6283855f097d16ce2ae83ad097d16be20d90fc8b0f025412b911e8977205447f87ea867f18c434b43158eea0aae3a287a8838b16cc300417782d217d48e140e582d205dc17784f50bea03920bbc1690342011e39d91be805716842d280d9057100262d2859b00ba068a002c0471d52060c736815f1b32366c0048e9b005600140f081e303e207bc7478ecb1d6205ac3158c6f062a0c5c158813f1cb600c416180d102ee07140be880911fe20e4155870516963b3a0e2cd9b1b32002474d81831cda00140f88ecb03c63a3c0f78eb103c205ac315831518de0c5c15885af0cc505de0048e9b030639b400281f11d9606dc76481e11b3636640f18e8f03de3ac40b5862b062a31bc18b82b10b8a198a0bac8bf100100160048e9b1d7e0e1401580091d363afc10d80471d52060c736815f000a395c0ba8e8104b609547668e8f0c4207144118901106609fc14281b70d66478c764417585b206a413f883511f605d4639400580123a6c75f821b008e3aa40c18e6d02be001474082d90352015413f9167031d00160238ea9030639b40028ed1067e23ec0bb82c50ea63b3a19fc0051da2002474d821b030639b441a833f04fd05de0048e9b030639b44068177067f06dc3ae8ec8800b00ac0048e9b1d7e086c0238ea9030639b400282c51d9e0cfc41888ff1042218c8ef8e8f04ae3b343cb814b06f5001601580091d363afc10d80471d52060c736815f09763b3412b8e8f011a4764412882311f62404406883d10660cfc76785c10e0a05fc00282aa8977057c3598797050a20d441888fb11fe203441e88dd081605fc00282ab0b1a162c33a440b8b06161433a433f80123a6c10d81831cda09fc0db87da8553171432f402b9d7e011c75483051d1e00ac12b816b05fe3ac417e80091d36086c0c18e6d18de080c76590e103e20aa4405890110660cfc4308280867f3a6c0c18e6d02d631bc76581f121c2080c19f8c7b069a0e5437e42a980123a6c0c18e6d1d7e011c75483051d1e05ac17e8c6f1d9607c417f8eb102be0aa4432833f9d36060c73681b71d92011c75482c523890aa60048e9b030639b475f80471d520c14747816b05fa31bc76581f10b7a0bfc758815f097500ae75f80471d520c14747816b05fe3ac417e80091d36086c0c18e6d02be3a0416c81a90552395c12c8ecd0bc6064440a88ff11a6202463782051d96186c2de81f100550aa600480471d523afc17f8eb1060a3a3c17e80af04ca0a9e318820582d6025461240099d7e086c0238ea9030639b40af82051d9e0b142e0870500120bf41828e8f02d6092c124824d1cae3a04766805505b2178c0cb8815102e23fc480880910760aa400291e902fd00260238ea9040a3b3c38281831cda1704162821b02be36646cd840b1d1e161c740816904a2093c19f8ecd1cae02340e5882511f620f446282a705560b5c004858f0bb617740d28ec900d2019c3a791ca8b0f102c74780471d5208147678705030639b41628ebf0436057c16c82a7107e238c40d88270b0e395c1298ecd0c42178c7494587811a01543a581ca8817011c75482051d9e1c140c18e6d058a3afc10d815f049609241268e571d023b3416c80550bc60a9c8a18196841f07f48d341758b0e160c0af8819107a06440ba82a6840b060c736820523a2083a102cebf0436011c75481831cda057c30d8589067e3a0416c82051d9a0934129840b1d1e395c765830500aa02342e686d9032e205c48088230386219e0f0865c840b011c7548ebf0c36188430e8e8f1d9607f42e6886705fa0bfc758865d051e0812433c21b030639b40af833f1d0216240238ea91d7e0b643108e8f0496395c02a8197102e240441d861d1d9607f42c682a7057a31c4758433f849209448d78e8e841f083c19f8ecd04a23a042f087da867f17743ed420f841e3b2c205833f1d99102e75f821b008e3aa40c18e6d02be093412882531d1e3a0472b886705b2015441287df032d0cfe1078ecb1d7e086c0238ea9030639b40af840b1202208c4338e8f0496092472b8e8100aa0b640cb881911f6238419f4c71830604fc894486782be0c140f5916e8817083c7658ebf0436237c19fc7531da21e5c3528674841f3afc10d80471d52060c736815f21be173419f8ec910ce3ac4107840b1d1e0c146388e8104a2093c7668e57011a072c411890111be456c763c7970d5619d2638cebf008e3aa419f8ec921be) (ReplayFast.packedGroup 6 0x487c3c35269911610ba933c56701f21ccc455891b0f31499622891bb0f31498e04880aca4c313cc0a7525f891a492a92ec55301c21c7425b525b807a020292cc0af02a9495e02c8080a4ab1dd43d452538cda1e72928c7670f31493e29187988127024c056467f883219fc231524d8ef20e02230c89f08c21072925c3c508c949261e18452a48f173432e5245882e151a451c50f0fa61602083c10d020d223644688a2a487041401452418ece15a291fc5d3077548f620a8462a40f143c902c55b0af5473686c8bad051146ae2db90d8a2eb041406d516f913e1a628adc5c90775455e2078450a1d319b41b8879e9d8f1d9c7614e8d8b920eda737c3c50801244e01c803d097d241e086890180be13d247fc3b3097923f629884bc91f717342e7876311e713bc2004107820e00a240ac72710290c7e0b5831e91e31ccc90248198f8e2062473c5dd1d8d238e27e90e891bb12348ad48d584ee481a0bdc5c302f523460b59174918f05ac8d548c382d64732157c161055d22fe0d78e6e854b0594152487583663a323cdc16322dd15960b59156831f05840c7419382c2064a0cbc161032d06460b08190838f058c0e341c382c6070a0e5c16303950e9e1cd83a687530e6c1d443ab87360eaa0bcc15f02f105fe0af817e88a7159422944b7894e12da25ac4a7096915de2b185768ad3159c3cd414d8ad205323cec5670f391e662b387988f43159c3d044578aca115a228c56508a111562b2845482fb057c0be485d90ea2172423c875108d22ae45f88aa910f22fc443400b91f6002a3f6c8fb0fd922be48088ae90f3240443c480b9202202a460c90111a92236478888c905b23c4416481f91e2207a26bc8fd09ad210e47e88428e0f241c38348ad920e22b2445c907111514a6489852890a7244c429486b90d6239a45ac86b11a12276435889c910321ac44047f9916a1fe23f7c8b50fdd21a647188688ff7238c3fd458f91fe163a459c8ff11b91fce47f87f28e0f23cc383458f9182163a458c8c70b1d22be461858e8a5322c429448ad916614a226bc8ad09ad22ae45784d68fbb22ac26b400b8fba002a0cac161032946be2b191ae85d31c2c06b82e9056d48ee093917f81fe053a3cfc5670f3d43fe24690fe8beb12a42fa48f9806623e242fc16310bd0e060b58380a27305a48bf458782d6161a885c16d227143ee0b5910a9cdb15bc87d44d38ada134a34ec16b0d390ede1ce83b6877b0e741de4711895a1c4206dc4af01b506960b481a4834f05a40d341d782d6075a2bfc56b0afd15ee2b5857a8af315ac2bc41a382d2068a0d0c1690341067e0b4819e898b12a426244bf895212fa261c4a9098510761d0841c87730e741dc43bb873a0eea232c56d08c916062b5858087a30e7c1e841df82d6077a0ecc16b03b107760b581dc83b705ac0ed44678ada119a231c56d08c511a62b6846888d715b423547af8ade1eba3d3c56f0f4d1eae2b787aa8307060c73642b982da0ae215dc16d05750ade0b682b6856b05b415a50db82da436a0a9c57102a5053e2b8814e8f5315bc3d447ad8ade1eb28ccc50d233131be0b58c6e886705a4219512d82d644b20c2c1f9030943c62b890f0a47300a443280fd024148de2ad857d8ad614342be52358f62218a919c56b0a1e15f2918c127021605562b88154a1c715c4871522f8a620512916c01901e548ae30b8762a45304cc0a8c57102a148962b79224a44f00dc03f52258216438a911c10b09e9486e2b683c509e948661f684f4a33315ac90c48ed8ad6144c3e9921a90f7466443d488591da2212910c90d111f22fc447521f914a243290ec18d1fd1486e24b8580a4331564248857a8fb715ac3ed521790e60e4290ac80d072143fe34690fe9223244c2b389110f35484e3b7856706ce1ccc3cd42ab8ae20aaa87fc571018643fa908c40f0859483e2b5857ca41b0f0c1f148ed91fa23b2905c5c50b590c562b78314a2b70f148ad520989e20482452c8bf11493a167698e73035a3a12448c9131121481e13e8a8c9d2705ac749520586e20b92894c763225220622d9c4a90b6523be47888eea4071cec3058762a4033f6c7f782c51eb147fe2b787daa3fb01ac20442e5831a0b928fdc48d222147e648c882f91e220ba8fbc83f10dd47ce2b8810b026605528f7c4150a8d47a61f584f4a3cf0cc43c551e58a6214cc19048398ae220e28f1c45f0195477e09291daa27f12a489f51db85c64766185884910ab241c42a51d7894e0e9425a51d58ece31ca8e8c037015936662af8d98a38f1a3c8e151c5812200a2454c9131152135a8e1c73f0e8616b28e0c56f225e13cc3d4513d895244f28dfc56b092e14342bc487390ea21ca8ddc919112f23c444b4c71a20e31c2761c56706ea3b0a8d9c1271d5146be27f84810aed469e256854698e30c8419182ad18e1468e2f78618a33f024c0145193816e00a2431c56b0a1e218a877c57121dd462e27584f321dd072625481c8a2fb0b2c7ca517b85c6212e47e884a8fff23f43ff51718e761cdc2d6480d901a24428adc68908c5450e2b787a90a8a053a897c56f21c544ae3b987710b5944a625687710e21448611d904aa23f15bc3ba87ae898312a42ae84c0a20b12a426050fd8b8a197225ec4a9097922f645f88bc8553189436a82a8a1c315bc34587ac81130f2427a4087810e)))) (q (q (ReplayFast.packedGroup 6 0xd9465647078e0e1f729e2c5e90ada15bc31286d50d294f0e2f18192a5e715bc2b892f2a783024406353bf81361a729dec0730fda20d29ddc1932773180c9dbc8b510394ed602c80c6a76728fc538815914410b862f8913885bf0b8426a82dea763144c28b8084a75f026c12a81daa75b00b486c53ab80d2018c23253a98c5607f41c053a7a2661932966c62104460a0c96681c6a74701549d153a584b2076a9d1c5e12743089c141916703254e7e2c185890c9935a603988810fe13586338879c9ab735846ad84751ad1355623f8479090235526b0c47108f635829cec6250cb50f2e34283cb08c54e6e2ae8415091219541d98448a7330fdc2e4803d0779223627d888ca72f17142e68762a72b13fc23a8576a727153c2bb518f8b62463a953c76f254d4de60319364a4fb11e433584c70f321324268857724fa1142263c9191236225c45e8451098e15da81bc09503bd403e01e85c907ee0eea606cc0d1b05400e100914a9ff70a4414586969f8709340ed4e7b81de12fa112c16b02d205b481b900f1f8608947fd4e619cf606dc0d881bb1cc139ee80181b9035a39ea801d3791cc93dbe7b790191f3a078c8234f6fa00607940f78f6ea0073e040f49002a72318c495f538f8d12126c380538d87a60e9a7f5c363031a3faa9c5c4650d314e2606a82baa70f06b40d88f7a97332d140ac8b98935f10fc24f49ab935626bc7d381f31f2d26be0f781f1211926ae7be905303ea41024d3c9a713560a844d75385890e15e29c1cadf14560564524538186ca0d8c5d74f759eea3eec0f38f86a6ff0b147a8537d99320704667537b8c6207627a9c1e71ea54de60d98f54a6ef40fc7ca81f121053d9e7b393772076078c7c8537783ce07ac7bc4f67a0223fec0f88f66a06f40dc10f82311f9540de81b821d1fb5452e2e8914aa6eb155c282920ea6e728e423f8a30a49b04cc190831d249a05429b8c54d0aed4dbe2a6847f0aed4db605f80b900514dae24d93698e02117c37c5367808a012425f5365834e1d0c2f887ae99bb157c25e4c7799ba190c3208c7699bb33743228c7ca5db4bb445c53638abe4c228e2d33121c6049c0788109238a05429b0c52308a14d7e0a9854309e211aa94ac40f0cd610b494a87988e1b0ad4387870d0f51464e998935121c6049c0a880f10212464a9aec5310a660c8a9adc41b005116ce28385b2a6b3141c2045357807e010c25f53559d12044c78a526d864649b418e4131a662054c0a8810902614d4e8e187aca6a3157c8719331024e13840848151097e02440218028a69f01048c6478b8ed61e2a9a6c09101914d2e89591c78f52471c3d55349868e0e629a3c603268b22d44095343824e4d062b08144a67f11e4488533d8ede244299dc54108914ce60998320a66f13842788406a66b07c47b55333a1b247ac0c95331825e04140a7532f8e660b8a996c2c105c54cae94e83a6a2eb04bc8ba5329820a43ba993c12702893c5e0f18f1696df2da41508b6ea64b180c03993238fde233a990c45f093d4c7e2078454a63b0adc190531b8a821eaa09ac135056d4c6687792438212490a3e8c7d1262a483c98bc4df09c2450a98ac5330a6249843d453138d161be2988c76b0c821e32987c0c302a104a6094841d0a8d4c361508365066241b2985c12902894c260968347028922362a883a511194c1e1b181c120494c160eb81dd04b21dcc3d7530385424bfa980c6470f194b4e96982d2a5ff0d8c0e0900ea5fb13849074d2397ca2dbc0ac8d22a5f7078c0f881ef20354be60f481eb209148b6006922ca5ef011497ac5d503114bce97992f506ea0dac5e852f597620db464e52f3a5e20d9c1b98bb2a5e30dbc1b1837117cd0fe6007801f01e50fa61fc83e909e917ae2f685eb09e94bbe2a584b6a5db222c2164c0d9712056460652eb85422b32974c159144d4b9e0b181e302f54b6e0f481ef201545f696d92e722fa41d2973c2c1058a3e9296dcfbf25b642da488c9110aed214642888a6a5cb05645e652e3917a15da970c70d21b54b7e19090fb063915fe247857ea5bb081c74952db857a421296cc1cd06454b3e1b892cf0ad14b5e01f80f2a5ab214448e52d3914a2112169c33105a54b467479212a59f45ec48b52cda28220ca2fac3c5091a10221d8c3b101e217d2965c7e50c99244648888b6a593144c30b8400a58f003c04052c58cda1e7a463c09b118d4436232910ca58718c412b81daa34318ac8d052c18dda15e295fc09503b54af6346848908cd4aee02e9226a5730adc00f801101594ade1d08546a56b1a2c73652b38d12118a958c71d23cd4abe34987aca55b17a489552ab89e60552954c1d3033200a2953c36b24a54a962e692a38c4a16b28f3c76b23cd4a86128869883ab0754191529f8ac2151a94ec88110254a6e2889296a533173c1dd43d187a213d294bc55b241d223625a888d085d4a56447891aa5271dac294529181f6475439984d7122d2176185885d121d4a3e1e28462a51b0964886528b80860ee2944c0b7017a00a2943c5611132051287cc48921f14a161568710a5071ccc92050cb874a432a940c5d7230d49fe07f8152a4fb225c45d527b8a4610b293cc101247149de1e2849ea4eb3a3c44887670cd61e642688456a4e713bc23552718952151c25f8043086a024a937c043077549b638790daa4d7) (ReplayFast.packedGroup 6 0x52061478398932712344c9547f824e438c0a8809101a549de2039277080951f63b38910a8f70174041547988ce11ac1e284a2a8ef45242624aff88f62bfaa28c50b28a151d60e0830c9c930db499e49c5938a3922679c35906a633ca9f1d3e3288e2f9a8fbc39123ee1e22a39c00d001e0312a38c27d144151be13e827b14b949ee47488eb1d1e222c2b4851b8a3649ea96cc0eb01e200a2195c329065a0cac63e52d7a5ae051283bcf8325f24012808c7751dc704b41a492d89db73bcc76d81e91dc50c06180902320ee0c0c84643018602406c17f901086030c141809070a8db0e7c25584f48253007c2578128a8d709443d752799cf6142c91f9450a05f138493c4f759eea402680481f103c640ba804d06703d64022a34c0fd01b506760ce81a4a8cf3ce484384b321215196846908708464222904c4dd2411511e1a99446a8c7102420185c9230d514e2af850b28a5518602c907f806e020a815d02b20fe0c0c853545f82b62962a2eca5302b62c6aa2dcab928b3056c522545788fe11cc5894079922a2154185407780ee000403c49938d1a4a3a4c1c66b0f3e46ec98f44d38176134a4c0c981130600a24c8c991132600a2a2ac10100f60482a29ce7b28a2174c9ab83baa8a303bc89e52fd82a2054c29992fca89f0cac13d8390a89b1434245857aa89713742bd54498cd611cc36740d38212034c0145447869e0d545ed5445943e4fc60ad8a369c0705a470153a383624e8a93ec7b924f94c462aa9310a60b026c98252758f6649d204ec52f013923ee2e288fa833b05a40ce53dd86b64f726adc37527e135566aa8d5aa1d31ccc87452f983c64be2a21c34525b13b1e3d98ec6a19f15bc86753a58a964e92184c76706114f4e10d93d2a70b15649c24fc38c623f0a9b0c03b2269497627e925c91bb15bc46e417b82be05ea9adc0ff21dd149e2828526a5c719ac9b0879c8e8711a423383cd26b51cfe3a1873f22563b2c3d551cf8952473a230c547013b0274230529582660552867c4ab073e145c39c84f4a19b0cb498844b78e3a12da41ed2e3121912de41e84b69feb142466e4f6188e64a5273dc55f1cf53a162828557097939867308e85036606e47b04fb78ef6151a7aec39d074211b423f844912913b4e86690590d52433a74ec69708d53a0e4a98159124939867698ff503563eda45fce611d3a22fc7ae81b51d0551061ce839f0a2a101aa1fc4ab073e1d643a484f4a86b40dc10c4e7b8a1639ea7e9c3a1073e4aca74ece611d3a3e040d58fd2a5930e741cf92c8a86350d4a18543d8a1250ee2af84bea873142425f54358f7e50d2a1bc51709560e7c39e810309e950d64ad85aca8671cf43d6543192a616b2a17c26f2009230e04a88c2910b11dc90688850da550b63e387aaa83b4e7432d86270f4d4e9627c8576a4d7154c93584b68f23123473745278aae12fa184c7b71cb50c1e1848527060d1e263c4851b0f2137be32186ce9bd3026c31893a49b7b05645114c7f86e60db463f4db99b7a37a46f781ef1b7137a60f2941c9b7b383c6de81e91bd150ae5d58b5502b2324aa0dcdcd1c1d385e006801701593746a0d8dd103de07d470b4dd19b7a07cc6e84c3598962e541b98c34a323010c2e79190a84f1a1c34085aca5e7056451e4da995ca0d9456949c5829636a24d7c56d0ad626ba3eec56f0ae24bcc3ee942725e20da467949c1938227142d65429847639229f5c79727d5509e2b785710fba4bc49798bda9ca7394c72081f51bb14b7604a92dc9bff37fc6f781eb1c6d37fe0f481f51bfd4e8631b85ac90eb01549d0416182c221d2a12cd951b8a06ac6f04d9d80ba01fa6c8cd9d1b21508e2cd81daa8434d14300541f82d607742d18028a83b078c6e2541b9c6e383c0f88dc4a83302540eb541782ae2ea2a0ac5ef0341504e2e5941180760622a07c8b31191503640887ef00dd502e3f78810a813166c32f54078de60a726c3cd870f7a36029fbc44f162937366ca81b51b8936769fb8d9d036a37329fbc1b727ed384e2f881a4833b167c0ce80289b2336f46c881b91c2550162f781a4a807017402c8260a7ff0d4c57253e18ade15c49f093ff27ba50069ec8bf6a7ff4f842b7857117a633f49fec36d19dd4fee2f7805d03494fe630f81c6a7a715c49e993f906ea0dac5ee53f98ade15c45fb83691a314fde0dd8d8ca237446c42f53f58be206829f7c063033d4f4e9e993ee998b33143da87b319794fce30e864ca7e30d841b98c9ea7df15bc2b893ef195a0d845d953ef8ade15c41a9835517791f762b7857125e62ef43ee8ca4a7db113c87953eb82962ef29f4c7c30f6e330265accaf0f6a32d29efcdc51c1e06a46f04e038bde4f7a6f2c05d0345377602e819e9b6b17bc0d14b9d973a37746da81b71bc937760d881a91b992e766de8e13035a37725c8cb91173a0dbc61f4b9186ea0dc45c84da3a7d2368c1218e02a7d308e411b8da8a7cf47ac9e353e58b821c1438f53e18ae24f849f1c36106b60d545e853e18ade15c49f08cf306a62f6a9f0c56f0ae20d3c1ac8be6a7bf068c00e85aca7bb0dcc1b38bdca7b701449e153d986ca34629ebc5f103454f5641982829b0b1f143dd87c11b094f4e2b7857106be0d741a88be6a7a30f8430153cf8ada15c404893b4a79b18840e353cb8d5e4f262ee8602a78f015412093c28fbb)) (q (ReplayFast.packedGroup 6 0x44ba82bc16728de1d6a762d0571fe206c40d781a921863b147d595a18076061aacfc09b03ad567638582b488530e94214559b824a03ec1b2814cab3316c42f083e10d72180aacbc5b502c256561d3957d90f2205a9bcc5c3101621e4abe817c88c311849555365a6ca4de40848154825f024403f80291c3e04bca3455938c66077295bc571024e4adaac8c32f054205c47c5445591223a3c22a558f824e498c0aa4247831a091aa76ce8f112219c4a768798ab1b143c2c0558b825a561475493eeab1350e4395558780aa089c0c95585824e05421e8c04707a1076631981d8a9971c24a65872a9cdf121473752c58e661ef4488524f895212b439551c586be4b1222bc12726520d1c98491c525ad115622b845509a2493aac1c3150e8a077c31987a69fdb0dc40c68fecab031dd43d3557f8022003415b859d034955f607083a8aaf70f7c1d341c3811a070aabcc06100ca13d408e8509245955de15982b5003216740d355758a1e1f2490755738c6a076aab8c50f0f924a5aab7c12d014a02ac96f549599661efc65840c1818252526bfc6150c1e44aa6a2cd450f7a1f0c6bf4d459a8a1ed46a34d679ace1ed43e18d32a7c7153c3df951e91ff1ca428488fe99e733cc9f150cd8f82433204ec543013923ee28988faa5df13e497744b589f212d2942c7412509515628a9454a97b18d4a5e52698aa249a2938c55f24e14a462b392909caf54a472b50cd8aaa4332ab6c7390f964382939d2730f5934161ac83611a09286e3de8a1a9acf34c43de8d66aad7195438055698d1650b2ab3c4792a05554619d9550aacb1c74a8a55638b9a1caaab0c7670f19557e25784ad056d55761ae83611935556e3cf84d125c555663a784f4aaaf182c2d64ceb99d6354c3df8d5099d71ee43da8d4e99d333a467687bf19d533a63dc87b519d15556aaa8b890f7e2e2aaaac7b90f6a2e1aaa9d10104a654d2a4ac41529295546321878c8983142426048b18c2e101238dc7150e3622c26b0c3751ac1553e00e8023073e031423254ed88e253b2a9cd53918e1552e309954aaa9b0104a7e4cef86d233baaa5c60d0b594ade25592b6aa93153c3c65545aa8a2b9aaa3c32f1a2d55162408af0aa87153c3f55541882a119aa9fc7e70f1912d62a584b4aa3f1dac321951ea73712a42b6841509120f2c9cd51ef8ada47ba1dac3b5097d4af620a92bcaa7b02c458b553b887e10dc231548f8176523a6b4cd69074d54e60cd8264aa6f21e44655535882a121494754f1814a03129cdd39b29e1469e2d69107234d4ace20a848925653b267648faf03563fca8cfc4e70202467a87bd0f70299131e2a684c6aa670dd4657473f8e7e1ea29ecd3fd27b233f2a98c02d0b7a05f228cc51908a132761ac8c9caa5f21ac40e552d808a44d2679c36119e554ae0d793daa27f4b6489f552982da05ac18e5527808a526aa92c06303490b9607d836f05c9548e2e785cd097954862cd865caa2b0ceca8a551f86661e32a73c55329cd547602c8028aa3710ec945551984ea09f460f546f8b2e00a264ec35d193912562ac84950af5235646a946f14e5545e1288294aa2b190c3c4551380c60312a74c42729d21e1a2bfc57f0d12123c297853108c613bc3d35511944a09d451c550f825a3662a6cc3ad0809512e2d980a529b148f62ac8487289648f2a86c2751575542e243857aa9b30ec4a6c92d8aa1302ac1a6550790d6204aa82ca2f08ee28caa81c27b1bdd116e22d84f4aa030a6c808829ca7fb0dcc9fe54ff865a2ab2a7ec1ff0e4553ee0f08092876f173c1db54f984ee29c2980c55506724c02a7bd07b1e920b0c7d554f5881a22b2a79c635083953c68838546a9df1904282c645151d072628281c8a9db13448ab47fd873e1ff291fc50526ae48faa75c74521c115fe3e6857ea9d30e8c3898e84a9cf038425b54e583c63e9288bd117063d521e2aa9486a9c70d841ac8d08a9c31fbc03954df86c20d7466054dd86ba0d6465054dba9b6344c1b08d24a9b70d4c1b68d4ca9b3041ca5d485d90ba479aa6bc047034952ce2c894b29f6f169c2d183a11f6d106e1d0841b10c93a762cf839f0b460e8474e54d5801a02b236fc46b0dbe1192a69c0911c3d53460fe8660a99f08249b04e1f80b203126d9cdd91b660b0c70f528180924a02a66c0450eb5532e2c985950ef5532606a82b8a98f0f3424e54c5a5ee452474254c3833e06840338046a0cf42c483381ef1f7548fe28281c9247e149aa60c1390a8d52fe34984d2a97b02840ef54bb8792473aa5cc1ef1f7952de31581dca96b0dd41b98ca0885f0d2c330442b88561464217515ba2b60db41b28d08a2b734941b98cf087df0fbc8ad54b38b36196a6d4cda906da0dcc56054b180b201faa57d35d261152b60fd8722a957174c0219186a953084433054a789b6151aa52c56f225a02542a3877303b9528e2e685cf098952865ae833116d53d4676a81131ea1131e20784710ce2131c3cf549f8c560762a4ec47126e14aa62e88188934b05ac60f89a52551526e2ea875aa93352641b68375195152666928369198151de89f9476a92f407c80581ef1eed52561e6846aa927157c2a35491a6c23e92a47c0c10051523629785430289522e083921aa9130f1c2fb54878ed6521a329c6530b594e3e9c786f8a90f0ccc980548588e22c42a41c1591451) (q (ReplayFast.packedGroup 6 0x557c86d870f0a8d3fee896862b013e07727f6c01b004203225e0cfed179a0cb45e04fed86520cdc5f24ca7895a0ae242ec36510b9327e07f8154993b049442e4bd797962f8c1508bd697a304945d9c71d10b9235646a8a8114ce09e45784b1f963e2ecc5e8835117612ece1a7835717652ed682890550d46414a038c8810fe201c24c4c1271312261c44c4b218202240258fc3531939026604c8127018d2c6e0d28119008d2c1e2c8952095db05a40b58260913f329c5da8365193d199621f866488b303f48cf441d913e116420e4acb8dea0a6255bc7d325352a8641d8a808f4f0c540ec937b0f4d0dde30c873d06ed2a2654490e5213e1a8c8504a89a14642ac35c90ae94df29bc97d92f91ff929be7bd8f9f03ce3da2529c6dd15f528d6a618fe8929f046c01c94b081cb530c17680e4929b0c3c15c47d1845219da2b4c8911d1e455c292c4d10f310fe601f947e81a71564a854045956e1494576804505f228d2022cadd1636149457687d11042253c4a6811125fe2b2cafa856907f204b40ac8a530ae2115c0a79329231649b429691e501a60adc02280390b3a1684544875d072e578445f8a6e95131f442928aed2b0a2c841cc838104963fecac58291154229bc7f68b1c8ad3149457687d110422c8456e8b1b21061f442928aed15ba2c6c97f8acb01f24c24298812d2bea208459087330a022c7c3b395f70ad22c1c15f833b1512510c9678aa0960f2b7458d854f0a4a2bb43e8882116421d9c3c687d10a4a2bb49848561160e19043238b1d151252163ea8291073115a656e8b1b0a9e149457687d110422c843b3812d0e66240c4868e8f117a47542b4857714a60dc49a18aa1160e4c3ca4255f7963e1f4409681110a4a2bb44a7894d02b2294c22b9343029e4ca4298935d160e02540848e57005216542d080a71512198c19d86471e7d57d62928aed068e1f4297fc7d125fe20e45295371922a2154a3a44ff89fe11eca4393058fce4dc23e8c52515da0bd4afb87d114a628d497fcadd02b22c6a56ec52510762bb23e8cacb146a03e455b8add0542149457687d116420d9c39982e31096245c90995f521071ed458f47d195ba2adc56581270a4a2bb4150894f129a44bc3e88b1f09c213cc082958516360acc3e587a90f5a4c543b892d706962a2498292ff154255b486e8b1d272e190c3df908280f30a8403c9212abef149417c8aec9c9b3934a618ff0a8eb1dac1999474a4a71d9c92955eb922a245c48e8855109621cc18395eb05bd57ce15585451d51149629295f2abdb156c72e45258ab62c7cab88b210f6e149452983612bda2b2c8ea891d10e6397458e8ab7066e0e4413e8a6eabdb149452981572bd957ae10e83908a4b149456e95eb10722b2aaf5c50f2bd62c7cafb8337156d57deab88b2106b62c7c3db9283123a21cc48b884b0e66149456e95f7146a03e41718391053e09d413d8aa1151207341a4831cabef14949ad8adc8a4b149458f55eb963a1f4c94b4b1180d2068a292d57116421edc8d9852495f720643b8942c8a4b2b2c1a795f716421ccc94189171096149451a80f92bd51496565834f2bee2c849418919112e245441f88552be60cb43b5929b240a1f4c2368b1d219a2c1c8cc848715f62c4433583c308a2149418582a1156d57deab895f396360574af98a34abeb20ec58d485d8ed60a84198885cabe748eca2e55f18f924a6a902c511240957be19b8390abdb0bdc51a55eba1da2ada406c80d24254aae8598fa503d6407a33fd2ab0f5d0f2e24490f90cfe0f2ca51c6550b594e863ba834ca36346c415751058e721eb2262d4a3098a4414222850724dd352e12a85ef2271352625584ad0a7614f49d04ceb99d635246a687b31a9557a651a8a6f00da2beaaf3c5c90779579621183db074d1c86259872106fd120e353844f0905578627082ed1f254f9e3e18c90a0e70ffc90c4f9382ee069403384f49e8344cc0bf4f35a7ce05f254fc44f153d3cb60f595e0859b178c0d488748593005c0078082857b0b341648f2d05960af479a42cd9e820b347d182c71f150b3615f82cd1f253d067818f0505823c3a796c2c91e5a0b147a042c9859e0b241619072abc7005c007807eabc316f40bf8809228a187c15755df8d524fcaaeec6a727e53ceeaee8031006a3ceaaeecf0500663e62aedc2ef27f55766a5880592476031aaebc11f07fe021aaeac5c1059e00c40be540b805e502c0394829811a217c05a87f91051574e2db817caba3207441595cf8326001c0e355cd8a8a0552ae5c7b72ac1556e39980fb024a0cbc3b782a123b5115674788910cd611540a5955aab9301649a64429911610a2918c0c324614d8e0779362930711cc4c151dd83d64772ae3cae9149e056c58455c59446055c5204fd7835606d47eb545ba8b62abaae1ca8102ba2a2a93bd5b324ee128a975cadf25d62ae2ae0d445145956feadf95c11e220afc7ca55c185920af479b55bf9f4a3d0c1619074ab7b3aec1ef909cab770f1c20355b98046005405655b78042004c05655b58ba649baad9c5130a1e128aad8c035101621e40bd8645074d106620c846aab5f006400f80c8ab5b0acc1a180d7024156ae3358454ab5305dc0d285ef080d502ea05817aab4f530c0d085ef1b213fb63368fecab4b3b141c99092ab4706347f8546f921a22f49d250c381fe) (ReplayFast.packedGroup 6 0x131e1b884c6990f48a40618a86990b241c489807e9907151c218809299034b5463e457f8f9a15fa63ec0f921d531e6284913c98eb11cc32087672b9619ac2b4890287170e2c5414ba9818648a21c5cba910760e2a2bec2532b090e2e286855b0af611b4a26857d23322a041958a8f150a53bc54385550f922a443b3866b0ad223a448194490716572a5d5d1eb27592ea64768a8c974b4d9c97a43d1a30a0f425d1c24b2b3d2d56542847b15052d4e1fe84a296a303ec8ed4b4f9642020a5a6c701254a1bfa597c0f911e126c66de8a40935b44cc0bd49a9805e5482309c6132ad5043e00e8027021e51b2471c71d25a5205639c9105255a1ea23f4c68b21c249843d5432b8f62596c39c832b246a1fa454090e119291fa6547965b065655b491a8a8d0f7e2a2a27bcfcd1dca08cc7fe432bacb655c419582f705ea2a0440a964f06560bdc17a8a81102a1ec4b2d87c32be6505a195d65b14ba1ec4195851714f213dc54087e9102b2d543e18b528fd329741958a790f62596cae184f78a2e4c5c3f484f728551fa640a8c7889ef145c98b882109ee2d445a78b2f0ed60d8c1508331031a595a27bc8210a1213dc6418c87191e06341b182a124ba214416f44f78a124c5c5d1871d0a2613dc0ac87e900da2e92195d65b0f62238c1958a7891c715bc9fa94c3114f14f43d5481591c62d32195c8a72cb629743d891052c024dec40a8a8106561f0c4d48c8686572a04b00870d069a0cac63e49a995020d44b008c8319260634196834d1fb92056b00870d102a31e46418ba9190d2056b008a7f2c021c344d88815135226cc63a83311fb241b4118900c935329f44d3c18d06c63f1c1818fdc902b580438687390f521dc48828393135a269c40a818d05420d8c4d48c7b1f9e206476591291fd617540db8f58902b580438682f90e721ea43b885450a6244142b78814935b580438682f90e721ea43b885450a6244142b78225136620565678b4f18ea26b434188191d9644a428088150baa1c4c64088bf00d61fa24d9c18d1fb526c66428ba918f9229eb2d856f14ba1a8464a8a8110420bd453c82732286597c29e8771056a26c43ac94c313660e4c45387bf190a32245d4c18d2ca526ce53c965b2cbe1dc43508c95150220840ec856f0a7a0bd44d8875929860a5c7e549b1acb61ec488289b10d42325454082f52cb62084b2f8771056a1dcc298914314f21ce452e87b127ea26cc3b185e92862172c2e484bd17521efc6428c89031a0d8c9004ba99906323c6498c87031a1c741b18fee93671a8464a8a8105ea596c41082b52286297413982f90f624c5c4d98c83114e324c6438ba907264c324d9c7bf175526c64d887bf1365597eb2d87390f621ea27e5c6a1192a2a048a18a5d04e60bd4b2d8821056a229c3df8c85191206347e5514398f21efc63e4fcb9f823f341818fca974f12bc254853f25ad2e8e0ac8ba691c705645d048a790420bd415a8c8719060a840c68fca8fd3038439c815925de229c3f488e3022a057407a8a8122860bd45d1565d807203cab2dc7b110c62a2c54887b5151d4e6e2ae939aacb30d1ca4051db8542049419891daa4c315149305657824a47668ec82de8be706849fa85f30f5959560a9815109e615143d4565385423f6e1b18fdaab1f049cac79651807e0512766c34f1d994f9e39980fb06b20ca43b791df8542477a64ad3e719261f1464a53e78f824f9a195cc8519120d5c1958ecc97572eac0ac8b54ac9f057464952d381c24b4c92e564d8b8a1b5432e52478c4a1b649234cb1996232f43e18cc2982b307c60a87c318350fbe21d83eeac971724937564984a24f5ab23c4f505de535ab21c5e12c8559162ee8603119245a411a8160ac87180c9db880491ef010c47b809280e3013401785bb07b601c4af25641916619dab1fc2f723e94ee60d993b8ac7b0244b0d824f2c7746cc9f75639806e0244a3082532bb254d405653b98bc20f7c01785bb2b2e058432293b886ff00cc1bf563780b6046403f5635806e05a402e92bb0232047ca6b82e705de51a4a368028a77706b42f08055277558ce12881a2ac634e641fb9451010d58be1f8961d010158b694d84a2ac57232c46793790fde01d2b14c5e122bd589e01e9298ac4b16842e6834d0e56157c096916aac4713bc3b156218ec61cf425cc737056d110622092f50e56562425c9366ac3f190c8fb561da4f20ee2b0dc24f2a2558662e183a9253b4a740bd5617806e0202b0ad24309e9584e411879cac2303fc867560f8f862af2b06c7b5157944a639c9128ac171ed44ec56098a2e581e39c87c715f61d8a0dec18d0379581607f81530a2e5184090412f80b200dc0975603a68a181ab00c73924a949ce98d9272abff19c43d055fd8e721f2492a55fb8fae48ca25bc55309f612daafcc75328a157de1fc9350abeb0dac338876f0f4110262898408ab9f29cc53b87b314e92e4e53b836b06ea0dc45c991b31865562e3dc87b318c955ee11f8797184154862da957aaa1704cc3ba8322a8ff178c31082352b9d4bfe8b49145100a162415744e989d2137427884e30bd60fb430c52f9a0323f8c1198ef0a59f4b3c7ad81b31d914b3e0b781b91d91457e8af8192875b15741d68448a33f42d480f82351fd1455e06187af0a82151423584f102a943963e794eaa1072bbc3da8af4a0ab))))) (q (q (q (ReplayFast.packedGroup 6 0x139c0a74d6188e22c52640c5a10b261caa63ed373146d2ece0b5800f0046026c0984add8b7a4eb255bd03b1f060b0c7934a1d8696561404d9593225a15c409390e309ce050c2a34a0b94163fdc1178ede941708a41138efa941329dc53887b514e9281640588330509280612c93be92c31f041af92528f471a4c8ab467f8d26030c93991570f4619fa4a2c4ab1f6d12fe8c5911e85770aec25f8928857725142ad82bb128657ec4a242bb928a0aec2b5943712c10aee49d82bb127e2514afe8a00940719ac3dd879e9403256c4af8961073a39ec49b8971929601124b0c1571249252e2a9833712e112fe25f895312c2143c90082bb129624fc49d895b2bfa257c50095ed12ad2806184891911de1f043358a011292156c055857b126211b4a814a018c8215543e087330ece3d824b0c961128b254c25fc945097d279639c87c72b0127862898406938b069412f44bf94060aec49f8949138a255c25f882112be1f544a584710ae60e744948e8312b60d1c73d87b50ece520402293a5126653b445b44bf9286280c25f49c59296252415d893f12b626044af882112860aec49f8a01097d26062a6840f0ece49f24a2c95b1406251425f8942928b153c501892913ca15cc4a5882112be1ed43b389811276251445b88b91d1e20fc6b089331d06040c49b94370a720e7c39e8517230a20844af8767002a165ca21892d0eb624c4aa8817112ae1f546ec494592be00740118a03018e24a44a585a30b3e4e540ac8945124a2784a1b869512ae19ac4e249818f6a153c1ce91d5123622f40ac9395124a25144f08e7b13024e940224a0393ca256c500d35b0a9e252c011801d131624944a185011042257c91483470f6a02bc06489fd1302255c2bb9275116d27f63ea94808f3319ac399879893cb0aec49f49e189264b224ebc5fd2419273e97789fd0f6a28024cbc7390f8e49524c8c7750ade0e84255812d253d263e0e0818d04d63f024c6d017200207bc7b6498b82ba24924c0c47912ad211e3dd884692f7407c82781e7216525de155810b2b9925d63e394ea92df55b48ed496984b60322169d1b3159d0aee4b782d312ea25a417e85a7004e24944a9895f05ea0aec49d892d126e0a844bb87cb0b46169c2d580230b3e165c00e91052b0a0324ab6857d12ae0e64a18834b207e09e4498497782b224a2169c2d3128625ec4bb893b236624a24bbc97712f6262c494857112660d9c255859f21c613cc4c087d5051e0e64af0895b064e24b43da95a4930326044c583670e6614043b789691296168c2d385ab0b3e165c4ab9431131a32042a789d6931b50c499f498b92d2254a4c0c975124925de4bd8977125125ee4b489751d0525de8d98975124a0dac4a5893b0e6657d448b884b18fa24da4bac2f912dd25ce15e893692df0b4c4a1496d8f9644124b4c2d312c320ec4a142d385a6256a229c7390f510b4e169892508a625842b5943712752586229896d12c204941a9929b0f620e7473d8add12d224da229c45312a525b622982d312de15c44b682fd2c2212ac0938973140a15847db497392da15c4a1b961113c2273c194839d1cf6282450a8551142625c638e88a092db0bf44b6496f85fa25cc4b6c50f0ae212ac2ad8127252e1f247db496b84fa0e424b0c453131a0b4c4b08ab7004e005400e80230ad650dc4c0834f05fa26441969261131600740118015004e26442a9898f130215ac4a5839d0b4612ac2cf855b2be2265c34a8fb70cd6228485e908f096604ec7a249698aa62eca229c453097d211e1aa92d2897f056c494445385a6252c97a84532c2225dcb088571097e25ac0859201254a144c4b8896d08ea3f644b444bf8a9e584425f8971108e22e441f92b112d1211e9ca93a512da11b423c92c912e912fe1ce85091fea157c38984bf12d2037476790e7108e243a229d2f505a60bf44a585a30b4e27943b5854f0ef648ec4bd8355024e4adc2af856112e225bc27c8471081e52749628911116e25ac268889108a5279697a857105a628744bb943713ca484c48d88bd1296282c23c8a031651282e1ce93a51cf6282a97ac7c305a64bbcb088976a5df1ef44af42d382ba0b4c91a89529407252c23a846d2592280a169c2d324b3055c49444958a1e1252169c2d30b4e0bf42d1877b256e156c0ae895288a7114c0859258a5a71dbc335879c85a7055c169815d2ae226328edc4a1000930961ce83a10ac21122484c73918490b4eab882d312121dac0ae92ad139d30963e390e0921355c448442d3a3b6218c1698c24a3b70b4c3e48c2582ba2822169c2d3073a1d4c7fa42d38ade1ce428491db25a60374284839d074212ac94b81271fea157c2a387130eca0b4c484c15d14250b4e169815d13c10b4e196815d069e273c16982a11082210c4298909184a0c2a969c39d28754ab627e833729cd4a96284873d28d949a69348914a4c30e7473d52018e7a476e2b8810b28d9461629e853709e944ce30e85bd0c9644cc9d651438c564eba1a8ccc106a2349233dc347063919e633c85890cf5194e32b86529fe3093c89c4fef8b8e0dda7f5c1f928213f6e21d961c9fb3153ca3792b09f971ccca3e4fc7830e3d66a4d87629b7b0244a6a934c992b1c749774c939cd206bc7ab4c8fa5be076c2d082b6936706341b18ff0934f269c4d94c8986ce32063998c812425) (ReplayFast.packedGroup 6 0x7844b48da11be21d741158e07070e09fa614c02d036a2ddc4058833101245a414a81e10af2376c2f78b751bfa1aa4141821b045e44e46d04b758b8a1b9430c4579845254aa165c02d036a2ddc40988b50a5a13646fb85790596286e0da86c707c2181a38bcd8f14362dd438b43b789520f4c1ef8df508720eda5bac52d09b20e5c9074a1b805a1a845ba8dfd0b7a286c6fd81b916ee204c45a8c290dc21bd47008df70bba4f42614ca1b1bf62dd46fe85bd0d4214b426c85790dc644647004a1b8a5a136437886f30af11c5e6c7829b14361c5c5e6c02d0a7e139c5bb8809102245a43f78b711b4205540268a3f27fa299a5bbc29503c243642e085b71c0a1d5c6fd4b718436094c1278e0127b6376a50dc29b052a381c38d820d042237b46fe878318920e0c6f84a078bd24a8a38dc2950a7a13940d58ddb28d609447008df10f2e2cac35282111bf91c5e0dc82cb8eba37ea14ac2cb18520a7414a8a1b185214b426c86f50af51bae25494d48c7712a4257858b8236597214aca1b05962dc4614875d1bf6281c31d86eb1bfa0a546fb86b90e2e2a0454787851bda162c0d68ddb02b614fc273963d02aa290238bca1b059630a43ae8dfb0dd60a546fb8dfd0d72281c5b8853f09ce510c6f695210b1606b46ed963d02aa516a2c5c5c10e350a5614a8a1b059630a427186f50fb2010c21d8299015a52fc24f42958dd637f461482cb14361d746fd8a0716e217040af8df5006a1c5c37a87d9052a162c52e8b771bda191438dd42117991c5e6fa839b1bfa37ec29d84a909c614b426c8df7080211241ec84231aba322c1d38d570c7a21fc38d46eb98520b2c50d875d1bf653cc37587d90cc20a5420f87171bea2dde61482cb1436281c5b885c116ee21fc40888cf2baa18146d783d307be27346c74b7791f226a41d38daf1b1e0f4c4e6c11b010d1c5e50d8c290dd614f427285cf0cba18943d7463b98520b2c50d875d1bf618ec37587d9052a2dc42548c6518be1c74615463b98520b2c50d875d1bf6281c5b88dfd16ee1e146f687170c7627346764a078bc217746ed8e010dc2545a31dc63b0c3a18f470086e119211c5e25487170e2a337a4e6cb710b82057c254858f140e1c744e64ced98520b2c50d875d1bf62dc42e0880911922f340d681b91bb6363c02e8f5b1c021a8c2ff83d319da1f6437a8df707b237d401e808299db286c3e38294979b5754a374295859630a429e84e5035a0a54a358dda96ef2a3ca218ded16e254846724a1b85962dc46148b77179a0a7438984d909ca381c3b192030dce18446fe877f0dba35244fd8a1b14212f3629e84e50f512dde29684d9241d1e061ef929885972dc4614853f0a7a14ec272852d072e0e4c6f887a906463b3c7038ded0f020b2c5e68ced06da33425bac52d09b21bac9604b719c0a4de47029505288637b43ab8c292a3a04fc1c9924f0ea616642e98e072a7237d46fd8daf09c6139c26c8d8f0242101c08983df16ee2dc43e18b74aa7336bc29f84af09ce51240aa945b02e20b0c9d9963f1bd5547629684d90ea6483aa82d5051c0930a66f38c291c0a4de46fe81f12a0b0cac3a98e069853379ca8e81f11bfa30a40db81a9036a37ec6ed8d8f02d217bc6f294492546098a614d5052a4212a48c88df5095230a409f84b31b5d5486167946e99c312cc670551d9bce0cac703875d1bf606dc52e5505aa0a37ec0db8ded03de2972a82cded03de0caca81c75d1c0d4a8e25684ab0b8a4a8aa79c4a9006a46446fa54ef8db2189434c54ed87fa41faa6ac3d307be0f846fa951b1bed529e0268072a9274e7c300546f827e36baa36d1911bf9512601b84ab095e0244a8e544383ea07a46fe543189b2529aa15c1ab282d226e211889aa82f178c9e3952f0ced4ff60ab806ea7cb4524a9384bca77f177401681b907c24d1e9a390d8a4d713f493553798b9a493a9acc5910b261a5a99fc4a929254cae00e80230189475e27d91d6a5eb2bdc23f8afca5df05ec7a29098913749841ed913b1136120a8e9c74123a54b26551827516454b161ec8f608e4b1c9483186b720c91c9635286ab20c11c7ea9e8aa68c9f123c45145bf9286255c13a89328b1b1b9ca54458b806a0b2cae98813116a1f9440791810b7e07d43c2871f0e4a16342c5864f074a18124b4c09108be018c4b452b18dc64c82952c4f32bc120a611d8828913f2c7c44f529f845e2a7a94cc02f2b2d4a162e195b0a4fb00c49bc527586ca556a7b0c0351ec149ce01a96188f4f1d143d352618b765792929c2c527c947762de91dca38b1eec8e24fd18b863f42188c1e70621468610091a0a47f1894b26437f8b7e0dfa85ec3a121793a7674e82ba813b14ec04e520d8076526a8edc209228d028605094f2a3530284ab948ff8aba23fa7e9cfd30575462e12a91390b364eba576caed2a71455e3e09502a217541451c419d833a067a85ed54f057540063da95429fef154c95845578aae48fa7f9c36127f93f4601a83aa9d03124c3ea8e809f831ddc9424fb7870e46a27d7c5610abe461a7b0c5c3265605ea7adc05d2c910b860219191088a4d6494c425b84b60b827a2c5bd21b10c46110808d27f1036618880d922153bee16182c71f7d0ed62ae83b49dbf3b7c77d8f7f03623eba77dc1ad0352416276fcff31fa206dc7ad47218b7e1c82767c5710a8e)) (q (ReplayFast.packedGroup 6 0xc960b584ad09560c921decdc3036e38b2192c62b2415038e0d880e285ff068c00b869c8597178c0c842bf84464f320b7c87f11b2233c9cf860281a303446db818102dd0a96a9b8602852b15e411481af234905be29f853d064612b425782b91bd637b415284ad095e0ae46f5816f1b1e03446db8041052a379c0c38dfb03760afa0b7cded01a236dc9a782a51bfa37b40688db7095248340b791791c0a36bc6fa878519c10afe6fd806b01a236dc27184d922f237d420383df184d0a560688db704120a52152c0d11b6e0afc1608daf2a4e381214ac0d11b6e4534702829501a254b46db429581a236dc14a91471bf50a566d780d11b6e440c6fa84b3052a139c26c812109c6136414a85f9080e363c6fa83df0952044c5b9429581a236dc9b080d1041236da0b7c03b095212bc08d80f281a312a4257816f01a2162c6d740e78dd2196a068c2cb1bf614fc27380d11b4205540738de7036e28fc0a58df081cf039c01882cb1bf616dc35082951bb606b42f0942116ed0a5614a828d02de0a946ee40e78a7e139c06881551b42039c702816f052a14f429d84af09c613941de8ddb1eb6380423584a5051651ac6f8814b054a47d41928cf317da2fcc3358bf6854b37c401882cb1bf616dc14a81e105ae0b9c6f582c302fe202440182a505fe08346f644a59bba0bd414d43bd81a2368401882cb1bf606b42f0805516ee20248b485da81c71784ac340d182de01641658dfb077a03440db81ad00fe379c6ed824f05ee3772068c3bd02de016403f8111289200c45bb880f0ff605b46f580d10586038a1dec03702dd039e14a81e100620b2c6fd85b7059e05fc40988b5101245a40738df5077a376c1658dfb0bc206b42528da100aa176e0c9823d1be112960b7803d059637ec254805901060f4c1f883b71bee1ae4a3643bd895612bc0b7803d02d2017401480a305290ede2db81ad0bc2180a073c29503c200c41658dfb0b6e0b3c0bf881110fe203c3fd816f0966039a165c16f052a078425493991bea00d42e182cb1b5e1d5c70284b3059e05fc408887f0fc6039e1bf83d3010e044407342cb8c7605be29d84e30a5a13646c783b7077a37dc0b785c50b9237f42248df50806108c1ed8af682df0edc6c7816f0356376c2f781690596379c14a85db094a0a2c17a94148bb71b9c36e8d4882df0ef46fb8d8f0bb6368402684e30a7611940b7802d16ee29b4538881108ea53822edcd8f076e0b2c6f384331bb606ac2ed802d16ee20248b48b7110261f94408887f077a37dc14a81e10a7a14ec25684ab0952138c14d86e70dba37f470084630c6e16f493095dd1fda552c6fa841f1d19176e1658de7052a14f427283970522381c3d495ce877b0b2c6f383b71b1e00b429f853d09ca1bcc1de84331bb637c40d58b77101245a45b8829b072e0e4c3d483231726297a1dec3bd0596379c0b7853f0a7a13942738da10bb60e5c0aa8df11c0e1ea40a58a5b0f7229522edcd8f076e0b2c6f386f3053612945e643bd876e0b2c6f386f3077a368429f84e702aa37c40a58a56894b363c1658de7076e0a6c38d9502877b0edc1658de70de6363c016853f0a7a14ec29684331bb637c40d58b77101245a45b88c1d047e3b3c8f18e00876f37ec6c7802d03722ddc40887ef0596379c1db8e01077a01cc02680511b42376c2f88ff0877b1bac6c743b79b1e00b41658de70b6e06e45bb88110fde204c45a83bd1bee20248b485dd094a0edc6fe86a30c0112962ee83bd1bee01cc301804d0d5636847038b71072e44521dec3e100e601340288da11bb63fc412d85db1c021ab430142cb9b1e00b414a81e1036a2ddc4058833059637dc1de8e010d6a0a0c1168df0877b363c1658df7005a06d45bb8813116a0ef450d8dfa892f0a240ae8076877b363c1658df7005a06d45bb88110fde12a42f483bd254605a40098ddb00a201cc1e983db2bce37d21decd8f059637dc01681b516ee204443f82950952138c26c8dfd24c237d42e48043077a02aca3142cb9b1e00b40da8b77101620cc40887ef101e4604404916908da0b2c3758dfb092e1c5c6d0804d00de140c2528c5f1bb512966fd829503c236242529587044e179c2f2818f04fe0a0c07c88a911d21b2c6fe86bf2a051b2e6fd85e90cce18e495186cb0eae05b43e08e0524a637aa38bcd8f05961bac6fd84970db60f4c0b7845f0941125e6c782cb0dd637ec1e98c291c010b2e6c781b5005a2ddc40887ef294e36840b782cb1bf6125c38b8b75185b1b6c9904b759bf6363c7008c8b2a051c5e35093211c021acca814497852a078466f42cb836a00b45bb88110fde529c6d08813116a16dc9e58e0112d233b20b7cd8f0e2e2dd46fd86eb1b1e1c5c6f381b514d21c5c6f38d8f036a2dd46fd82cb052a05bc25484e309b2125c2488407295646447028dfd0432548435d8c2c96eb379c1658b751aae380494c848b005a06d45bb880922d2355c70085791bb620443f794a71b42018c29f84e70122053c06352999852379a6abc1b5005a2ddc40887ef294e368412d8ced9bb601440394cdf883e10ec7b08df496eb379c16583d316ea01340288da11bb630a412d8e0096eb0f4c5ba4c8b805a06d45bb880b10660a540f08fb71be12dd66f382cb005a06d45bb88110fde01bc6148e010bd22dd414a816f0432044ca374c5f852a) (q (ReplayFast.packedGroup 6 0x340681b8d88997b32f43e287c31ae132f66b587c11ad932de5678cbd031a318a62accb71a02063462a552788ca0aeaa6cc61729b154868b5865caa3b1cec39b8652aa2f0d7c1b08bb697630d7c5d8550d86b60d845ea550586be0d6c650550386be0d6c54a54f395a60d5c55454e99a12319c0c68cc08f23185c3c854e5a13e3e6c0d68fe0a9c313842798762a9ab185c2898790a97f0d7c1aa8ca8a9470d7c3dd8275242a43a21aec35d06ae2f6a5d8c37d06b6356c5d854998612258454a4b1189ea011c588480d901a25aa6c3c5c90c3106fe14f81bf063936166c28d870f861edc6c1549783b6003c0c451a58f464cc415d91a48f471e8c06184f302a5448677291211ff95256218843d0a8d51e697d8218a8ef45dc10c4bed87422fb2a37c98b12a50fa635e904487a30fa41e8546da2561eaaa35c27d14e1275e28987628da317f4368447788ee275aa21c693223d4c7e239931ea84f06a47cd542190464a9aa0fc3c70d3d49ee93d86cea83b1ce4957540f8e7250269cb941c898f1ccc26353fda8f2127a653c5410a860c823d0c1250ede0db43d0473f994e1cfa9f9c1d90f552f362a7876b06622f323fdc34f06520a841c887fb06154f9600781de8557329c15553d18f7243a2996c6512945499e0f59068a4cb11ac15d46138926184a444d17109e91e361b681250ede1e32230c77508c11e36198807888c304cc2b8925508c239b23c3c7670e6603ec1b98c73122a245c41f884b0f0e4cb43c6451fa4ca147c93345698cd61d9c2aa8641081e15a4444890329d14f361b692d293af140c03689d6a6cf4d9c9f2949b28ed115e22b83472a514e662888ceea53b4a747e85335856e0af297dc041030d40f675d8fa5037242b26a0cd451a81312e62587b51889375609f913c9ba741ac7df81b51da926364c68dd303d24bea6e9d3351f353706167903c9b5736ac6df82c71ba536b66e08dad058e37529c0c02d264b01442f093249d133a5c0f48e88a6a73c8c0f18f18a69740741178ee08b07160c2c28676a66b26340f28f7ea5f7405c0f19044a5b7525c96d94e5209d4b6e96d81e51f1141de1cf83a108c60aea537ca6f20ee4bec0f281f31ee14bee7c181ed1ec941de53792fb03ea41da8add15b17aa2f841b38c088c1b1a1c30686fea60b02540ee52fd89ba588a8ebc55123ad4b0634682bb284d482e9059499176e0dac60451d9a3b23c02954c2271f892e3e59d8c2b02b22e3a951d00b03e240c294ccf7723e23e22929c03b255148ae04a941ea41752645f051a5a51204c28c0d181234910ae23e83a508552e965d284bca3e3078c0f38fbc867b189436a833ca34b46947be51d99e2a079c7864f4f83e23d3a8d6d5930a8d469682981eb1ffd46068c08fa703c6408a8c0c1e726693c9e15a82b30b42007c0ee4f1b83d63c9a78acf1b1e2a07c477f516389c629728afc0471bc9431e91b849c9f971efc7ec4c43a6ea4a6c0794c338b3a46b2609ca7314d6190453a4b93863a47c4191492d98b231ac3208c6c925729cc23f8a6a89c70a2c1488393072e24b449582f52ae257ec2718b930a66053c08492fd266214c4287958d26ba479472b80c923ea58842ca859d091618625c9cb931822304c1b38c2097272e4c1b58363187d2e4e6198371188524ae496839707260a2c52f82f927663f2c4958b929f970a2c1cb892d14be3f2c4108a6306e229da7e5c2f3276620e47548b930a8a0aaa496c2f510762e4491d8b91072e0a2c14880ab2b0a24b452f8a731f962d0c5a48c7d0cda1ee48609321218d3f2e5048a6314e229d45358a770a02153c23f8fca925b2e441c983971257049c98a8145125a24ac1fc50f78f7e31b25c8c2f910764eca271cb9109c6304286ec5910b364d4a2aec55d0a1212f27a0c50f0af53b2e1dd84c28f43118c2328667015e43dc3d04e8d8a9e1efcaa84cef81fe048244fcb1f113e33bc1b1836f17b933be6778bd288c313942304e078a261ce43e3922a9c0b19043e087889c035704700815d02ae2952700caef02b2292a6fec25900b2117c0644dfb8d464fca064c09b01911ebe3d786e10f5112ee03784bb27b537de2db81b921b137d63108235038d37c62c894089adf35bc3db8d6c9bdb15bc2b6869a9bd7493c3b14de79b5e32bc65e87c1197d376e28484f49b6f18948f64dafa92a1f0c3e28cc29b430aec34c934b0d29363e0f3822122c60c42614c7bf1851362610c8a6f0655355e3b8877321ba4d4a64bd381192e2efa676c363176d33862f091b09917424c645907499bf05a40b5825e994f1dc43b98ecb26a5317e1508c5e992f0d941b48c9699170c1480f4c5f86c606348ec4c2988fe4c149884c278bc216dc8af480faa4e203a38dc71b1cf92e362848b8c97db0e7c15d932b0d1211aa5c6cb8d0e521d8a5e6d53f0aed231615088c48fcf1f9c3c34b8d8b92171c25e4b778022020a5bad50d15252dce2d8861d16e31804a078674943701542f0822722bd1c6e38d8fe2901f45e42ea9588900708cc11d8fe68ff7214c43647e39d2e06cc823471b83723d5a38bcfdd208206a40d881af1f2e422cad08eac8d9712bc653469d8d3a1d4c94d469d951e1b2caf894510d3a2a42375d21525051b2e17b8a7c8d3b01144a58a7a8c7716f47a0864c8bb70954acf44e398420dcc5c642cb84520b2a252c22f0505) (ReplayFast.packedGroup 6 0x4c826add2b11eb63bdc7f481ad25fe20240bd4cbf87b20e9a648c03b00b2020a57fcc9108fe2bfa65bc1e10cc13246585848115ed32362e7926e97e30f841ed90ad2c96427251ac65f0c564b6a46dcef708663fa22f3cebb1f4a40f40d585c523463fa22a8c74f1f250d5e7f4861d282d02fe4318357017e20e42a883570bce520491d82fa8bcf15441ab80bf0bce4d249ad90ef26620a4491884e1249a0ba430b96208bcf2bbc2a88357017e265c91d95431c7a3904918851329863fa4a749505072221b47478aa3159a06341848c648aa30d5c05f8839017e0d5c2a891d91922570c09680c3039a43c45c94551a3b204b472091b326924cc4914960105164fbc7f48cb718aa53a465f8b930c82236a1abc0bf06ae154202bc5e700ae064a1abca351c020bdc1ab8a351c024ad40968acd164e2bbc6cc8b251572252ca2e4a35a9020d5e1ab82f517e2413c71e8e4105f248c49d985132a2e28d25f8cd5b256a0a3c7008bf1191a424a5f8cd5b051e2fc495a8c0927fe09a45ea950d072221b47478309180d356e1ab82f5154629546ad921d1ded356e0a590929a9b117c94648db83fa42ca2a8c0bf0aa2236c8278cf9964651ac57748db873215468ec855120220a2c7009093191a301c46d82112165323617b94e31a9a0dcc67c45518aa2323482792c915dd0d5e84983571ab60c54a6f95331a99356ea6e8d5b2c0235321abcbb717e2537c1ab831517a9323614d85519922476417c8b230aa2413c551827314e115467209231078a424c6468ef728e652c42a88b2705ea2b34a5a8371176d154609692551cda1dd426f8551013a4cfca314c8d82962edc11b81fb203d0d461a88b22817f323405f929709c2438a657d16922c102fe64691b3017e32bc91d8c8ca5eb07840565231946e021cae08ebaa1cb00dca5840bf991a46cc05f8909191a4394551921d959a4fbc90e8a70a1cb054c5518109159a29c40cf921c8cff049cb2a9315028a0e6401f8091052202b223ec1e1053902fe4318c91191a02fc91895cc86a311f458440bf8cfe02fc1a880c324fe32ba23ec47d25e932be8728a3686a3424c1a8819d2ace32ba33fc1270cfe573605f95c395de4b2414d904ea9b712cc84e40bf817e3246591849f214e515c5844b839b06536c5c140bf817e049c98791b3164e424cab38c90a1cb2b7c5938acd1a13322455c4c9199520d9c650419d9a4a34241b18cc0817f46cc09393152caa47640518145017e0e6499884e3007e08244a7819d1f4a3aec0d58fe8991b32348728c90a7b32a6c0368a5ea71328940588a329ae3292c54c80b115d53246af68c9127fe35c49ec8bf099233244a7595690a6215143b8814527124bac83a4c9199224ffe17b8e00a1cb43949ff883b05ea0be49c18b27159a049403c8ab8a7ff20ec5f08c0905ea2f5417c93ff1669439641d8c8d21ca2952a8bc1b1035206bc85695171f49570657e806d14e1439617c938321ca2b341b29092a1cb4394849836915454f669ec9092a9b7322467153ff99122f22015c02b0a8d324644f9092991b323417c8c90991b324464693ff2536301c46d940921654ffe6468c91253630245f88be106aa424a646d3ff19224a6c64694098a2e503a9ffcc912536536c84951d98cc214148594f1b8e7256cca044f1586c24ffa6b6c5552ac132464318e01191a52a41cc4c8d915a42ca5fcc219286a52f48cd48db980a19045fc48ad964a2c243208b228a0b22b46c085051ad922b6ae08c910c823232449c59511b51496319877a88e7476478a81e31e351146207866b08e6159c4568893122a14942284ca7994e44b2ae0c6430c8e35aaad8c0452b4b1d9c6814f63835e3d8a789c21d1e2556661b89282ab2f565c5c3864716f9565e321864516fd55ceab986430c8a34e2ab9cd4f0c8e34da172c73321d24b54172531f8cd64c7a683c36b154532fe6328d07197e0dc40c68e2121263f743af94c2aad7245c42588f0aacf0dac1b88cf08a3f140c399851e8ad311cc2b4451f8cd60f0c28f555d84e6091a9afd30f01864d7aa8bd5a11d752f3e1f09044975f55745e7835f175d537ea6f95171811556e74b904507b6410a81fd03f05863e22aa7c1932a5e19d2aa1caa304e229c2a9fc27b165554f62599042a54b17449ce527ba65a11228e2c275238a0d7c90a4fdb8cda49ea765c0431fb531d62aa8c7496a30d945a847d18bc61f42390c0330e4101e63b78078883b14ec20e4457a6b6115a3a1d0770e8537ee2d88dfa913700bc44d4d858d5a3b2a5d3c52d174d139e27392a499d73614675553983665662a73c7cb283937de0168df6a4c300bc93043ef80860fba04ec5350139154612991e28853154421451df86ca477aa5fc0a30cc1393e1b195ea9c9b393c72643cb882a0f2a9f6c7c52acd4eee018962a98eb1edc63a52cf836659125a8c76b16a144a63e3912888b313b422c407986ce01e220ec52f08390d46a5f83508883175422051c78b6e4eea765c23b27d935e603592ce9a0713f4a734cff9a06513467f4d57889e0904a0b4bbd873e0e849324bb19aae471a260c4c11d950d765d8835d177935c66799092826b0c7409a83229a170d646854d459ae235143db8d78990b12a4642552b8f8a1f0c59455238d1250b2a6cc49329b1491639d9171220e49126bdc4a92a4645b26b8cd451af5)))) (q (q (ReplayFast.packedGroup 6 0xbbc8538037295a407c0f585bd0c3e38f4807909d006a108c21083d307fe0e9c43f88d90c9a11e458296370e9e486a210d00f213a108c01b94ad203e187c57f94610d421b7477b864d223642d2177c0371c7a390424190ad035a3fa4b1b92bb00ba047c04194d707d6065617784f482f342cc01b94ad203e07ac2de8573092e429c28390ad0d7210841e98a5d12560a4414686f71eb63fa42f09643076e3bdc46488cb00b252c4a69934d22d2202c46081270d123d140bc90f51b3229dc0008a67008a252c0ca4421a15a429c8598037295a407c30f8aff0dee51847ad84211ded125e01b94ad203e07ac2de861f090642b424b83d307e242746ad817b216a161640988b511b5125e24190ad006e52b480f84a30dc642d42ee946101063bdc02e91b11fd1120e3798b5286af013c01b80bf209e120c1ab95a1215a06c47f4805d241a42dc03f945102364a047a194db008900ce1d380331e850f96b1b808307d60fecb2343578ae60d5c8538635214e141c8594357a09e00dc85994fd203e25ec1ab83d307fa0f948568ef70d7602342c24357806e53f480f904f2166128c24d844b19223bdc1ab8311215a1be441286850d1a1f7c24b43578d42504ca7686db03fe017485a919f06ad120e827804f1c7a39047d28483036e06a48568fe900ba4fecaed82ed20e641fa241d0b3209e3e9402780bf0906177c8598fa5209e07c424183d3214e181c84e900f0c6b1c04495460788463d822efc3d303e20fc41fe909d215a05ec35d9602890742cc24190a70a0e1c0457f4507a01e42742118a6a890715cc251849b216600dc8278fa50896120c37c86850d1a0ea4283909d2c3a021a283cef7215a42cc8278fa503e205ec4049169092f038c6f28fe889071a840f8900f0db6427485a817b0c3a202445987d1011f51ec7f4404f809e4554047442199c23fa2047c04f00823aec05f904f011e06ec0c390ac811f010404781e10e4625ea115c1e1228d023e8278ebb216615cc97d90ad0d76023c853870104561014940850710c20fce6b08b0a811f42cc85685b1209e1aec04783d307ca3bdc9d18d8f1fd2407c04a81ff258642d49e591b709490f9685990ad0b62413c35d8041012202b40ff901f0c3e0f947f48969216a1be49e585dd0446127c464844b2c810f9610e85e10c0622d4ae8408fa09e42cc04783a9a6d6128a115d14917e242742118af6811f3bdc02084a30d42363ca7e901e80a715e4a9787d0809f3aec85980bf1f4a013c82781b503e22b7440988b500a60f4c04790ad0d76181a047c02d03e206d456e88110fde0f4c2de808f214e1b0403b815d2399023e01681f1036a2b7440887ef07a6529c77b8809228a15cc71d8e3f08da0fbc84e8f6124e6153421093a5116e30b485a86a9226608ac80f82bf0446023c949879a845700b40f881b515ba20443f783d3294e3bdc40491690af2352c7f440539d7642cc7d280bf009e413c0f881b515ba202c41988110fde15cc02983a921663e9482781f1036a2b744058833209e42cc85686bb0946126c9b48ef7212608ac14143a9817e3e9482781b5216607c456e88110fde202c41980530ae60ea480f84a30d421b6c85a822305050ea682781f1036a2b744058833101245a405f857309461a8436d90b50af23fa42528d4b1ded014e82790b3214e1b045f88496809f3e9475d90b31c7a39041f281e103d6407c04a804f207a06ac7f485ef0492506418f81a105ce4792027d0b31f4a0f940f5901f012a07847e190b50b7a3aec2b9804f07a6014c85394ad007e010c7a1909d075242b499b88db277601340288ef71fd2438cb0d43a9a95a010c84e83d3012a3f0c85a86f3093e112c14b861d0436092c1248ef71fd250ac9e39285102d014e1e981eb203e02540f08fc3216a00b423680531dee4444026844f00e61fc444e84830c8e3172029c0951f860e041258635251e36f2027d0b3012a3f0c85a861d0b7a00b40af85731c7638fc2ef90a7295a128c24d803f00861a84379844b1e864274856839b07e60f7c2ee88c911964eec2c788b3101621e402780530ce654c4aea83a90e5e1db416184f90e0d177e2ef909d189b010ca5645df97e242cc2118c4c87cb3e942de8ebb005a15cc1f290a71fde2b742ef881110260fbc3f788b5215a44641e988db216a4ac4a538ef6a233429c2b984a30d421b8c88c90b49fdf3e9475d8e3d1c8240f40d586f31fd2127c25185ef0ec2139c1e2955891b71a8c9e445dfa13a429c2b98ebb0b7a05ec40988b507e6128c1e99273274a22dc27c8e3b1c7e236c856940b009e01340298ef711524ac42ef90b50d46180a46dd40b009a014446d43f38d421bcc37190ad216a0f7c9e443e59f4a3aec720846d1fde4274021921d207a06acb2583f307ca3fa4a3185ef09ce1d3c8e7521d88da16f475d802d15ba204440987ef116a48742c885c9215a0f8435c95390c0601cc7f485dd009658cc85a521d80863aec937918707a6141c039804b009a014477b8fe90866093c430934c9fdf3e942de8ebb005a38f472083db084649847b0887f207a06ac46c88111fd257740bf85ef216a139c36e8251282a068c17380691fde45f22c2d2cd216a48741418835106223348a281c70b0a1624301521d8442087477b825b1fd1443e3a7910ea3b317441059410a2c307849b050f18dae) (q (ReplayFast.packedGroup 6 0xcc1fd81e112f6161c6f48fe91dee06c450d43fb8b62413c35d841f07f63fa40d885e10a0e407c0ff8a5c87f700ec71e8e4100ba384c041807f02060fac1fd81948067427485990ad209e00ec85a80331fd20c440d885dd0b621aec0478dfa806700ec859805d010601fc1e980330623078489a40338b6237ec46b913b023600ca0c7c0032b42024a001cfa5209e000c85681b7031e42cc85386c103e216f4027841f06223fa42f0842d090642d477b8497203e141e30f821d2596574224bc0ab1bd10c467d2904f0006063c38090b3214e1b0404981f100ba0c4424b82191519125e2f886310b0e095ca1a81a7062a1a5a188d04f215a06dc85386c103e216f4027841f216a57742ee808fa2ca235a001d0b3209e063c85386c1009e3e940f885bd083e0c447f481a9085a42d42418ef7011e407c30f821d0c9a234c46b914522624fe40018f44811f023c6f444838d82089c43a82830fc24e7a216c1a903e216f4aee822911a6235c8b49131278600047a24311a166413c0c790a70d823e940f885bd0126013c20f85ef1bca10b412d82571dee407c30f911d062110b6859904f031e429c3608fa503e21bf410f4411aa6a576210fc04f01562a320c7d0b3209e3e940f885bd0126013c20f843b213a00d40c790ad0d7606dc7a288130fca22d4a49418f9f4a00d4859904f03e216f42fc80bf1fd206a47a28f61253a202440984fb22d21f94aef90b5031e086452e418f88da01ac71d8e3f1bfa3bdc11380552b0e015c0c785e507c6220c45482db212502fe02e94ec812702fc9a78092838f10fc02740bfa166024c75d904f017e07844bd821f214e071c9c8858704363fa48a390ad02c24edca9c41c7a16a440c0e3421f9d76013c20f843b213a071c85a93910b0e086c7f48781228e42b20e3d09d0b763aec027841f228e42b40dd816fab7a04a64d4953711b502fe859904f017e429c360808f151a1c048a38092817f42cc0498ebb209e013c20f843b213a16ec0479147215a1aec0dd95bd02de26a2049cebb009e024c8278fa5036a00b420f843f088a429c84e85c307b63d841d381e125b622043f894a700e63bdc02891431fd1024e859808f1f4a413c0f88ebb036a2972047c0ab009f02fc0278093011e04a48ec8fa48253023c1088093006e02b40e390ad012e0244a56901f0252087c36c94a8843f16dc8538ef7216a119c356844f047643cc47088df119a450442f821f02e22ad210fc5dd0c060f4c16441c78dce52fa094c08f012600dc094408fa69e024c0e390a7006e023c39180ad25b6024404b8b55150a11c423f8a8724be2a32047c093038e429c7d2904f006e078410380a3203e023c85686c7036e10441e9821f213a0e748c885cf1f5e120c2168fe8890706dc10e8420885b05a402e889925b20512210c5b70bc20edc46488cb22d2202c0c983c78002436210fd04f043e0f1a208c1b70d8e589c84e83d92c064b9a047c207203e078401b8e3d1c82403c84e808f216a1b5457f83ed07fe1044495408f806e38f472086b50446023c1f683ff078e10460d48fe92bb658dc27a43c7a5ce0d5e40593d4811f00dc17081a9011d0b869738809228a217ca308ef6838f3e9482780370ae6071c391901f06ae42d436b8660838f15cc17090ad036e11b431c81e1040e407c1ab90b50dae4c842518ef707a60fc4110808d213a4b9c9398f611012152c9d291451172071c445862308590d5e17090ad0b6e06dc1ab83d307e24f2c84e88cb10164b9a1abc22305c242b435781b70936589c225909d21e6541c97342e18dca2d4a049d34f01250afe22794168253084437694bf0159024e17090ad207a0afc8538ebb0252084471e8e4105de101402185cf1f5e024c313866285df0f8453442e18b1a04a215fc1290dda52a2094d34f025105e601785b5294e4c8c9e541299d76413c7d281b5005a38f47208179214e0afc85686c707c216dc9928fe902d20bbc202839d008646442e782e10abe0f1c1e283c9113245ac2d6866301461ff489f870902510bbe856904f1d76429c1f08aff15ee1bfc2388af90d1a4b7454d901f043f087c84942bfa09e3e942e282bf05de17141ab939d214e0d5c2e28e3d1c8242d435a83f3251e14bc2a1916c86af0f4c0da802d0d421b5485a8a5d040e407c11192cd0506001c9de42bf8b8a413c8538fa515fe592c5f886d5213a42d415f82ef83c2449496d42bf8b8606d49d6940b150620240038207228a0afc80f41799d76413c7d281b5005a15cc0bc90ad0b6e0bbc1e983571bee05f40f092db2b6e1c8cadc809525ba18aca5b8011007e04b47a195bf2baa42dc8fa85cd0e160b9c175865f18e24b04a4443578b6e06d4016881110261fbc45a94a727963bdc87890b485df3e942db8ebb209e06d401684a30dae42d4646909d2b7a4f2c46488cb119e45a440587ef02f6529c0f092db1dee450c2bc8fe882f33e9482785c50dca05e40f08a3482f30fbc84e85c30ae61b9425183d308da06d40168639275a49cc7b088091022152c9d29169228a1fbc45c94a711163bdc21690f1082242d415f8579203e3fa412a92dc809f02fc0278357299e00dca56901f216615cc71e8e411f4a07ac0bc82ef214e108485686b9035a3fa4b1b81691eb64aec02e86f720ee046c08f889929ae58d417380a32b7e31ea210c5731f4a) (ReplayFast.packedGroup 6 0x6ac75d81f91dee015404682af104a064c01a800a854b575c21641f9806e094c02c946129a652c4a76934d07ee45fc20a8533089105ce8ed8fa502de407c0f585e90dba05cc77b92ff10122b740bd8ebb032742741fb8d8682e71b741299163053505be126863105c1024e00480030dba013c12880ab052d022e15289a8801300249a78009216a013c7d2808b215a024c7f4843f088a033c853909d10fe1ab41ec88cf076d033e2db841f087e1114853909d006a32fa049d0b5011642b42ee8fa50b6e0024001804f083e024c80f843f088a429c84e86ad006a0f641d3887710fe22cc4678d850c063bdc1fd903c812705bc004408b9f4a022c00490b50006013c20f86e701263fa4067919f087e1114853909d0206037c75d41038b8600d40d5805107b656549e140938b8a1b9c85a841f1c7a390421985ef23463bdc1e98093203e08ec046843f088a429c84e844f006a170c1d388770fe602d475d84e927f64aec0818376816b013405a40938dce024a0b7c00304924b7206fc2972c72099a067c00300121b9c04580938c5643f2005d13b2262057c1cd85c31fa2002c0bf84b1019e037c2c58f42811700241088002801342d4001804f216600240f080930116407c0f59490811707849b081e1216638f47208fa50b7a02542b0831f0436092c1248ef71fd2015404590ad0d4606b4b14408b9f4a15840f080951c7a390418f82491fd2178c1258ef700aa424c10d85bd0c3a107c71d8e3f011605cc0c990a70d4e113c33b88e111be1f7c89d88c1032e192416d82dd05b205bc84e81858eae58c20b7c15f07363f441d388af09f61c541ea87690e0d022e02a85bd0c3a107c9e1881702de4274045843b0d4e429a0b7c8790bc6057c1cd80351fa222bc0fc8f34812700240f091370125022e71e8e410115024e75d800903c242d4859861d0006013c20f8e3d1c823e942de81eb203e024c7f481ab030a42b4351816f011710ec04590a71aae3bda0c2d0b50bc606ac859800903d6407c01685bd03c2187402781851dee090479a93c7102e0e0484e843b214e1a9c15f438190f242cc2de815f0c3a107c1cd8fd1115e07e625887190e063b4485b418582d6000c0278e3d1c82092c1c091a90b3616842d1808b052e1bcc2b0927a8117092c04a808a812742cc0048fa503d6407c04a85bd1d76078485a8003009e107c71e8e410492024c856903d011605be75d816f2139024e00481e1216607ac80f8095000609240ed85a30b36164c0b590b5009e38f47208433282a3bdc2b281a3020e01a41bb86f3214e226c84e808b88860c7a004d0b521661874001804f083e024c85685dd0d4637ec46988d7228a22cc89d800909063aec01d81851fd207e480f919f10be37d433b8ef70116112caec41f99fd607e42ea85d7216e427447c952d1e85061601d8e3d1c82061402e901f10be3bdc7f8824f2962020c6ee81030a2a011a241c009216a013c20f8dfb11ae44ec4d4909d000608248814009a16a013c20f8dfb11ae44c4469914522d2000c7d28df71d76002480f885f1dee0fec7f481ad28fd0fee1278059269a54d4a304009809e107c6fd88d722623e946fb8ebb119a234c8b486a302d600247f481ad076e3d149e3817b07a600c477b909d012a3d0c02c839d10ca496a004cfa51bee3aec001824900120b860fd92be8127024c8ed8002812742cc85a8003009e024c75d8fa50b7a107c71e8e4105c2407c1fd8ef710be20ac3f295d72bba429c216c3fd29da021c3a78b2087f716f402c946129da0f4c1fb90a7213a577401a887b074d0b867d285bd0c3a107c71e8e4103f602542b0831f0436092c1248ef71fd2178c0c990a70d4e5774227964111a5064e1fe9407031f0be404340939f4a16f485a8003009e024c80f818f1fd2467c02881ab0bc62eac0c9418f805a16f420f84331dee217c412882b226244ec3f2817f2bba4774853843b213a3f4438e8757216d024e00181fb01263fa40d58a5c8127025400181fb009e09240eb941500670b9cab7400380664d3c0014033812600cc8538003209e013c7d2818f215a1b1c17081e125b6161c6f4844525ba3fa477b909d04360f648e342e19f4a413c0c790ad036e00cc8538003009e107c170418f9f4a000c049818f0797078491f418f809e000c049904f031e3fa40d4841f088a42747b083d321bd063e36a85e90b8a18940b490df04b644046d040938066429c0018093009e41dc0c781e124a6078485a904f083e38f47208fa525b6111484e80350b86087c85681b707b20e9ca9b93ca843f111c21b8c6f0c5605ac96e8095006e11142e2821f04ca016409b82b1234e1ddc2f690fd0796576210fc5c502d64b7402e93fb1a96087a0c7c003269e00cc8538003209e013c20f8fa5031e42b40db82e1888a4b1484e418f9f4a00cc853904f216a1ad40c78ef705c20b347f442e19f4a063c00185c5012617bc9fd8de504c6024c02e8169006641dc001821f806e31bc09b8aec831f413c85a80030126013c20f818f1fd206a4222821f213a407c7b083d305c1087e1038a5c831f00cc83b80030126013c71e8e4127f617bc0b485c5006e0244a30810707da0ffc1bb84f50ca21d04aa54033838e000e001809322c242cc019818f0e02413c85686bb043d00ce0c780030126013c85990ad0b62413c35d841f0876))) (q (ReplayFast.packedGroup 6 0x1be21d841f03c201dc8558fa121360f7c7b0400980060ddc005843d086210ec20f8009065612c4029806f06f50a1e40b881d22d2230443588310c9219d43db828686f73b641178f9f08763e642dd843d083e000c7cf861d1b860cac6e88d89012a05ac18f89ab0f2e0e1c1438831106622cc46086790c92112c3bf82bb1f46171c5d8837987322bd2037c003065607e4001843b065607c484c841f0006170c117804d065607c40168d8902d626ac3cb8387050e20d4418913122761fb4459817d075601bc33c80e108963cfc15d83f905fb0e640a58a4a80a70cac2588dd106ee11b46c4809500a6370c7cf80990c3a3d5c09bc497063d014e19584b11ba20ddc6c48095005a07c47198e351c6242642e180991fca15e4029881710f20e9c1eb83dd063e15e440d8869045202bc1958095092e26ac30d84130cde0e1c0ee924905fa22541bd837901f60b7426b40998bb64ebc0e3813323350026001800b083e10ec03b81e106ee002203bc1e106ee01dc7cf8f990c3a16ec32687e5106e3edc7cb407783c20ddc01692ef1026202c3f288331f6e4234039c5bd2bbd002e0018d8900160264195807720ee2a2421690451ef64124825904707c200b42de88db1196233c43c87ef24c2410c021932500e6023c02681371dc910b65449077096210b47cf8f9d1f3618742d885dd07c24f2c46488cb22d222cc43c857924c2023c7cc8043026e3b64117844f0ced04de0b585db275e231c03181370c660b9c190442d805a07c485090a907c216dc9e59325119e023c3f794a7231607e203bc32b0df2362403b8f7b209641242de904700d61c8c01f80431e46410c1ef88db119649f4acb8381a53649da03bc32b0df212c403b8f9f071e0e64ab94077865636240f88077215105e61ef817880ef16dc0f88723007e010c79f909907be4f2c46588cf24fa1fbc03b41c784aa544a04cc0030016078404c8f7b2092412c82387250b7a44cc56e877f1026413445a88db07a60f7cada9042801342bc0048fa08133000c00586f90701002e0018d89012a002c37e842d038e0cac6e88099208a4124705904b0d4e187424b831f0ab6141e2ba8504838f078428390451ef6412482586a7038d141e0288377088642bc8518fa1005a2b74408887f0fde4984039909b07a6592a221c579045232ba216c0030016362404c90451ef641248258fcd088607848c58ee5085a226c82144e98846410a221c02d208a2b74408887f0fde4984821964b07a6352ca538ee4885b010c391409980060ddc005809885130ddc04cc6fd14e5002e001800b013210b4195904920961a9430e8d89092e5064736957b2081026600583ef00060a241bb8099088512c685781f11f4102661bb83ef051229cc6c48723007e003435080530896185c04c44978bc6086c9ed88f51355120e0b591072b25110e0c584831de6282c8578443278d120e19581f11f4215e41148443a2d220c41c7828680a70cac02990af0af208a440e886b0cf21e5c4d5405383e23e8430e80528133126c04c8e9a885b0fbc0f082891ef64124825802d25de16f435288130fca1d5c027428983c210b435f81e1051210b68578f9f0af200b48f592ee851307841448f991f4216ec30e85e30af208a41fdc817103a45a4460886b10620f5632586750f6e0a02144c1e10011002e001800b07aa0cac144904920961a941fd8c568513000c1bb800307aa0cac047800b18ae0a247cf83fb8c8e31a2047c08f1ead0f5600581e100060e047bd904920961a940e3438194e60dde35f86b3215d0afe4318cea8017000c6c4800b06560ddc7bd8f9f1f423d5c2f7918b1db208bc1c089ab0f2e0afa1c0c5ef282a068ca0c8565182e006432389a486ef000c005832b1ba2362404785ef231607e44d584e70732054c0a5838917290afe391800d034a53ac636864718b10a26001832b1b12462c0fc85ef1ba2139c4d583870732054c0a58b9483f33b940f88ef2811f3f340f88fe480171a8400181e10016023c7e68f571fca3f9c76e8add175a1292047c1e10d420fbc001808f043607e47bd8f9f1f323e847cb861d0b760e1c43e82838efe1d5c7d141f9843600b4977880b10660a0c824904b038f44cc3bf87572099033e0bd8bad1f6d023e0018d89282a0254ac1800305ea29dc53387b714e9013e824904b209a18743bf864a801707846c48d4b1f9a3d5c7f2800995ba202c419838f0511000e005934f0012000c00586d9009e38f47208fa5011e033c75d8f5b1fd206b485685c509d2437c0c9c3ff0e9e13d40b9c0372c6d033e7d286250db201ac0d5903d0bce3fa42f4843322024a82047c00b0012000c027808f1d76064c80f8f5b1fd23e9410881731dee48fc85685e1019e55f4402417384221b641298296811f3e94005804f02e63fa404790a700a200b420f8445213a170c1ed8d688327002c0048003049a4b720b9c0090016000c02782510be253bc20a808f2756068a047c1c700170024001804f2166002c856808f22aa3e92049c2092269023e0b7901f0c3e107c0f580931d763d6c7f481ad1eb63fa42f0816f203e07ac30f85b123623bdc1298059269a117c85386b9011e1932049c5b1083e37dc408881310fe1f944d4864d213a1ae421d90a680170024001804f01263fa42f486dd2166107c8ed8fa502de407c30f81eb02e6) (q (ReplayFast.packedGroup 6 0x16f40b58ead0f2e0e1c0298019003a015c0e68199013205fc1598ea7058a3ae41bc85c70e7d02661178a0480af5054a198aa880a717bca0281a329d60de2005c0010012000c1ee8d888013324c0da81a91cf900060018009000241248258e970d4a002c0f0804f00a61bf482280571dca55042278c5a80af014c37e907703c2013c01b904920961a9470582891b11014e0f0804f083e412482586a51c16383c6c48095087610c421e83d72086086c0298265017e0eac82340539ef600d41cd821b03c2412435285bd0c3a057c7058e0f1c1238346c4809501323f344d585e30f2e19d447088df22621f7c89d9123118205f402b8191074e3f4432482d905b60b7427d871906f5013e01b87231b11002e000800300123a5c195800b0dfa4114055904920961a947bd804f208e403c821842318ad013e824904b0d4a16f42ee80532086013c46581c511b641341e995b4809f412482586a50b7a202c4608f45009e00c48de8f228017000c00480011d2e00dc824904b0d4a18747bd835700163b940fc86f9208e0edc02e8fcd0482505c210844b07a612721dbc5bd2c5e104c82183d30b0a05ea0fcc3ef017e410c0fc8fcc86af16f420f843b0c9a26b4821400b8012000474b8059006e41248258f7b0b7a58bc821817b102622d4005842d07a60ff446d904680170004004800b1d2d0a260b580590ac222644d5879718d60a1e73694a48003000c0008288826f108c58540e38aea2c8a029c3d90c0d00060018001026e000c000843b083e0ddc0048d89012a038c0f08dd106ae370c7cf8e691f3216ec1eb821b00a60a1c05f8f9d075726ac2ee879716e50a1e76c821b0c3a3d5c2f18287278d014e6c480951ba207846e183d704363e7c21e8431013226ac7ab879700a6178c5b98f9c86f71df438343579ba2078421e843106ee362404a816b03e238cc75a803707ae0d5c1bd8265017e017437c88991356320c3cb95930eea31aa1abcd89012a37440f081f11c6610ec84c843d0862107c04c808f00a642a409483d328c104a62e18035074e54dc1db40e3800604a400040cf84524f0a000c00306ee00240008fa109623adc01b83ab1dea0d5c37c90ab078e3f9c07185e1102e202c06743c780ba58bc84d817b102622d48ac841286af0fbc05f909b1fce05ec11383568757000c00480011d6e362401b84b11f420ddc1ee8fe7075610b41e983fd07e242ac84d8461076d0eae004800100163ada000c0030012362400082bf86561c8c01b82819cd207c475a400180060ddc00480011f3e39a430e82bf1db20a0411780bf07fa3d5ca0b844b09364a6c04342bf80023e7c30e81e100060ddc6c483dd1eae178c1148f970f2e3edc33a807390d620da000c1e100060ddc004800100e60a0637c8a72819f05ec067828107e24a2c9ba84a285033bb443a8fde819f39f475993a31ca901de756838707322bc2039c3ef00e601dc0678ef3213207e69e391eb02f5033e11485e307de16f41ea817b10ea3bb203bcfdf1dba05ec117880b10660e3c140407387de02fc757817b101620cc7db8eac800307840018377001236240b582bf00023ad403980771fca08a484687971f6e20d441891310fbe22cc9e1840b078d01de71b81e11b12025412a81c7017e42a42db83ab0ab605042518f3f07a60fc401893cb268a4bba039c0091d6a002e02c94ed0df100060018d890012029c0f083770c3a16f400583dd00e6086c06783a300ee178c1ea8f4500020fec9e140cf8b7a033a039cd8906ee0f742de80a703c201cc2ad814109460f4c21281f91fc601dc9e58461a68a05ea212c5bd07de0ff479d8e7d25de178c11483d480e736241bb83dd014e01cc03b81f98452307203bcfdf1cfa0fc4b0e925680e716f430e8d8902d60afc0f0809502f62024409880b22d222cc3f2883300e6192c212877f03f2378473e8e1f024e01dc5fc442d80b2104eb16808087bb025412a963b038d0eae093816b17f205149a485bf07f10afea248d9280ef11849a482be801716f40f0800306ee00246c486f907de002c03b83ab0436033e06785e307aa05ec7a2908700023edc8b393c287ab18744048813101622cc3f2883307a9033e7ef80cf1fb901de1f785bd0c3a07842a481411e7601dc97743ab87de029c0f08d89012a05ac1ee817b0756204c3f2807287bb3abc7ef8e1f07fa016411492571266219499343ab8b7a18740f0817b084a01de4048813101645a445987e51066192c3bf807703f3178c11482cb0502228433a40779cfa014e1fe94608017352c37c40098006002c00486fd00ee107c7bd904920964114353861d00a607847058e0f1b1202540fc83ab07af158418f43aba09218746c48255092e3f320fcd04920964114353806e826f12c4094c0ab065501de0048289000501be0fc954127ed0026005841f087600247bd90492096410c2de806f208e0f7c094406f8006002c218843d0012107c7bd904920961874352805300de0dec20f8f7b2092412c30e86a500a607847058e0f1b1202544d58797026e01da1bdc39f24c904de2c985c703ba4134736877f165901de18f816b176229da037c1e120921a9430e8e0b1c1e362404a8099026e3f32029c5bd274e2b72004c00b000610f4218843b083e0024037832b00a612c403b8f9d1f3205e476c407783e207e485481792131) (ReplayFast.packedGroup 6 0x59c1e486930d221a3c24f91770bbe188c17c8da10b961d8c289808708de25bc84f81bb14e5188e2ef85ec8793362431186350bbe0f2417a93f5011e2a9231ac0410e7256cc7e343c980821ce404880ad05f2526ca3c8763030f13848978606801f000c00081650bca1ce4007960104ae1a4c3d4849f0bbe17b417c954d0bbe151429e85310e725294053818700fe021cb1b83c90a2646120c3c00914e5003e31887390c4620846808a0103be52f400782f92936578c0c391790eb61d8c93b859109ba4432311ccf91b5e17b43e2827314cd181e5918a5702b228e22f6cb232a562bc22f3caf50f662bca2f2c00302ca218c2c245df8d7e1b2485045bba6b245722c2c39919d50596000800302ca161434580ab01520cac9c8913514dd16161cc85848b6b4e44537858b8312440c2c8859321f21a7a2c3caa9154e1ed45514585892a0bf224bd49b1c0d10b6b078ab88093144c24b80490859154651e8a3b0f6a28da216c5132b7600ec24b435786ae0e946a04165800210b400185510e024bec3088d8902d605922a8c5850aa245dc70345858cfa1a2c6c49601206d154636d95ed271d10b61cc842c8963010425845499c6638a42118e248a0f1a7c258c5930eb512662b89614885b57b42164497a936480a216c2fd000510969218152843b273c50a8a130f6e0872210c1ff2721104e9f08e2288171c3c15a43e5907238021ead24302a90bf61c78221a1062bca10ec9cf13e9059634482bb0e7d023e0478ee1043a3b72047c221255100061ea80030002023c17e88632092412c1f2840b208e0bd48bc90430736104c3d58e6d0a6215143b882b5028a203c81a952d209a059438281e10efe463a209c6a50755104601d8d9c8817412c35285cb0eae1d84a66904d227a45e4791877f2a7a35f21f2d04b0d4a33ac3d585310ee20f94205880f19d61ce482687630efe145c6c08b8702ba353a205c54102ce172c6bf912b229217b4821840b0946118a205c499208a35542118d6a87f7311c63187c318d10f964fc8a190f86283a17ec3e500010b7617e82dc87cb4bec37c43dd8bc6553a1eac00107a301041e3c0ab22690ef604d83b7818e0a048c443ab96562ca43da8b22874f2bc459587b716510e261d29098870f03ec8ef437b8f6a30321bcccc519850dde916807e813331a404c8c62838f026c0e343579ace34b217ecd6f0f861ef46b942dd9a7234ec3da8d3485b714242af9366857f4a6c91b80868513020c043851716410a0e0dd81af1fc50a0603080c6844713743b141f980a258a20e2c7b518a506665a187b5169106468a2947e811f0004047800282ff20ec591415f996a32ca047c04106ee526c0c386f9011e0e640af408f870e023c594415f86ee01040c386f915e102663da8c6a811f42443bf908c80df17bc3b08550809f4d2c11182211de9002e80c8223215500060018d890002002c7bd808f009e02647e69387208e057c82286fd2092412c35280ab065601bc01b8095082251820afce0b1c1e0a9204cc08f009e05fc001404f8016026482286fd0006023c02781e1006e412482586a50c3a3dec2de815f1c16383c00081911f9a4e1c2f19047201e575cb1b90430bd60e6c01a84230c76193446988d70b1e44ec7e883a70e320f4c8e4904c8323000c04780371b12025404c90770016382c707816b00ba01fc041802911321454432946901fa0b9ca6b4099811e002c00080991f9a4e1c82394ed00b2064204cc00b011e382c707817c811f002c74b8003001636247bd800103563f340dc90471a96383c2f784e71dca054c02bd0410732052c1c48a4a8017000400183770016374402b8099011e4e1c0d48f9d1f3e370c15286fd05062ca204cc0030016015c04c817f9b12017401b809502d601fc0419535057604de4329286813301ac0f082bf1b1101de7cf85071f3501ce0f890a880af000c0058d89000200240298281036a26ac6e885ef09ce07848c582771db2054c17e400b80060cac055800306ee000400580731f3e015c7ab93871f3a403c7cc8099032201da04cd00f1f323e7c02c94ed00ef1bf409b8f9a80af000c00580731f423e7c30e8dc31b8a0ddc6c480991f3a17740be8f9b00ae3b64117844f0cee22cc418838f0509015e02e8037012a015c03f407380060ddc0008d89036e06a403b817f1fc63f948078fdf00e60646a7683fd00be021c94d811b09365234235417f80063624000837700ee06dc01b805d01321be48558ef1077a38bc0be909f089e020c8888b1482fb017401b83e48133017400180bf27f61bf4a19803700fe4a6c1798cea80ef06a40db8037012a0164a30807f00ae3f8c7f2900f07fa3f7c039c6fd026e3f8202bd23b038d002e000800b1f4206d475b400b8002002402985ef000636246a58dcd06ee002c02b8dc31f3e3e6c7348ed911363e64273910f2c95015e6a581b51caa3ac4117844f1d5a1e5c1c3867900e60a12029c0531cd206ec7ce4053836e06d4759400b800200246e6800306ee002c0298dc31cd23b640dd822f1f3a17bc27387611f2e1e5c1c38285106222cc33c844b0e9e0f42029c053000600041bb81b500ed014e001800b06ee1be41f780531f3e3e6476c861d0b7608bc7cb8387050a20cc46082830c95014e00186f907de002c000800906ee36240da8eb51d5e00d41958e55045e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50ac7ef416386ae0e946a240c982c6126c2898407266e03220b1c46b09e203260a992091c01026e95a95930f5501868d48ba301360324030806508c643bc06540b58de641dc3508163215e42847cf82412036188405a8291051e0cacadb8e171b6a3f942f1823503263bcc046844f1aae50ac33b81711d6a237c01b807f228204c417981cb192e42320c9c2911c2e0a3c85090af05b646e48d981270cfe0c8c84685750f2e067205ad01b0c421bcc8508e371c661a84211821b051a385c05a8fe507ba3bcc227942b1d6a00dc04183ed03250f7610d96391d6a42340d580510f2e0f7205ac21b0de6428435084331de64234046844f0f2e185c33c88e50ff202d483f8eb488470a4c37990a11c6e38cc0f080a708463f9411a8c150c2e06ac24b8eb4884710cc2f78de51de63ad4026837f889e20a2120c1631f3e1bcc85090af0d4202540fd94ad1c2e00dc0218eb521320f6c120828f0aca0b84a0c91a91fca186c06481ab1aae3bca120ceb51f3e0e6c1248fe50356185c53441638de609040b18291051e0cac1bf83c6884315d4551437f9c2e0cac30b964b07d2108c30581a3030e0dfc8dc833f15390dfe8d9857518a9058e120816306fe1eac37983a90c2e592a1bfc2930482058c05380a30f561bcc16e860b0c2e592c2a4842107920dfc2118f992136389c80a8235182a06ac7578497810e020c3a7876116410dfe715874f0ec21d5c1bf8b4f010d108683b81691fe250540d1873d020e006403487430842108c84d90151dda08ec54f44219c56472a120c6f30d4202540fd94ad1c2e00dc0218421051e159417094192352186c73680c90c2e125c25884e908462a741208fa11d6e06ac5044241847e090477544e99f32426c7578eed0356355a064c0c9018a118c27890ee8963428c7cd8eb1035655ec84444979fc239f47ef83c907b635646ae87b51abd1086a568043006e07ec19581630de61a841cd821b049609243d582dd0c7e191ca3283c90842108c7cc909b1d5e3bb4227942a8843428c0028f9b0f2e06ac636439b83f60a4a0b1c61702c50cfe2108fe71f8a08ec76e41638de6592c0b1801b02d2004c0b595b705220a34041894707921d5c1cd41638de641dc529964b0de641dc0b183a90eae0cfa210c421100608d477a43a9851a0a3c19582dd078e108c1f4433f8de641dc0b1860b0c22441cb25833f07520a4419582db078e0fa42118a9d084208d40f58fa0884340741208ee087d33e640f59014878f405c0f58f9a87530b74110839b010e518493f82f7163e51921cdc37f08463e6484d90151d5e06ac11a8c1486ff428c80b8eb11f36429411a81ab0efe307a19fc6f320ee058c305833f05220cac70b81a3030d0cfeb2585370a7a41dc14982dd014e028c1e4941503461cf4083806923950b6e70b85410a624d3404880c508c613c4ac741879eae07ac7e241638c66230c3bb86112aad015e1ef91c6801f218c000c3990752061c0018001001e015c82485e50d1a1a0419f870122ee413402090470b620aec3508e0b1c1e0b6c1e9851309261d8ca7e84ef0e6e1cf48b88ffd0bae058c30f9043080e0e6c0be8fcd0bc217fc46488cb0b1e21e4382837f206a436c79142db87a2126a0c3c0030002003c02b904905b60f1c1f4833f208e1adc39c82f90082061c7ac43e985b6000c000800f0b76015a1e3c2db0753000c000800f00ae33ac39c833f209201047ac851307a20ea21ddccbd1a6e34e43df8d3487530ea425183e88753452425190430c02411216dc0030002003c02b833f092e0b6c19f800f0006000402b8041078e1c041d48049091a12c434f43a98842412482385b10e021a841d482f505f24fd40438fcd0c760eea16dc33f0006000400782db00ae125e020849707a24e3a16dc05700821c0482482db0ac202ac2da832a85b7010416d8049091a141a16dc2dd22f20b6c821835722ee351482683a50efe0f566b38d6287773b947e684f70c690cfe007800100064bec02bc0570b0a015c6c4833f04ae3f3412c8ee500aa086c8248f7b0b7a025431885e52c021a4434981dd1b4202ac24f90450d7a11bc1dd8615208d015e6c4833f04ae3f3412c8ee500aa086c8248f7b0b7a179435083bb208e0e6402b43bba70e58a202bc68d05761a2c12c80950c621b6c30b9045077602a402b80ab03b9015e7728095025a0f5402b43bb85ba592c274433f9ef6362482485df07760cfc41083150cbe411c35b85ec8cbf4e4405581e10bd24fd47e6865f0d7a41142518d4d07de0f4c1fe8ee520863a5c02a81ab2815197e1fd8cb1031a2b3a300caf1084632f219fc3bb1b12412419f85e90be2411c7e686b7270e02621ddc5df2692177cb0086a11b124e4405580a703c2177c8248f7b0b7a0b741dd90470e02197c7e693870bc21804465880b21b205ec6fb803120863a5c79183f11399197e12d93f51dca47cc02b43bb8c221b6c30b9045077613a2326c1ab1d2d192e7e6863b83663a5a31ac0552c51188ea4d93e528ed17960b3816b1b11177e6c486311a01172e38e804482cb05940d481b11f3905967ab81b71fc5003e000800302ca003c2b09233015602a4052832b0bbe172c1d582791411172eb00868f03ba172a2efc0ab01524e442e5d1351b11003e2f29571001d0f267f084231fbd003e001800102ca179439c800f1b12) (ReplayFast.packedGroup 6 0x1584149863f00e205a42f782490c22352404d84490a6a0bdc0374071801e18fc0c280a900e2026eaf3875728a101c600780ab00020a4c04d86f3184a476c0528561089243e429d8535082e01c491d80c70502006c032863480e3158422485430a76044405580010526086c001832b083e0a4414381110752197c2168071215e3e7c7f28103213110b676c81ab1db901c603882211f3205c4216465f9f3606ac7f0429182c60f1c11e83d500e20a4231fc00f0002000c0558293030a026c8828506830b003c0548083010e006c080805f030a003c00086f3184a1584224853b0a6a105c31ac6110a2e22222c7cfa103d6407204dc00123b61bcc001800f01560cac0528eb7000a18ec1258ead0136395495e8797089e34fc6bb87c31ae9090e2c790ab1de2090c84545d7a7b228922ddc85f1db1101e2038eb687d3018c9a64291a15e3e7c0818eb4847b0fa484c405780ae425c1f08eae80af0f641ed8eb2801f16ec001800f00ae08f414782911c2e4f5c148832b0dc605bc1e386dd07ba385c0ce85b1806e152617c807e847b000c007823d00ad118e77881ad1db10f762ba8a70871316c42db8f9e86af0d5c854423382c60f5497c8601046616dc74583e1270108f61c4823d0d161a0c0d1801927ea1d143d485310a8a15bc17b83dd25ad0f2684f8f9b03723ac21c4c23d0712090436e819d0e72381c3b18517010d0e26371823d1fa61a2434586dd0d420f24ae482410ade05bc39c83891f36180421043898526028c01b854908c649fc28b8b2101060f4c2eb92f90712571a2ebcaa30aea427c7f091c71ddd15266ef81ad1c59118e03f8e01003610921e4c6dd033a090211ec16f0dba1b8c16e823d1eb609442f8825b27ea057c0d182f70e7a0bb4173800d003201a40a9831d08120f243b185090bae4a2c0799467057a2ebc11043c98eb256d42a4946527a62c4211ec3a902de1b7411e815f033a00dc11b94d3247652c211bc2370c690ea62318c4b0f861edc6334389835a1d643a481731bc23f946ef83c909ea0f9cada423d8dba094c1468e17047a0e2401b807f276202b493f811b003e516cb1082bc87130674504423d84a605bc146832b07aa56dc10d82dd0dba1b8c350838925821c9ca55823c8713086c16e86a10ba61ca411ec3a90bae0e240bb4237846e3b741188ee0846f08f411b8fc48c7739a475a81eb1d1518d67758fdd0466404a300cf691eae08cc76c43c7878e42822f2d0ab203208ec77845dfa0263e5c0f5908c8baf35146a0405780ae16ee8aa800e8b6b145c17d458f8b0a06e475b8e5504863ab22c2cfa11db2090c7cb4507896228220cec19d0e351236235849a88374cfc39543dd895214240724193833e068400b9422816b39b49f940a193ca4fca02bc003001e015c05091050169061ea1990dd0349058e0c38fe4816b02d4146828f0d42064c0b1826686af3e740f5901882ef42a47cf91c71fc9058e35080b50dee0a3414781931c2e058c01b962f27624aec73d82f7034a16442ce872b2405058e70b95b72b720cac37b81630a2605dc70082f72b5206940218591113236648c34177a4fe054c08582fa82c7126cac28e0105ee06940bb859108d649bc20d943d02c5064e16e832b049e0244b1c80ad007e010ca1e816307a6064c0c3864708c606761ee81ad036639a20c9d0af21523e7c80d8eb51fca16dc96740a180ae000c007819306ae25b405a86f71c2e0674ac2832b07aa028401b807f01060bdc246819f067e2a8c28387b51551141e38f8bba814302d40ce958506560f54283833f0142159617c93b2814339849f580a08a0f385c17a819e89e32c043da8afc833b02d437b8e17065602440ce91b9015a46cc0938011007e4fbc33f8145019213c20ccc199168d13c69ae8a5f014239843cb8c9b056632b4ac88ca489d314bc2a1965101590f5611f8ef286af003c0c9829282c70b740b190a91d6a42641ef83571ace0f543db8d6482c70fa43238162847f3b640f58ee08327003c1488057000602d437b823f03260cfc882815e880f3a2c42f8e548327028c053829103260fb66ee82f72575064e88283ed084628240c9851309d20bdc0bb81a1033e101c2ce873b2406019ca559185239e04d420944e982d22ef426fc4251c01064e24d856d09620bdc28b961d02ee530c29d81928963154403684979ace2bf2231cc6518da1ef462444239d163adc11d8e5487db08e40af423fa20a08fa120ca7114ea1f0c533423f816a1bdc0ce80a3014e0a4410e823f04810f767ce8eb303563f8a16dc2db02c7058c1ea439b8952376a16dc2db04421edc59342db8f8608820afc15f27d22a9a120c0c9182a057c0508e610f2e33043e18cc6819309040648fe704624072120d013211e08d47ee423f82d24fbcb0d806300520b9c1fc91748473229c2b794330f5a137ca61419da8c21234ae440c9847e08e47e240a1a1163f740d98eac80af000c00780b50dee02540fd94ad002200dc0218057051e0b848d494190b4204b470b80a12372064c06492de832711ac4f0849a81931374277876305ea47d2050d1b3056e493202bc0b50dee52b40218037007e07ec04a86a10736086c1258249013602848548f9f1d6a426477980571fc9028616e832b0d4218fc32380c90a5e0284a1c91fb05ba126c22583d502c63abc7768f992136)) (q (ReplayFast.packedGroup 6 0x4d60818001039607ec05380a300ee003c5528193046d040e03080010396138c0308077039600040fd8103050e003c251800302520674958874f05ea0be43ab83ef0c2a08dcac28ff5126604d43d488150a62151401292d6826b08dc0ce85e90d2e30cc316813527060ad41808a25115a056452142878002003c14392b1046e2a92081c0610002072c00182ef0206138a1eecc1b0f7e307a081c1c50d7a040a1dfc5e90d361a5c9ac862f2496460a177c0610002072c03b84e3001e000c17a8acf154a06340718fe0850f003c001896d01920de20e5c077001e0a5c000407780c200041458e170b62000400781cb00ee05bc12594ad27fa00fca46407780c2000400781cb093e539c03b800305162824195863b02c606ac7cf85050c8a1ee4587423d825228220e5c077000201841458e170006003c045816f0b620cac1e381cb046724ac538407780c2003c0018077093e539c1d54077800201841458e17001e000c03b816f0b6208ca03bc00100c20a2c70b85b100060004030828b0656003c119824b12da026417c80772b0a2c8c0b8837b157908ce19583c7039624ac63141cb865618ec0b181ab00ed071632f8eb08327016403f923b1c3d0186007800100c20a6a0b0c1610f821f14508416193e61efc4fd406180c2003c24f8003283a33aa094c0b10d4a040e7cf8fe503563ad2058cfe71f4206ac75b40618006003c03085ed00e301c485086b7213d01c635e86c3215101860008003001e01c40308ceb2a0202c434982bb0c2a20540b6809b0206515c8509017211241bc320830513d9040e65e89f08163003c0018ceb20ee022c30a860f28da026e50b8a0d0f8627da045c08b21461a94850408b8d621af4857407182de07ec04a8ceb0f5639b4ac94061801e000c0308ceb220a1a4c23790a1213e539435b83fa80c3003c00180012c9633aca80910504a6460c34985950b8e11bc8528f9b1fc2428480b90951dde00d479682cf058a3cf4a64906e8067003c14e8000805f58a40c7819c801f01c4007803309260004017828f00c21bdc03ac2f527e901c600780ab015244d400780330926000405580a500e23f0c03a4071801e00cc2498001005e0a3c00180ab065602941e3806106ae01c404d84210116058a04dce1f129e4d0a045c601035a0f72038c003001e02ac195816300c20d5c2f083890066124c37b83c7184a0f4c000802f051e029435084050136067421a83af0c0623248b48161046601c446e868301963fb489591c080e3282400140618c2e00ce00780a9015644d40078001005e018414780ab00e2022ca0c80330325022e05580a500060cac054947b051e026c1ab808b0dc617c49fa825b078e068c8d983d507c2040c54d8af901622932081c4152755022e1ab8389051e107c35086f7091210ec1f4823d13520f7c43b887f1166236453481b91f3e3e842c28f97011618f4473408b9f3e3da430f864880e3003c05580a500060cac0548001005e0184a3d828f01361b74a0a9433141201c403682f70aa101c62788b0280c3003c05480ab226a0004017828f0006003c055832b014a018436e86e302de0d5c1e3816300e251842ba83dd035a18045514071833a0bbc04d406180c20004017828f0006003c055832b014a1a8473694332832022c3798070811702ac19583c702c615d45388aa3031a2b32030c001005e0a3c00780a901561584030858b000201840b786e30dba00bc1478003001e02ac19580a5078e0d5c0c7832b033a026c1f08c4f038a3142030c00f015202ac89a8001001e00bc147800301560cac05286a100c21bdc038c43b031e107c04d807102060f5c6f08dc51c4e022c71741039bbe370c7128e2d01170f7c0944061851e02ac19580a90ac21a843798061010e518404591a9283211249b195e681170f1c19f842080c302ac19580a50152158404d808b03b646a4a0c90fb00c2186c224812d2bce4cfc6f094251c7238ac6ab8da481170f1c2ba8a7115fa01b417c855080e3107c0ce8071013500be00780ab000200bc04582510525022e045800f000200bc37186dd015602a40818513220623cc7ac4103800200bc00780ab02061a2c14941038006003c055832b000200bc0b781630dba0d5c2f0838901160f4c05485610d4217fc4649169228a0cac0b183570bc20a4c1d4821b04a606740d683d50bbe58dc7cf8f6900aa054c30f808d032e38040e582d700f6046c1b2944713120512045c00f015202ac89a802f001e02ac00082930d1609440b786dd00060cac054856106ae058c1d4819d035a020c043811f0236370c6e2801916424c9c17b87370e924cd4a2d402f801e00bc24980758c2e1bda038c35702c608f41c485e107be022a017c00f00e21bdc21d800301560cac054841f0d420004149821b050e04440818249049e51ec89a85df07aa0d5c11e863b005e01341ef89a910ee220445987f100ea06e47d08f9f0c3a17741df4103850e003c05580a90206020ca30927f226a003c2b082f70a2e006408d81450a7e14e40968b2105661d2415e945a8207040c0074291a20a0ea2143c00f0156000414980710dee122415d80a501520a1c0b4824f09bd0a1e0078087020702ac03880a9020644d40ce4185a34a3802081c00f01560004149800312120ea204dcd951b260f5c31d4071801e000437980ab0152) (q (ReplayFast.packedGroup 6 0x1bb447d800100ee07f41078283010e0b2417c8e9304820ea2141c0770002083c315819d05220a3c170427185f2578a120c07700024ea417783f6841f01dc0009003041d087e3d98ce6841f087c1cc82410002171410780768483000410f816182c201da10fcceb0482000403b83a9040e000437393df0c561714331860b064a1b9c3729077043d098604a91d08483090400483990751090600085c500ee18ac37381fd0cb90586a4092dc81c705843dc80e2846b00ec2e8816703124ec4a8e8f5882ef185c04140c1818205dc7e642238416452a0bbc0c102ed07169a7800082ef0a0c73e407780024d3c03b4161965a1efc071413782ee0de206fc6c30d6242aa064c2230bed02c63db8b2480ef01dc8828a0881330f7460e407780ee002401b816527be02640948ddf0352370a01cc03906ed01de03b8001042203242c6843f01be02c2071cb2716461ecc59240b18162071435880e28193037c0ce4089814a04da03bc08902ca00240b080768113000403b86e70dda0a3ca7280c9084101de044806100ee0224120809100024f7c00481650b8a00dc11a94ed20ee5184a5883ff013633aca24802901fa17aca364241811e09846f3423580b2500c0478de68133059400493df1c1604a2044c0770132022460a823514ce0decaa14089800201dc0b286e520ee171404c8089046a09c4110894115f508d67e68ffd046a412a044c15f0c16022457d4099848201dc00081650dca026482294271fc105960b28fcd270e411a04cc07700120984a30846d1209002604c80091f9901de000807705ff0844149407780ee0bfc148828d00021b9cb1c819c85ff0cfc1bf8de7182a000437686e705fe53941e8844f07ef118c76e43d180021b9c37694e502be15d465c931b08cd0dfe1bf83d087ab1f0459243d18002084414e43bf95de0e263df8af286ff0cfc00086e706fe3b747708ef51db23bc42f186210b6e06b41c4879307510e263508b7086ff0bbc120437b8f8629d21abc055184d0bbe00086e70dda067401b94e505fe113c146857512a20bbc58942ff9fce42ac0d68fa085df1d0c95e801f015908f68258ffd1dca0dfc822404f809e4482029c0531ef63a5c0dc904683f3410c1ef90468397053ca3941a38812125a0c9c575079105ce0f58172831f08a48ca857882ef2a8c3dc8aa8805b00b4a068adc82e74bfc4048adc82c7016c480408f811e13da0b0c617031d04a63a787612c6e486414440c18fc606c40d78eb2813300243268f7a80eb01d404c409b82c2026a030c06107f5024e17a931c8117144c2048861283d02262d485a5138226ec3e189bc80eb562c87b8c6680c301843e087c518c9018662287bf189100be1289104801f208446894330be20bfa000c06107a20184055800f000200bc03a8249052d01d6000800f00c202ac017808b00060184055832b02e60004007802f01120a7403a82f905ea2e9c0374089805e0184055800f00020224045c251052d0226001800f011225b41d540898006003c03b40338e163a840a2402f80020184055800f052e00cc007800300020224017816f12da0eac03ac1cb018101c66748ce2805f022401980010436000c03080ab0656107c007816306ae0e242f0808b04a60be41ea802f00e21adc21d8f9f203642640d68035100a1e0440b863b10f24e34043402f80060184055832b02c6000400780330112022c12983d500aa0be41ab85e1071205cc10d841f00ea00bcb14922707a6144c0d6805b00be17fc0bb8dc31ed2438c27a88cb0c3e2c8c39c88c106f61922045c32b06ae072c10d832b01be01d2044c0330002018405280a9001e000c044816b02de092c4b68bbd05f2022c1d58129084a4eca045c5610126489c043805b00be144c30a83f7089214ec29a841711110226019800100060184055832b02e6064c045825303f25954044800300c202ac19580010066068c2b241f98116064c001806101560cac0b980330112000c03080ab0656000450481a38c76094c1ea85df02c606ac7cf857d0c86052c52c408b8326018400780030116024c8828003047a064e001806101560cac0b98033001e29cc044863b02c606ac59487571f3e1dfc7d141739bfe3712049c3fd0125030685486a52155024e05480830182128203ac3570712058c0ce81f90c7500ce03080ab00650186030804101260002030c1a300c2064c03a8172846f03cc15e41cb8d561adc8574193834600040c9800f093e15b4251806102d20a5c05180a703964ff45de853b2b66530c39e948a834700040c9800f093e128c1e2817300c20a2c128824f27fa134c274419380060004007806102e6064c11b808b00e210cc0d183be846f0004001800f00c205cc0c98075046d068e2f8825b27ea068c3a280690f521504316938a846f0004001800f00c205cc0c982970146072c11b828785f24aea11bc00f000608dc4b683790486026211bc003282a50cc1d541cba7de46ccb0d419385160944124824f0656022c1e38b2307e6444457f417380c2003c0018001026b0a6c081c25100ef44146754061801e000403080770396029c0fd8103026a064cad984a3093e0fc4007800305ea0be40b98ba7244e52c490d8019046e1ce439b8749056e3fd491682bd19d232620c9c00f0006022c0388ded01131d3c3b082f902e62e9c9138089010d) (ReplayFast.packedGroup 6 0x3e8d98ad0801729640ab8a3a801311fc574400380060006004800b001e000412782ff0012003c005824f05ea4fba005c00b0012003c87282f721ca05a4a2493cf0445002e004800f00c605a41cc805722724fbc6da85910b3e002c02983a900c20aac8dc400b8012003c12d8057047202140008009001e005c03180571b6a44e41cc825b02be0ea402484971cfe45e400581f8810b002400780570732096c11c8cea80af0e64004800f04b6000412a934f010a50cc1488ceb00a6185c02b832b038a0bdc28340578002003c1cc8009269e021412d9433052233ac02986170e7a08740cd81690cb2194c64682e705ee1d5c3b0805711fa1c42042c001269e0024007839900c605a4a9294050b22167c0298bb10751015e258802f1d5d002e0dd800a809f004401f9334805f0b6c16e40178402450a007c009001e00bc1f6400f80120004007801700ae00bc11c804e80df164419e404f9412161c373804f084617940dc934f0505013e1058242802f003c017800104220a5a007c057177a00bc00481690002003c00b8afb06824b740278a5e802f2ef40b48a090b0e013c315820b2836014c2f785c51b6a5054701832523a6005c0338b1103be1d547e0400f80ae2ef4017800900020304037800f0f56013c19f8341013101be047813680af00bc00493f50002015c36c82f50269015e004802f27ea01bc17b82f500ae25dc700406f805e00249fa82f50181015e00086d70daa1894017808b092e0bf474b8bcf208d00be0048169010a09441248bbd01be00bc02e818719d64aec1bf82f70a6e14e41918412805f00040428103269e1bb403780df0012094414883c9005e0584222840500ae125a0b0c06f00020214081934f0dda037c004825105220f2401781650422198c70b859b034a0bdc17681608207021408180df80120a1c042806f00020a3c145800904a200bc9a7807505ea081c21f83c90326037c59142079be2385c0d2419585da0652042c06f00120004042805d04ee2ef41bb8379046a081c1d4837b244e0dfe02e82f70a2e06942c89203249e088a1bdce2f1c1e06dc6e24379801202141bb820719d50dde13b805d0ade229ca198223244d09de02e8e1305ee489a103c009050e0216037800104ee02149a7805305210216042956d00de00049a7820684ef01bc00480010be20214345827707520d069a7805284ef002400082f5034a00348c6820780a62822042c00100de4d3c029834080df0214004806f00ba068e01b817680df021430b800902d2000436a8bbd15f601bc37286e70752125c11081a3065609dcaad84452c95068e00080850dce1b54103826280df0df400080850daa2ef437286e70d4200242f7821b02d22bec17a940527f6003400b804b14124d3c0d1941b015a4cb4256806e850b0fcc5914085800200242f785c502d20ddc0428bbd05090dde00080090bde17140b482f5280a00741bb946d01c50ddea02801d0bde171430c851302d2189450393c522e23e4a142d46d19d502162e28625010907160e28e96847b10fc2514103820600220d1c1e1040e08f41428831228a101c0da81a2867f05a42f785c51afe186219ec59b0cc50a0e7d08ed904763da2111c05d0a2e2c6a105c62b04021744a4b4085810a33aa0e2ce8b03c639a20d1cfa10b763da20b2c0010b9e01dc02b81a2811f4b7402740858be205a43498da080ef137427793968013000403b808500121a2c344808f02ca195c32a8dbc82cb021403b80090d121a2c04780010dae3fb47e986830c4a44ac8e187a8811f01dc00080090daa1b640e28165010a1a2c96e808f14bd002600480c18bda0efca9583d4801300040048283052e021403b8625044602ac105865b281247b447d80870181088e000800905060a5c04280ab1e350026042856f00ee000419e8223038a111417c8009244e00dc11b801b140e04a2004c0090681088e19e807700024a946db822302ca29ca19ec085000210fc78d80008507021400080770c4a1a4c34882830732094c145923f0cba0cf400082f911f65954043819d27650cf6042800107320a2c03b9247247e1a4c25082ef8e72275a141c62502ce17446d040d781ae0aca071c0e3075505860a98e00810b0584042839884832e64631422384461b24361904684474114362909e818306742714085800203040b08085044601d40ce82f92bc6084401b80ad088a10fc11b4161810a33aa060c085000201dc31285c5067a17a486f86952aa6196a042c001010a085403b80010daa1b640b28a08810b00040609253000201dc31286d90daa1b5c0b080c102ca021422282f9046f021c913851300be1002042c6630b9a173c2ca803711f60be417a8241010a00647fa82b7046d09066178c310f6a30aa060c07700021b5436c80c114110586000934f02c1083e28487270ec507f61cf83a12a4d058603b80010daa1b640b283a880ef058400080770e7256046374161800201dc0fe8161234107f610781fd02ca058403a41fd80ee00040fe8161041e18ac12094d12342197447f82f900ea0674af18039296e1584984424199d6058600080772006083c0008161048210fc37f4271802e4b1a120c0770002058432c828304820a3c1388e92848300040b08659041e0ea4120829282c3083c17781650752058400042ef800201dc31581fd0cc6)))) (q (q (ReplayFast.packedGroup 6 0x74b0b400dac2e09c4006801b00b210921a0ccd3068234ca1bcc12500f10dde3c68cf686831e1c67a42edab4a15a402240178f921f4c41d82ed002e2bc2176c83b05da1d4c00b87b1027e07249cc82dd864e0b7219fd24321c50bb641d8753002e1ec4193813f03920bb41a4833f06190bb641d8753027e072400b87b1064e0bb419fc2f705b90bb600b883b15020bb43a9813f03921ec4193833d94960c9657a8af3158601148ea855305f90c365258af515e62b54561878d155d0b7657a82dd15e50bf6411956085070a0ca008cfc810b021457a42ed8c862bca16ec767155e01146818a2c810b021452542839fe60a0a151cde924510a0e9ee8bd2813b042c567405786aa1d9c72d92d323662b2200bc01700ae1f2455f4017854648ec16e80ab05ba0d243e48057013a1ec41938017009228f200bc2dd0692156c04e87c91e8211b414180570f620c9c00b944d0ea63fd41d18b0f0aaa190458c8ae5081e4c44910842685bb0df4151809d0f92143c14180570f620d3417680d305ba0114548871d0576545448688a524ba25e405280a926310b76151850f0f62027402b82830f920bb406982bb06fa0d3419382fd152209ec321883923ee257416e42fd8ab63d04389843b1fe90bb619382ed161e0bf41e9838b05ff0114ab2890d114a497451e42fd808a1c7417e921f1c090bf638e925d23ae2de2176c55b1e8211b4193801707a651341c58643161e15541768e05121a223c9088b1885db1c4c09f81c885bb464ca7942a385460274afc82f72be2144414180570f620c9c16e83492b5a33cc1768be717b6300c150871d0ea641e2176c0450aa60bb216eca5b05ee011438e8a9104f6190c16e42ed8e3a2b4c64e8ae485bb47dc1ac8ad285b7497402242a38f92015c148ca3d050f055c52d428380ae1f4c3e48b2a8487022c59541038ab6121c7a0405780ae0d2404e87d30f620c9c081883904862aec53d819384f6064c5554243a47605562ad8f4108da20e428787670f6205541218a2314fa0e2ca51851f190e29e2121c8390ece09ec321819304862b2411a866b233237bc56288e9050623aa121c83901a62b1c6b689031d1e2ea4a4c415590722b3c4a5819312ae2554546804504da464c552410380ae0d2404e850f0ece156c3d8832702aa0bdc0b281032b8a3d0413d864308da090c1438a5118ea19ac5278def233223a4475828314990a1e28780d3289a293c5268d6d121623bc36985fd147d0a0e448883f07861464aa842438c8609ec0ab8243146609de335845511d237ba121c36101a628c46b68207a42e243a0b0c6411ad9055602b8349013a1f4c3d8832702aa058410395f90446064c13d869c8447481423682430916121c11142438ece29f45648a47008a19ac1b096132ac9081e19387d3013a0d240b087b103f3571413d818703270c241ad9214830f28a40ab8a4682c32b3c4a5808f2bf22c720aac057069202743e9850f0ab60c9c0aa8abb1e825134069846d18ee0594afc8ab115562acc0228309074a49a20aac7b115760594afc81f91489015e02b923b06fa156c04e80571e8211b40938161069a143c3d8856b064e064c103944d01a6061c39e810b02aa11741cd820b8ece0114956871d145e082c518418781a60c9c0c382770612322448a8243146109de2ad944d002e088a0c3cac115b20c2432081871229081e2ad8f4108da46cc1034243907e433211ccadb18ea2b62103c20706aa08e41848733191201e448b884b21da133c5194239815608d65648c75158d081e3b38ac114562b6c28f8c7515ae466456c41938f622ab40c9819ba3662aaa0c9c309122a20fc98880ab1565015e1be819b013a0bdc28795f9240a11b40b0834d0f620c9c0c98057008a252c52340578ab61ec402b944d01a6081c3c68223808a2b14563821d8e3a082e320888c80af081c3c68ac9108e245402b8044840f01144a58ac08327064c0698aad15562acc18488232199064e0fc80ab032507e655a8c7503f2466455941f995622aac02283c3094e13ec948419b82c20df41a6816503c20274287855b0f620c9c7a0846d03f2112ca2680d303360d541008a4f219a243c439839104fa28fa100c3550ece055c092891f124628bc51890cd1206243406688531d1e221c185830d24821e7415184d5099213443988669029a217c4148825009a448c2fd83e283f30c9c0e28a5118ea02ac52741c582ae28cc63a80ab1461066e51581571491064e5e38c751789061e41f8d6c82cb29140ab8a2682c302743e987b102c20bdc56795f924762aec4a58d1f0f1a30020b0c7d30f62040c0afcabb15c228e464482d282071f4c047c103011e2cda081c1571471027604e8103027e4e62081c09d0fa61ec45948103026f57c4596410385ee0c9c0818349151e04d652c827b240a11b41b0839110da21bc7478ad10e66396c3cf8a030a46199c58b923d09162c34580945308520112081c2f72be233cc0818be517b220345cd410395c62af49f38ad0813b1f4c005809d16521f241a48a8f04f6156c3d883271e8211b406fc839165a2b44a51835b154e0e44914886d015e030cad58b16813b002c51d87c90f622cb404ccae323662b446448abc811f055c52b408b824e1dd425f8ecf013a5612042c36d15a9015e41f8ff68093011455f8ae50ed6340a00bc13f0aad) (q (ReplayFast.packedGroup 6 0x55ac8ea43e99bba569a1f1d32b1d390f7600c8b7687ab190428d43d194ae1ee452d43c988fe4cf213bc27721d10efe3ae88be8757583455f43a7ac1627521d2c6a320b9073ea948133020a490c0e78b92871728c4061898114650dee39983712bfd0de66478b92848f09ac123437785fa4f42151c4bf0546542a1a0c7bb238905ce0d5817282f306ec0bc433d8a6a1072192c24f07d1083e39b820e861b13b427342ff80163a6a176c4e524890b769bc962485931ecc2b4429186523b32141c0c305764a220eac77903a909de8fc955c8003000482742718f620002121c47b15cd08e6346935e846b5144a2e42238be21bfa10ec4f90089082e321826f0d99081e51d815d15e5080655380c3162d07e63df87b51a510726580806d14e905563df815481431f1c9bd80a0838b06340e08fc8832714243b14107824a041a0b0c643285d057e2b091ef22dd05562a793e308f220f209ac00b1c01041e1b4947481bf41a48f890308177038468f40b5a6f602d204ec7b302c1006e1d3801b0bcd002e005886280fb1e3c90f925c80af1c4c413401b874e1eec3e08b2c802f33cc141400d8f763222005c7c9001a57e4006920508da006c00587d70f620c9c04e87d3002e48ec17b8283020e02ec02b813b00fa037c3208161008a0d044818e8f111a475438e8cc880fb2f0c5f48bef043a2fca02bcd1719b233ec1bc8bf4802f027400692050a22002c2ad87d7002e1ec42b5807d289a0fac02b82f70619041e6a98d4719b633f45fb8d1902762f4206fcd1519ae1e3456740bb9a7234ec66a8beb06ee343a02bc2bb24fe015c0af89412511027600587d706922a0400d87d32ae600343d8832705ee1f6c19e401b8f92006c00681352409006e3eb9509064e1ec43eb800b0fa6006c00692050922121c04e834915020bdc5798643064902766a78d511a5e350c69e84fb094e0f0c948805b85ee2b3a006c7d7001a002c516401b8fae54243eb800b002e003400d87db1495006e04e8b32801b1f24006801b01be0444005855b0fae005c3d883270a1e05542548913020e25044a18ae9155e2bd42aa86410f0e15a40b08ac315d6240c39e8e8f00b63b1c04080bb1531041e3e9800b0fae2bc2006c01b0fa6037c088800b0ab61f5c00b87b1064e2bc45748aaf14960034a268aeb05da1f2457a40bba43602ec083413b8aa6011200dc1110016156c3eb80170f6215ac04e87c90a1e064c254891311fe4664040801b003a016c3a3873d039204ec922830c83271f240aac11100161f5c3d882dc817702ec2d740df80161f5c579409da3320032005c7c9001501262b5944a80170554005804904fa29da024c1550092027400587b1064e037c52d8ae51e2a2c3c59682072199012691d804882bf572493f41558fa6002c59540df8156071404ec7d300161f5c00b8349013a037c3308b2b165a2a44a9f864315220a749b08a7702e23e0a06fc7d306920124902800b002e01ac3d88103233204d45958b2d15222c6458180452a7e190c27d88850bfa29da04ec00b157d01260058291013a002c2ad8017064e00347a083f101be28f43d880490ea63a1206fc55b00161f4c04e8017001a46641e983490716090c7a083f10a1e1ec455f82ff027e50ea04ec00b165902666448bca80bf190c3238bfa801704fc00b856b0ab6002c02f87d30fae0264a26809d05ee0d343c98cf3041a080c10980370e9a51eca30828904ba1b2c6d88e1d1c22371c1618b74813b005c005809906921444069855b289a00dc16480ac813304fc04c800b240a005c3e9809d093a0fc41f583d30f26017c288856b05ee33cc08c874d0ea613d472586cb1b62390c70e8705058e1c8204cc7d30016005c902809d093a0d243eb829d07a60e2c33083f11cf6017c3d8832705ee02640af80df02a9027604e8192838b1f5c1a641938fae542204ec00b240a04d404e83490fa6017c3d8869d05ee037c0af92050cca0d243eb829d02a9057e55d8971159d055613d864320a504d621d8e7a81bf0d841ad8bbf04462b3a04ec34900161f4c02f87b1064e2a3c17b8099826a2ca202fd23b0015015e07f84af0e9a13d2005c55b0fae1ec4193805f00ae1f4c287808f0af611b40058099069a05940f08a1f1456071422580d3289a080204cc05f00ae1f4c005808f0a1e156c00b87b10ad60c9c0ab8a4902ca56c464484a91226061c39e89070326020202bc05f0ab6005c193800d0a1a23b48cc944d0af60fc41f5809900ae02745188c75146502762ad850d0af60fac1f8919911da15ac5af8b7d0aaa037c5c08e850e261d1c450809d239d037e4a582d280af1ec42b5815f0472015c48a883f02c22accad88c8909523a1411a87472445026602f87b1013228ea02fc34900be57140aa80df0fa6017c1a4855b002e1ec4193820b011e055c7a081f904f611b439e827700b628cca2696168417055406f87d300be0d242ad80170f620c9c04781f90e7a016cb0b8193a33251345278c7514a1055602f83492b8a1f4c2ad8f4108da037c02f87b102aa023c0b2815704f609dc51981030916082a0aac0df00be1ec419381652b62287a06fc00b00bf0d2400b8327001a0f4c476838b00be20e43d8815503262aea02fc0170ab6003447683490f620c9c59483d3071609ec286857b08da1e4c06f405b80b6017c889400d801a) (ReplayFast.packedGroup 6 0x10b619b86ea8853153ca3e44278e9610ec293442380160a8a209c269082610521fac97b03ca07cc81843e787ce0fd427a4421a55610847de81ed1eed10860f481f5206110760779326882f01a40ca43a5874a416483086a720c50e961d286b90d5a41921d2c3a520b5105676986b50d824352209c6af0d8e4342203cd791d92449c0c1440583da3b5a200c24b052d0ffe1358f7d1eca08c47aa43f7a83229ba1f6d103174909ce13986d086a32bfc1a843c98d363ba21d8c12d06450e2e56c8c8915650dde38e80e124d50dbe55c878d15bd026604c8d9886973fdc51543458c821f9c9b7428b80b221940974277873e0e74200425b9a0e2c9a10fc39f07420aec99586de8423188ca1a4201868a2f841a28ca906de33c20fcc3710cda09da0efc21f19c5068632087331fb501c61a5948500e103de3ea8398813303bc1d8840480e30d2c07b82f505f220ec03880990156138c10081a1185e31945a38c3d1882322449581df18d9068653281f9034108063d8839883f320ec0fc8acf1876308c61b8501125619045e641f9907629c42a78501125615dc0ef88b71d1e484c618892d1799068641d8b3d16862d144b2896316762cfc63e854f0f7e3f2c198864103be2d045a4919306ee2ce204ccb9100e306843d8809900e220ec17a834b01ee2b8c07196550e1a25b41cc8a0104b60a2c55389a715a10686038883b164a01c417a8ad101ee0d2c17a82f910760264055807115c6068455e8c89165a1f2c38681f9073223141458cc283f31f2cb2a896d03be096c23c89b3040106865b48b6116fe31f45b7854d03be2e2c399921306ce08420c5c7cb262901c604c80ab10760bd41a580f7031607e40d087b104e21e0c03893172caa1c344b6940f14020c020d0c83b05f20bd40d082d307922e0a0d0c83b05ea0684566883b1572322459387cb0e1a073a0d0c83b05f20bd4a508c7d03422dec98881df12064b445c241f9831620ec07b8ade831702ac17a80f703162b3c56081a103f20cc455541f98a0230a456341a185ea0be4514418b813202ac41d82f5069603dc0c581f9071609c43df81a087170e2c1e48b2b07d7322455d43c9824e1f2c98a870d039e05144e989d107f10e2e280854f07160fac55f8ab30e660d9c1e443eb8a0232241988c29161d0e2e093883b0f964c5c98a870d03be503c0a281cf1eba24d41fc41f9831620ec17c834b03f209c43df833116bd07e605582f9107631f40c5854f05ea0d2c07b81df03f22e245af873324260d9c1508211a67a245c265917a83f302acac290e301ea28f41c583ec83bf1f2cb2a870d12da0e6450092b12055062e09380ab069603dc0c5850115c22ab43df83eb127a24fc45c860924ba01142af83f90289062e17c80f71455026604c883b164a026420383fe80e3062c0ef833100e1077e0fc8d2083171ecc3df8ce70662349204cc099069620ec13880f703162b840d0c3311575062e04c834b107609c43df81a105f220ec07b93828133062c59482f5159e20ec17c80f71472077c04c8c0519c634843c68d8281332b3c57081590132296a0efc0f705f220ec17a8acf14720d2c3e5870d07320a2c0ef81591645077e5dc8be3118a2f2a0c5c18b10760be420441cf85420cc483a41a186622ae20c5c83b05f20bd41a580f701560fdc1cb828b03be104c2af850907f6073c0c581a10fba39320efc28b072e20ec17c82f5069603dc38684530ee6028c0ef821100064e0c18083310c822aca1fbc83b05f20bd41cc87cb0826157c1fd841507ee28a220ac415082e4e0c55c8c89261a302220bc15914b629146448a48882b4e0c513930d143d104e20a841307ef0fdc5664415882a105c5938d092705105e022938302b2238c522441598fa105459a8b5d16d61e345c24415a706289c7e58044882731f45b28b6716ae3f645b141cf839e482c975907a839f073c0ac83f714864bc4ad144099476101c59243e98ed60fa2202d45511310fee1a1930b05650fae570936f15b10fa61988d02870f09c485642db8ede0b6a1a2c34517aa0da4650434586ca33b2171cec5072a1c5a16dc733070d0a7e45f811b0579074614f81d11fae3d8a063d55f018e0edc00c84b881ef20ec07b41a183425054a6185910e7637aa14fc1d11cee06a474341d19d4a3f5c7c441cf947a28ec5148a390f660faa07bc0f7265246cc0968345039e2e4c0fd934881ef0bd41fd83e90abe07441a291e5053e208417a82f9146e4ecc07b8bb71812301c5ea8bff17922cbc428925c81ef03dc5928acd164e1ccc1b982e31092182416d8ab887d30bd41f4419f8342067c2ce91e087d31014088812d068a4c240538ba724da07ec0ff83990e9a1d7c3ae93b307d222fc5ce9637120201fa202c1d105f228da0e8c2f503a20fee1a281cd26ba19ec771877721b64c220e8c3fb23664ca40968345172607440e782e12691073e87784e126524d6c09683450ea6073c72b853125ae115c1ce8cdc839f43bc8d983450b4e029c0e743ed945228f4512837107da23c21fdc2f5080a0fec203c15914b110161fd83ff85f228ea1fdc3fb07ee208417c83fb07fe1ed40ac8a5a87ff4ecc0ac8a5b07e6290a1fdc2f907f6520c59843fb85f220849d98a1f07f61ed497943fb87d64bca1fbc159148d0fae51283eb143d0fce597837107db4b5494143eb81f6))) (q (ReplayFast.packedGroup 6 0x55d44ab80270ab6143c00a82bb0ada0314093929724022514069857b0f6211b45d48933043e250c4af895b1276540c0d08948818b005492c8942815b0f647604027802a057ca3789428047057c4c5401d83ea3e2200ac027003a01c415d8189024e4c3c00a87cb031603147e98296802b06240938071002a009c15d856d004625142b080ac804f007403895b90ac2009c09682bb052e4c3c0c4402785760e741cf90f90db254ea00ec071002a008c056883b02be168c2d38561003a1f2c013877b256e05ca013c2f5068e04b415d8071004e008c087930f06f1043e1a3812d003a0e742b0815f004e043c2ae92d6821f0aec2b687510e8e043a00ed3490ac20e741d0801d089203140c4c83b02be05ce7418928818b0aec2b68127128a595422f896c803b01c415d856d0b460e7c0118597003a198c32e856125660a7c3ea8173018a049c9a4894482bf0aec2b694370b4e009c15b815f034e0a7c15d851701a602ac11c856103fa00542d1859704ee04b44c881890cba0c3414e814505de05bc18e42ef94de095c177429d8576069c05585a30b2e057c14f856d04ee19746128485002a06244c8851701a607f4a1b859f003a0d1c67587d907d20a740d2808303a10c360d380ab02be0a7c1d084ab057615b413b8561025a151c4c8851701a650dc2cf801d177a0c341a38317053a2712186c12d03fa0514186824b06390c362d185970cba00540c48239057615b4a1b8a6f118e0bbe17c811b07d233ac3ec81d0853f0aec244868d20ed09de00a801d004e069c055922b0472168c2cb865d05f2062414e834d14dd097e7bc8f87058e3c0212cc3f512f6402c0f69068834f24dc1ce8e7b0b4e165c39581a6847b0e3413841a782be07f40d38023002a02b42d1859f04b20d24102820d047a433c186825e84b3169c15d856d286e009c15b815f03fa069c83b8023002a02b4038851709560e7c2cf8597003a09dc12c8117299a069414695ed09ea433c3a6874f22fa0a7c1d442778b4e0aec2b69437004e0adc0118015003a415c15e41fd802a009c2d5828324fd069e0118015015a057c15d8693047a1a342b694370b4e009c00e82b7034e07f482b825912e60aec2b6839d0ea650fc3ab929b023249da11ec3490479096628b82bb0ada0e74255839f022e046c27a874d0e9e0e0211ec2bb0ada04f40a18944834f0aec0af86930d1a008c00a80ad00e2168c2cb825308be096490287d919d6196c90280710a2e0aec2b69437002a009c011801d20ae069c10c83510692005c86041a7857615b41ce801509560e7c13b8129080505ce15d8e9d091207f20afc01d057615b4a1b8015074212ac1cf80230b2e05cc0af81a70f924acc3e59611018a42f42359101047a10f43d285470156264409e823903120a6444f89aa834f069c0b9415f82e6057c0d3d23b05760f8c24490bc82bf069c0af421f926616fc03880b904de255a0d3c17305760e7c95980ab05f20a620afc1732c2242f415d801d00460314880839f2566145c9c2823d074211ac1cf82bb256615b400a84ab0046167c2cb80ab07ae08e40c48a6f027a057c17c93a082e7169c15d856d286e009c15b859f003a069c499839d002a168c0118597015a01c473d821f2be2433cb088bed018a42f42df84a320ae0a6c19589370e5601c417783fd022e0af41a48217040a227c55b8e791ffe3f3c7be81731dcd0cae86781190eba510210fc32b2476087c1f1432b865648ec85e432b8576145c1ce8023002a02b41958791253601c42cf801d0ada50dc0d3802720ae48ec00e801501060aec1d0839f0046031423586e30db622fc1f4c9a11346056c4be432ba4760f8a11cc0b908c648ec11c40b981722a4423190c3125e29ec8d9912f020a121c1598a8f0656288c53e8a7f07d2011423787cb118a29e2243c48708c7125c520846302b60be45404487868e0a8a21ad455086911be093930f0576464a05cc463090e05642378a81017201142af832b148224c453d81271d52115c2458a7c890f288c2378a8105e629f42378a81017201149b182f3090e31fc07d832b14fe484c48b884b0e6643ac53d446f88c60df40ae815b096211bc53e44b19446290405c80450abe20e41a6841c88df2a3c1848915107e288c231854f01720114a288713100211ba11cca8108c6057451140b981722a04231815d144608e4243d23b148108e605c8a8102b6118a05cc23905e602e211cc23914450d1627c854b068908e624380b92366290205cc0b9116e3a3c53e832b047229045478a7d0e660cac05c88b71d1e4944acc84b9068e29e4333935f150e27f43358a8c8473475454740b98972118c2588159017202a4052892f12624c6452040b988c60cac2588159274a12e41a3812d09f2290454293292b0a11fca4e8a8d150e08e405c837889971dbc39984ca889b201c07d8125029a113445544cb81f60494a7a87a0897329f453f832b2426245441f8a8f06563fdc53d44b185f2288a24bc9b108c5121e0ac846395162a842318a8f066e29ea231c4871516156c0058463028a049cae24463890e5714231849714f22a2c1af855b151e0cac72e8a8d12c209d490a4497807e24bc248d33105065612245cc8914fd121e34e8a8a88c7118c548446fa4762e82231d5711515073e1fd81ce877f0efc0e8445d824a217221ac0a90111) (q (ReplayFast.packedGroup 6 0x5421244ab802a51b2176c01505d90aae00a82aa892f00548b8448b802a1cfa243c015176111ee00a865288c7005440a4459802a2d3222bc0152485112600a9608885f0054b03442d802a44a2215c01508ad04be00a812e883b00549cd43f9802a0fe2201c015205d0ffe00a92d887ef00549a84131802a04c21fac01524710fa600a886487cf005440c43e3802a44aa1e8c01511310e9e00a9106874300542d64029802a00a21cfc88b08550e76038866087034e1c7ab407387023e74039904687030e040f781f520c10e067da81f31f010d8e0f28e6286a73e8c7dd81f31f0d0d26a0286f8817301c41fb80b8867f005422c432b86760cd4624430daa8a2bba180c34718dd0bc605280a905b10bbe259804485c7386c0f18dd685bb3efc7d684b31e210b6600a833e8577368c6f994291b4d00ae365802a853b0e5417d4291a7060cbc142cab925d2291213cc015160e19742d2862528d9017e02f829c84af28945149303145508969728b608177060405d41df868e287205dc0bb00e202e455d8c77085e0e4c1ca81df20d209e453041df872a0e4c03880b9157631dc217800b050a30ac672827903be414c88282f910420bd41128ccf199640ec1b182d9060a32647ea825720090a1655d82018f7e2af205dc347072604fc03880b9050a080405d842f08e60b3c80482f52b390a1610080bb085e01c405c8393072a460494c82f905ea089600582b30e1a4cc41714201817601c410285a1129a004439140bb802a0894217802500e202e415d83931ece460409f847305860b1c7ba80bb26a200541c987b1085e0094005807101721d5c17c82f50e520b8c5d882010be60bbcacb8159050a017c14840bb872601c405c842f058e3dd416191810eae0be416e8f831ee23ed418286c501762db216ec07105ba02e2177cf831f6a3d7c36281b104810b8e14f915a85bb565c0708044857701c405c8393072a3d9c94c813f05863d3c795429f87a20564aaa42779b92372c2a34225844a01c4896813d028608142c985a10c661caca1893570e450896038822504ed0a7660582918c8a2ff2142c2f517ad09de09f8dad1b560862112c01500e202e42178393072a00940058171027e50641028593176201d49bb8efb26fd087e0388347043344b404a813d028646b20fec28528ae07f423c8b0883fb515c58241a785ba2d2a012c013004a250207fc0ff0ae212a428594511cf60484b02874907cd02ae0558238834309d41af921512c100960d0802502ba069a0f5c713038b514402241a7a47624820d0c92702b60096012895081bf1d140b4816d02160bc2012d571002625044a88025124e055c49a80df12a206844ae800b04d2059c0b6892125360bdc3d881a7038a04b46cc893912e225620e2c9db085a27b20d3c32920da3e5c16287532121009601291b312710096012800b0ab6107400982d705f5009601281270ab6002c91d92d683432544005801302d605b418e81a113b227fc4f7829106a6279c8d98994834305ac0b6895100160c7400981a113d20d9c1b689dd2366261a0d0c16b02da002c18e836106b60d544c291b313b5037e06f895081cf3bec9bf8f1081bf05ac0b3800b0042156c28785a50b3215ec907843f01cd008610c8a6f0471004e0d0839503420e4c0d08013133600841a381a1133605a419382e30016272c03880b91392037c4e382f32366259c0ac897e81bf05a40b3899b03a205ac0e28365136a25fc12e923b21c900864ea81a10016272c03880b902d605a41d387bf15760bd4410956d138e27244c789b48027069c06f81eb0342002c03880b90b5216940b581670b3205b40098347133e0a847b38143027a197433184372ada1dec17c8ecf2765004e03880b902e205b40b3800b02d60d1c00989eb054208947b3401399be05a40b5825d00e202e42d28167002600842cc81fd043e05ac0b3816923020b647af8f531ea9089666f816902d609742d28167002600842cc821f8cba1b5434695d9117d07f603880b90b4a05ac0b3859902da07f20d3c0df03d606840058071017216940b5816702d216640b681a702e20ffc4de834713720a840fecf671f2a198c21f85751f1d069e06f81eb0342266411282a1068e267a06fc1eb0342002c06f82f513be278c03880b902d6059c009802102d226740b883ff136e097466f868d0d16279c3da95d903a1037e0f581a1001601c405c85a50b32197417a816b02ce278c0d38acf0c86037a0f5c3930341069e4ef8acf0f7e278a0d0c5a902ce0094009859902da24d40d081a726ea310c39582bc834f1f5c0d0c071017224d40b5816d063a09dc2d281670b3209c410f81fd0342069c6458f8b03d64544180421f80e202e449a816b02da0c7413b827102ce087c96d427786760cbc4f6421f82d6059c03880b914de16642d287d50cb907f60b5816d063a24f20d3c1a1126a01c405c832f02ce009400983051f2e0e5c161812318863ce20d0c93500e202e4197816b02ce0094009816d201a3da41618f19072e322c6218270831733a40ef8ce48147028c11c41898ab6002c9934173a02208e20afc5312675048e1389092821f0d2411c40c580e202e4062812322fd03161978078804f11ec865402388e63d9c1638f74802b005401382bb0c9e254a00ac023002a250a013c02702be2492013c0270ab6) (ReplayFast.packedGroup 6 0x19d60f881f31cd119ce74f8e7103de3ad2337c1f51efd19a60fa8e968ccb02440318028867b1c0419e86f88cc728a451e894b14750c5e18b859e8cc306cc0d88e988cbb580467545b5a66247d206bc10b01ad04762da8762808f045c08e80468c931f1c24546458cba28fa12fc25f0c8a3c841628f288c8b0b0c6e042e98c9219120a7cf771e3e0b3c81940d985d203640a7419f85ce067a32fcf891e560b3c835465d844e299a32cc0711c0101f608483270e3a154c03e445b8ada116a32bc1090eae18d2329c70b2b11193e81f8f2a8c7b005ca7b40e781ce3e5431e90848c9b005c8648fab058a41ea324c6491f520b1c7c64649859e0b0c83c46459e5e3c1c1628f468c7f43247d582cf1e9118d631a8fb31f1e0b1c78446358c6a41f41618f4a8c7b0b3c79b4635858a0b3c79844cb8212002c0388aef09962b7c51b8acd164e1edc644428385061092121c24315dd18be23f862f061911fe577847f15e118be317861b2a6a002469b461b8c362bc2317cb231a6a54d430d4481949a120452b46238016186c113838f08f2294230dcaef08f22baa1c7c00b14aa089c577430f861e1792185c24b2b09081e1038b2485b7396473342d19582070454a4227844e0bdc1684227844e002c0ad8acc85a3055c0a3800b2889089e0ad8226846b071451542278016186c0878adf044e1ec416d861b021e04241ac82d7028e0094005832705420494265876b16a21f041c7830b0e5a2c8c42b87a91086212c3b882df056a08d41f382d114e206b41069038844f002c1138b248b7b1a2c217422782120d6431181250542186c0a383270ed62d443fd830b0e6a215c42d88531086212c403890305be566c02a8227046a439c1688789006206a42de93328c47002c30d810f15bd0b6e30d810f0212002c193862305b6056c56f46238016056c593461b82b6186a30fd5232ad24e2230dc00b29f2051c265837d046a002c30f81cd06b20c9c30d8997164508d61be800b1c020424389871d0469187e265810906b2002c59383090f6e247443994f92bdd18762848dd48c371f04b0f46158e72447a307c5a52ad1132e0058b248933154c3f5419b804a0bc2084c10900162ae2084c109068e12640cd861b1489066e084800b028e0d1ca2d40fb8e6603ec48a84cb122d04260cd8109028e183a0efc2f925d1066e17c92e90213291424c861b148a066c3d883ab225e59548828109157a1efc55d956d0d124d320cdca4503be066a24cc61528b1019607884a907fe109403284988c3748ec5ac861982ba2aba279c4f321c5077e012923b08de289c5568abd0a0246cc5498aab03be0ed61f98a60871703c41da419b948a186491d8a2723661854557923b0c362aac0cd8aad03bf01c40938abf157a1f2c0ef930715264c3c4848ab502aa2aea0cdc19b155a18540129213122a2abc41f8071157a521c1c58a6101520fcc2488a928c3713e42808b5a8c33291430a8347155d185691d815d144d183e0e6800b00e2516a20ac63103b908c68298fd5046240120edc63103b5104e2e885fe874b0e9420986bb082918061388e3c89af0bdc1a144cb89ae0f0426541e183c24c1226fc1e109bd08660f082188547078415145ff83c246d2200c1e122e509e60f08278834f07840d3423983c21002108c2110471108e0f0842287db07841f6407180e208e2037c1e100dd17f60f0926281430784050437983c20de205ac1e1016917ee0f08b068be3078470b426183c209822f6c1e1194d0aa60f082a88a0b078428245eb83c2224a1ebc1e107ad120e0f084828bd30784a9045e7a8f208e22f2c1e11e4d17860f08ffa8bb70784a0c45d783c2176a2dfc1e111a911ee23d82388b770784a9645b183c236f2220c1e1088116be0f096388b5b0784a0345ab83c223da2d4c1e12299169e0f087a68b4b07849d045a383c22b2a2cfc1e12b2507660f081d88b3b0784acf459b83c246a22cbc1e12b6d16360f091168b170784a62458583c2527a2bec1e10e4515e60f093908aef07847e1456983c237a22b2c1e1229515760f092f68aaf078495c452783c249c2291c1e1118d147e0f0912c87d7078487d4215842a08e210bc2170471084e109823883ff07fc11c4203840608e2104c209047108361068238814f029c11c41fb83f608e2149c1e105250a5e0f0829683af07840eb429983c20a62146c28d04710d360f0866283bb07840ee41db83c2076a18fc1e1063d07360f0834c82ff073411c408f964648d40bf8b2300b60fac096855b15e2002c0a2895507f2023a1f5cb2b15c2147c567805b07d628e228fc51f00b628e228fcaf102ae46cc52b451b806e00fc75a81131e7d1436138901e8a170d6c997405b85f22aec0128af1084e016caf88b2912e22caa283c32f0676349a044c0a9011113ee1638f6689ef48ec52b44efa0be3c941678f7e884f002ca288e7b01de026421395b489db034427681e503c6370a276ce0b03d236ea274c43f00e5139e11d85d689c7578c21243499c260d220c8d1690321137e04a83d71c2d13765e48ce706e6332a269c2712165133e0a094c0886b42847cd81f120890dae21a836b254e14749b84435a842547a00ac015086912e600a95f68133005404c428b802a0a2a259c015291d12c600a936c809300540244089802a0222241c0150905126600a8498884b))))) (q (q (q (ReplayFast.packedGroup 6 0x77c204421f962e1ed4589400590761e4c17c85510a060f0c002821f14121004138883b0f260be42a880e300e21ec417a810506060cbc19d830515c659642c3440190761e4c17c8551141201b41e9808700de038c32a807102120d1c2b281711ce60d3436b82f503060c0c23a836715bd087e3c982f90802079e08483d3107615440388a09010e01b40b881811ce236346c583931cca079c10f8e6288030f0c41d879305f2154428183d300e22824043806d0b7220ec3c980e314120be42a880710cd20a3c2c3830505ea0c0a182c5670e6603e4597884f109622ac48b852106f5001622583d310761e4c17c855101c601c43d886670f2a1e5c3388587051e596417a8303060a001421f86f90c222824043806d069a465c3344363852209c21a6c10907a615440388a09010e465c03681711cd5001641d879301c60a3c1e982f90aa201c43d886fd0c722824043806d000a11d44a88b2515be0ccc138810900fa49d4022846f14a90c16037849b0df90c0e56687b515a107ae7fb81ea85b711b47a042bb8606334215cc6a118262bcc13e8b28856f0bcc079423184e23e920fec3970005066696d898d0d863dba037c06f07260e5c9a7807103fa066426c852d095a14ec29e853f252e3b3c332814500060ec4068803f299207a42fe8dbf1b8e367c182814b149107f603885f100de0e4c1cb934f0a5615c42b585370a7215b40018665278207f41d886d9051e041415d832f152d0666038859700de0e4c1cb8199007e0fe4a568401196e1bb4ac6800304620c742ab810505e609de19d84088463000c038869102090666037839300e232dc14792dd295e01bc1c98071196e100400f85f1269e066407bc10505720af2037c02500de00fc9a780710afa03dc1fc839c81ef01bc09f839880df01bc637834700e203dc65b41e59f6613bc0f1902880df01bc03880370be215220edc2bd020901be038934f00de13b46dc801f0be2100465b810503320af415b91b3073a0e620ccc401004a1734ab18759069a157c9ab83d122d501be03885f1004a4d3c005806f08020664ab182f50eae0be41fb81a50d2506660388401003e0d1c15c806f072a02ec084800b0be200949a781e501ce0bd417c81a503b622fc9d98199262e10b20f2c11100e208c49a781e5001604f40a19379173e18a4313916b0eae3b3c6c893b2846301c413b8143072a4d3c20084c503b60b6c03883630462044c74a81e31d450d8e1a3810900e20b3c16282f5056a3c5c12f42db868e042415482f5008a0ad4070871d05d2097c16d8eff1e163c0c0dd830518810aa678781131ce909de038934f03cb0aa413b81e502260d8c73242a98552108c089935288473a240f18e8a85533c140898e6884ef07bc0f4935483cb3c040f28efe83fb15b429c85350ad607f44d78e2b04ee07a46fc42319e52078c78e41db8b8a085c1a682a9027a04fc0a181db0ade229c8b541db868e171410b834d0c4e18a420080bb0dca04240058ecf05ea0ad432b875701ce0ba42ba915a82c3190c10d82990d2a0584832866d0846030483484bf0fb1058610d82990c861a5409981610846030483487d90eea076c1188ea926c9076e5d981da8847002c824833908462bd20b0c64304360a6434a87930f6641a43ec800b20920ce42bc8af10c8604cc005821b05321a54a858af50cda058424f80210cea419224fc00b0ad632dc2ac85ff0ba24d6424f45ff8bd217fc70c4161843605848038697a6b217fa34ac26d04de2bc224fd04b03d23e121cec7d7093e1f541ce8071072e127c1ca87d50eba13b46dc843f088a17ec3af82f505f21d3411b8f930d2722fc9d9469186761a3e1978ae28a0b01c43ea82f50bd60ada24fc397072a008202fc05f2b2e056428243c7893e0f1a009c01301111a1699884b102611a0638f8a588cff0bc43034675a6b2465a329d0ef1766115a315c46d03fa44441a845df8296294423c8a548b3718ac43344b98b3e151a202c4b90bbd08fe76d823f03ea10121e3c1fd078e166c0f681f51ed9166e81381e91f61161673181ed1ce110162028eda8a1b0cec14241d9a05a42bc0f48fb883af0fe40c4409f8b36076404f81d6803f007c00892f484b3096496d44b9897207b40f48fa689733dac0fa9022817301c42c280b8889b17342228652876b04249be8ccf19ca0ccc28643ab86ca158c39992131c92113448d4259a69e09620efd3290cfd0416af68ab90cea2abc0ef8a4509722a4c08491b3155648ec0828abf144e2af41d583b48cff46cc093807108564d745d98378897304244fe4105824e00943e7912f262a041425c92d68cf74b0437c41df8cea2abc0ef883b1571077e33a81df155d19e61f481448ceb0df433a86198ae61864a2d4675abda2ae230cd23b0c32289a332c145007e15f22f6c5f1244d032639d80c88433086410143458f7e0d120d0c7b70341130628484c088531ed4214404f8082013a292d03700410dae3d9836a834f069c10b42ab8bda01c206fc0df05550e86387852485d705a433242ad85d64b820ead529074e0c840ea82ad0741024e1c9809285db13ac176458b8016028c04a858b004117be01283f8844717bc111452586361492339c6731b76373c0f98dc28ce719cc0f781f51c2919ce71981f11c150f7688883dd0e8519be337905a8cd319cc33a86691cc9) (ReplayFast.packedGroup 6 0x2744818e8f061228a48d98a1f06c2243c43994710721028651d8a25014228f400280b5145a019451b95ed0ab628e4a88866d12c2246447780e31462190416d86ce81c702d45168a3b014228f402b8065146e57b451c9511144a19b405583390532190c8258697209102d605a80cd907628da05ac0cd014228f451280b5143e0dd40388057000a28ec07a9092819b028451e800514761d9c51280b5143e153c03883970faa28e4336826f1d86033448c891b11de22f46f7820b235e11b49b985f9145e144c43094d3220102d603880a1147a00145128a3b124246cc5149599123223bc05a87d5147219b41378def05e24dca05ac0b5008a028451e8a25147600148d98a292b32245441f8057144e077c1a540b5a36628a40508a3d00ae001451d855f144e077c0e78a2a8143028491280b5233a28b205aca27014201c441087cb016a46cc386825681c30d1c0ef40a1aae2196451280a104d62882050c0a101c228b441d80e1145a0e5c50f8a25147628dc0718347145602d41b481c1204a15d43df902114721b8c88240e39476038c07ac33b144d038e07081fd145903861be8e0106fa0a6451d8339143e089c3e6857f092a4e240658a310c8e56343768ef28143287c5128a3b01c228ac1b4810710b220b45158a250382038c51c80a11ffd038e51d8a2b066628940e0864303ed03860708821145903863ba8a1f1476089c19c80e10f6209c43e087ab2b1a28e48f1861f1dc9038651d8339044e413c3e493f0819b032c9c483c881634894700406586fa019419b861880cb0df430c8767000a02c40668a290612245441f95490c722474439854f11421c4c1ad815b143e248402b87930cc657bc5d3804504d2142463c8ff501c228c498080a309e60192070c1270abe14242b880ab014a23fc1f685ab00ca125c3198020819b02c40ad91b3143d02f602c802881630bdc0ad854f06fa15cc91d8a470612245441f945b013e200203cc53f02c60f4202bc07900ae20e403c80b1068e04d202bc079068e02c402b80bd1586057451440bd817a02c40128109064e00140668a2d15e6569402283f7000a02c45168109064e01e402b8af32b4a0114087876701f204cc01280dd01e20384acc8491153103862a78501122a245c48d883f0ffe22f4aa48e8d022a191c578806b15d21074a6c8aeb272a2b9a066c05701620424193879302ba28ec331854f1142038402240bd817a02c402b8a4b02ba287a05ec0b100ae089c0ac8a2c816302c405e80c5a476296205ec2f700ae0c9c084809f017a153c45080b1018902f60588079068e02de91d8a4a816301e41a3805702120c9c002822715e6027c800890305ee3a3c8ea8ac2813f1c4c38e81c480f3015c0848327000a159c05880e30ede027c1b6812500f22b442a78159145202f4481890d019a3a3c45e92410f3a135426484cd0cce05349c98529015e113c236840d08ce2b2204fc0b1016e03d45148a470ae2038c02b802502120c9c0028ad12b4a05740228ac30952157c038846f05a22a5404f836b0a120b4c1f687d51eee05c453140f5816e02c4062d23b148d02de0718109064e0014644921300f2245428e883f016e287c52c80bd82120c9c0f5878a816f038c08482a106ce0c9c0029213122a215418380b7038220fc6448025017a28942378a3b1fee011205ec109018a073205bd23b00e2038c0029213122e212c48a883f064e042403c851d0542322405880250f2628b451d86630a16393c3c5804501ea28943898153017a02dc1ff8c7881c7038c5158175247629220bac0b115820dcc57180e301622b0402b8109064e00149418915107e4004389871d0469038e0588ac100ae00940848327000a05645248ae32b4a01142378a9707e62992070c7130c3902c68d982f500ae02c4525815905ee28b2058c057044e057417b8a1e80af04240058327000a2c9402b80b1008a1c7424c89031d1e038c56f81cd24260382071c0b1008a002c5928109068e2bbc1c7894b10722b32058c05700162c943b38005004a0424058834715de0e3c41c8acd06b60c2448a891d107e21cc28493012bde2c24136838b09222a8a058c0570016001408480b1146e2b7c0e68c8901c30bd456640b180160014592810901620d1c91d8adf14aa1e341798acc816348ec1c7405780162c943c9800502120c9c038810f15de2b7c1aa80b1159a132c399894b00f2011428e805728a102c603891b3071d001607080050f7a02c2002c793000a0884070c0050f2657b400d400590761e4c07187b1000a520441d879301c6041441d82f9000a01c4138832f06760c14571400590761e4c071800509e20bd418187330c2e144c17c855100e204241a38a0902e203842c3826b165e2134425881f122e06f403585f5043e0decafa876715c5038641d879305f2154408487b101c628240388171004a0c9c00284f10c2e159c14782f506061ccc07c80e100de1be40c081750bda22fa0bac5f11c2503861478e810c260384328849681c3144c30b84930ec6183422c8713041e011425384fd01c20b544208845115205d41e091fd0229001641d8005043e0f4c3c982f90aa2038c0388a09010e01b42008109068e079c0b8806f0caa15941a684890f2e060c73985750d1a096c56f440190761e4c17c80e300e21ec41388105065e0cec5719659060b)) (q (ReplayFast.packedGroup 6 0x4b4304816101ba3254557416195de0514297856115d211c41218aeb28aa264c8dc925e825704348d995ed27fd04368d98af314964ffc069810c8133514473d80992b69043657891b327fe2ba43208af50ece0704075804505ee01241bb8aae81d7156c72e8af115d22bcc320855515ea1d9c287856b0382015c4a0842705922abc0248aeb289a04345618c890f0e2b5452581330312082c6bd935701d62a64258816101461092086c55b0a1e15ec72e856b021a079c1ff812b014635ec23e858a81a74664573849515e2156c0e08af51282143c2bd80d308da2bac22a888304420114213804908ee299a110c1c10ab6143c2bd846d01a62bac57a8af3092a2bc422a89030aa62bd45798767092a2bc40e0821f955e5544055421daa1e3802105c8391586070457a9229175202bc575931f23761e620fbc185053103ee57a876f03820d9c399891108da484c2b183ab01f62baa0f6c0af15322bac5618aef15ea07041b88733098e19c4574879f01562464417824714cd03c617b80488117022c0548ae88117012470081ed01622b0c579841f03da2bbc28080f103ee050c053808b039907de0938aef028a14bc05382a30c8e2b543b5833304e2552461484ff121a2bc457388bd11ba527457540f183da2bbc28080f1155e011492e88e30c122b5445c9601132e1ec49b78af083db2bbc0548ae90a9a070428080a715e6191c8d98ac303da2bac238840f25da52720f6caf50ece2bbc0548ae90a9a0704280873303ee07b448841f786e256140618a9883db070457a847f048643fc54c83f314cd079e0a2935707a1043639e810d2976531c1cd41d98ade173432485e88307500c03f40c5a2aa03120aac7c7220901b60368b02820f07640aa81ed03ea3dca062c0c503ee1f1c17b8182818b082c08386d903ee03140c185990b9a1122083c1f705ee57b40838103051a1084138828f03061a2c0f3410384160a3412681830f8e040a105c2f703ef57b41478e0103ee46cc3f4818283ef0a3caf68e0123661f1c0c141e98c7616140fa81e91d2101b653b806d009107ae1c182708383001457a4183851e0bec91d8182834b145c2dd91610241060e8aa80c50b2a1644083828d03061b642e686550be20694082804f0afa17f41334183818a060c2e985c72bda041c146828f04361a8408282fb0ea605d40b883a9065607ac720837f0b5e07020bac175046107ae10d83a90656108412481ea8307041c146828f03061014105821d002e04b49174183abda03142c9828d051e093412488c3043e172402181f7020a0bec2be86f711fe15841d787b1025a03142ca8107051a0a3c0a280dd21b6046c1908765008a08840c1819c84430cac53484b718ca31240ad8b9a843f18442ec421d880a005c096926c841f18046eb81f51ca1082e20283b1002d07f60a085aa83ef10ec62641eba1660e1c84e8fe927723aea091cfab024607d486241e79cda077e082833501f1073e0ae8064838309c477b838706ae3fa20dec5ed088a08da062c28f05f60a348cb8105020e06f406295ed04e207040b88fa50ea63e8c0e2c09f15e507061478a66818b0a348cb81bd020a0a3c17d8107051a0314af682712bda29c45928171013e3e943a98fa2818b041c146857304e2031402295f91f4a05c40e040c58ae609c40e081711f4a1d4c7d1871d02b603120e0c15b247628fa0dec10503070a3419d8335051e2bca0bac33506762bca0aac58f03b1041e147810702aa015e02b8af482e7015c52d411d804a125c17b811c820f0a34147860f020e05340ae8057247628f20a6c057044e296a083c1070016089c0a68c0902ab0a34147860e829b0a3c113800b020e0c9c1348c070f6e05345ea950d0dd5053600593fe820f041c08ac00b00ae2c9a083c28d051e073434584be820702543d58e6d0b3d03e619d954681eb03d469883311a1903d619b83291a35038e29286310c4a0082066cbc117b902d634083371ae102860ab8049809228f405089091476027451680b5146e1f0c0248a3d0142248451c8e010f4628cc2378479008a4e9445d88ef019a28ac0b986150cce4fb2066c4791476027451687c31fb2289a05ac0492ae228f204ec0cd009228f44108a2b009228f405080711476248439c87cb29ce55b43d48487146628e42988155171a0872024c049145a01c451d80f5009228b40388057014228ec04e8643016902760248a2d000a02744818e8f01c628ac90982f51451038e04e89031d1e01245168a3b0ece001405080e314662ea417a8a2918e6287a071c09d12063a3c0248a2d14761d9c02b800501420bd45148799016b27f451c409d809228b451d8767000a552406640499476015c3c98065146e57b42ad856b1472027405a8a292366287c1b08a27066e03e40248a2b025a38848468103146619ac84791090bf602aa024ca3b00ca28dc287809d01a6248404e8a3b00ca28dc05a8a29000a57b451c8a270e7a03e40718045009228bc19b8a33221619ac42383c3122a246441f88970a32558207cca3b00ca28dcaf68a39013a190c05540e394760cb40028065146e57b451c80b5145246cc50f809d0aa6572c481850f1d1e4f340698a32816b28ec184891911de02740328a372bda28e42ad8103146619ac7a080ab08da455a04eca2714760cdc51d800500ca28dcaf68a391462) (q (ReplayFast.packedGroup 6 0x7d40f8904c81cb0e54072810b0269045e5cd871d172d0436297856127f9042e871810b01ca0a72081d4950935039608182270eba1ec4072923b022e13dc0868517044e042438e812b026e0524486813a829322f445293a5096a188c24083a31cdd04ee11381092aca3fdc0878a48826f042438e822700160c9c09b88b9107e55947fb8e05021e2f7a09bc4f926de571a095c2270016295208bc7c7044e48ec0b940e581ca002cafc945c821b089c005945f180d039607280448207042408182d70011040e17b8ac281ff03fc081908105863d32081c2cf058a3cca07fcfbb1e1a0b1c7c840fb9e263c7a077c10f0eba1c32076c13f0212086407684fb08e503b610c8f7481d71bc423e40e9820a2aea072c0ef01fd00ce2b0803281a704240428009244a292a068c0c50cf5033602c805d04ba10541324057829a015a063c293018a11f203cc27b010901a60b3816b0041016e17b923b2be201a400b80250ab63974902800b00b601e408080eb07a2010405380af080901e6005929b0ea60334034855b05ee0fec91d95f1002e016c06880250e9a01e472e92050a2215ac09080c709ea03b405180ab01a60fd2068ce211c3a392c06882c10575016e17b923b2be201a400b80cd004a4a6c3a680790ab6397402d92050a22002c2b58c6f012a039405380ab03f6100c1fa80d309ea391c15c8e1081cb16e407240c7834a02bc23e8020815f10fc65b4069abe2144405782f725361d3491d812d05fe03a42ad800b01da031c08b80251cba15ac03440cda47657c40668084818f0094005856b012212cc06383b70a7a0c82066c02525361d3403c875d05ee57c42ad8e5d00b64814288800b019a03ec0a28121012215140968101067e0a0400b8089014e117c65b827b08fa2ed207dc0cd25361d3401280af0ad603b407484b301f655e49e040fb804a033407680e925361d3403c875d05ee57c4005853d0a7e557c19082eb002e378c7108d971c8a0cdc0d98a60819b4a6c3a682f7004a02bc2ad8e5d0a2257c4005856b019a0bfc08b80fb00d349b40e983e900d214f4aaf914e81f7033417f811725361d343a982f7015e156c72e85112be2002c2b583fb002e03ac0348e1d1c96388419682c1155901a627a83cd00d20f3c884826704ca11f40fd40eb85fe045c07480ed004a156c72e800b011200a40518095034a32dc20240cd804a4a6c3a6807905ee57c42ad8e5d001604b400b80cd01120f4402080a7196e039623e89aa819b14440808139024102be2ad8e5d2536481428895f100160bdc3ae874d0ea60094a28805b00f203ac07d810d015e033419b81030e3a03940938c9f222a4fbc325904681cb0394682835c81cb002c2b58e2121163ab407281b31fb9033608695f105ee4a6c3a994510ab63974012805b01d603ec3a680790eba14442b5923b175e04ac8288661019904ae2ad8e5d0535033670880e51f9d02be55e810d2be20bdc94d875328a2156c72e805b01d603ec3d8920508da02bc0668137294619b41af834107221344436887111223a3c47792e304e633fa066c55b1cba0bdc94d8753004a57c4a28805b01d603ec0578103021a1d3403c875d0f621444005856b137e32ec66389c319461c64399835b12d621b414d8e8f1d2e382c82380530f3e03940d985b9269e463c7ea40af826e2a9c2ad800b01d60ca408695f105ee4a6c3a994511cba016c07d87b106be2b4433690e9031a07e41728917123202bc425882f24fe0b7c12281bf01990436af882f725361d4ca28855b1cba016c07580fb0f624814236810d187a31b46178c1f21d219b4a518919066a23bc36780ab1825043653094512be20cdc081871d18723064a518c608207002c14d904c81f709f4a8c827515263044610894b183103aeaf8808480f314442ad800b0ad6046c01b80790289034e00c83cd0ffa127205bc4350cde07cc0f78fb081172abc004c0852ae20bec561800915aa2bcc19881c515de153c0698a67011609c405b81cd042e02143e38af315aa0cc43b587391586250409287a918be1dc454c83e7041a4c4a069cac300122b5457981c515de153c060808b88ba02da004c1c515de2bcc09680eb1b3201140698af10182022c45c888b107e55940558ae900120f541a2408b81822bc4577812d1b32011427c936f274a2ba431780ab0cce022a075c10f0a2e021439c81c515de2bcc0698af10182545448688bd114a03ac06e80ef192a0112075caf1010a47fc096877515de15bc293804509f24e4c004830d0c365154a2194f12201034e4cb808481172bcc19d8af10c86299c2df847d02e2412482584131ef502160e08af5010a022c52580d30ab62ba472e810d01d62bc45618af3008a04ec320873306e61d9c8ea84a7122a0e7c573944d15d611440a48982811702140c4894107f1021604291b30115021602b89411c0203ec022821d013239ec04283b3088a02ac8cb89ab080a11f4081829281f704ac57784f90a96292c0e08af515861ccc1b98af30ece05842148915107e03ec578821f0011022e91d808b12825614248868503d9058657a87670382250463992132b32292c56a8a9926b6022c24840fbabda2b0c0e08af500ae292c70080fb008a08745578af30f1a2b5207dcac315ea292c1b995ed15de1ccc0e08057094e152c27c8af301f647542148ad5122a) (ReplayFast.packedGroup 6 0x17349bc81a70ac20ac422280198e12562200bc01705f2073406380e50212002c2df865d0c9d005e17c80c700221d5c17b851701ca005c0908cef02020d2445f8644802f00443ab80e505f2031c3808061039a1d2428b8025023200dc00c944924fe005a030c5710ade015a00cd1e90511004617c80112476039400bd60100ad004607282f70a2e002c0e68181002e0ad436582b30b2a168400c8011023a03bcad6817719d601842b88128802f0604084813f01ca039c28b8025002e10b405640178212060409f82f72476005c174406181ca0bdc00b81090c9a135c31f402f8a2e1ec417b80ad039a029c01782b52b3a0accad685950b4200640bb811c805f01dc09f82f7015a1ec40c081cd0156028c0538217004e002c1d4813d0a2e009408482e928d21d243ab80290e020184080849b24f20ee422d802f1c8502b600580c080ef48ec01382f7002d018610b87010926028c09e833d042e009409f8213014e028c0a1813d28aa00a41a484af01fa036c5ce840b0a8d009e3d884532c0255c42a2877100c201dc05b8027039a00941f380ad05ee1c34055820d027e029c051938f28d2515401440b981620bea056c7b1004e0094b0080b7039a55c405380a305b23802013c0250f62441403b845300c202e4074848b0ba61ce48709601019a038c36e86e30a8a14f4298856f014e028c01388b10a26058c33c8236804f01dc3d891050e724384b008061016e02e406680e30dc6114c24580e90ba6057c0828531171a1b74ab882710a7a15bc07a8289015a0e0c57983310f06344c68780271a2103a622985310e72122c5c6910521c2580406680e30dba381c2ec80ab2515033622987712ae2059c24583e70baa381c0558209271d02e6ab88271016e1ec403b960103bd02de030807101d201c42dc87b108a61ce403b8071004a122c3b883e705f2438488286890a8a55c417a83930be6026c30982f1010e1a4a04dc5b10bda05443494077804a01dc05c957105f2026c33f80ba81371ec4229809b00ee01c403080cd016d026e03b807100c21ec404d80e8817303b405c87c5071103b605c87bf2ae203b405d802505f20bc420440ed80e2018407440cd819a01c205cc0610f6201dc03880b901d3053405b40cd8a8a14c42ae8144817301c422987710a6202ec04d84410726114c17c960100e24414316957105ea1c34054c025021208141788f67159a0a849c1409b88a65804038853d0ade0bd41c9870d0b7203b203bd57101810186ab880a9042e09c41c680a9042a55c40548071019a026c3d884530a82441431680b9014e196c8f6940f077652ccad9807711f6145c23f81850d32119492b9139080e0182066c0a90f62114c3b89105004a03a2054c7b12c0202a4ab884530b4a09c40ef87b108a602a42d29571019902a63d891050796114c2a2853d0a6255c439c960100de0be401281d901521d8c1c982f50aca4c5c38680f9021202bc09f863504be1b2430340a9815201ba07cc655091503a6341847a816f1ec422991050c5a58040f0957104e21ec4b008405070602dc07c8ccd0666336205bc7b108a6151429880b70bde051205bd57104e21ec4b0080b706760cbc17c8d22816f55c413887b10e7202a408280b7255e0f1a05bd5710f62580408280b704020ed2054d5710f625804138802505f202a405282d9052103363d887392c0209c413c939709c2145c897829081731ec467584530156169413887b119d65804637843f220a189439c809b10ce0f2c9cb80a90a2e02dc0fb8198816f141c07440ad815a3afc85c83df217d02b60568ebd07c242ea056c3db015901fe28f84b880e7374433983d68073098404a803702d60b64009808723323802009c0e500e20e5c09d806902c201cc04a803704c215840a680b71ba219cc15583d70922004c03f808700ba03348cc93090812021c8cc93b3007202e41d6817106760ff41c084e880271584038811b00264c2406640b9810e4664142407380e20584072813b072e053404a80b700e602e409b8069092200fc15e8189082a03a40ed80430fae1d741d2934324ed062607291e5085502e603880b907d64ce2039c7d50f961f5c072813b072e053403880b705f20bd43a9875d13560624204810b067601cc12086431f3e0b14838418981ca2e3c26e8073044905b637784a082c303941cb813b029a00820a4d04921521abc857413b80de066c09d934f073904ee0a482f901ca0e5c637813b00de10fc8a785370a7a05ac01f8653269e111403887b10fae1f5417a874d0ebe1d7411b85fb27663e4c1df414d80820c44038414980de111c9848c6e80c7018c8dc413ba69e02de1cb80e51b3602da09bc39701ca366a05bc16d016e01bc09b82f1073904de03880b7026e052403785610276039496b8071016e04dc037856101ca03540a24149816e01bc2b08071095205341ce8137029212f426d8c6f06360ac20a6c06f0ac215c409391b3086e41542624149888a01ba09dc0b700de05b407280890032141209bc5450a7214fc29983190bc1042e085906680e719a40398053037606e47c187851f0d02de0728071072e008404a86731ba21ec441d875d0f961f5417a82f90742179418c81370ac24bd413080432afe49dc1df8233016d04de03893090b5603547fa92d682571dd42cf402b8a3e00ac0f0410b86a6)))) (q (q (ReplayFast.packedGroup 6 0x12242ec831f092e1084083863704e20e9c19d832f195634ac3388d1c804f001c3b18737020a1cf402795ed29c24bf406292f5295a17f404b8421047e11ac138833b02a61a0200cc011002e1bd497e86e30a1e144c00c80a50122025c246401980221424289951b0bb2145c28784db09b2005c37a80c50032001c2998127025a0c7c1b184208033144c28784db09b2005c08280110dea538497e86e3018a0064a4a92f50936009c17081cb0831009e003850f084209c419186908033001c2878017020a1bd406283eb084209c419d868f000e143c00b86f5018a0fac2108271020a0cec28b8509004a1b8c0088019074e0af40cf80c88033009401f92f5091203ccad781190811005e00380110042374433980b70bb2005c287851300321d7c37c4019812a10542bc8687025a1a342418102802f001c0088021016e176404a86731ba201a400b803f0272050497a94951cba43e418f807f05da1ddc24180d125821f541fc83bd1c02011c1324017800e076c0088027003e58843ea95ed020a00846e880b70bb201a404a86490742006409689ab04c219a497a8ff5021600ac00b82fb29aa56ec17381d5013500ae17b8cef2afe22fc08b8c3506b20d8461f4027800e076c01080950ce6374403483d70ac210c42de83a10a8e0c6400c401180160fbc7fa400b84561d7430b860b0c22002c36e86f30021008e003823c8023001c06382f9114600943248087000600442108107080a07a43cb806c8023001c082833b018a02542ed82e10906168472b84088017001c115800b0042182c3088095090637443ae8011082a1bf400cc007012a07742d081db005603dc21e801e802308ac005860b0c221d3c3b0875d0c2e001c0ed80690c920414af68011000e00844d58673021637441308669002e0bdc17c8f9300320ea4195865f1f4a07c42694019800e07440f581c0802f57a438e81c900910046003802106324d02005c007045600843058611012a120c339810b1ba21d7401f80ad027205042c6807f2902075408282fb013e05d40b88a74800f060409f801900ea00940728109005a01c41c98347000e049c0cd83f721c6561403780bb01ae024401181430eae532c19e8ece800f005c09f802718f200b40388011000e042400580d3276605c41544017802e00b2013c02d00220274016834705ea009c9bc806f0c721d5c3a48759072601c4008813f000e0394005938308124ecc3b58d91117e01f47c980450bf6088c21c943c804f00b417a8347072601c400c8075230236a40b94007827e033401280110eae009c06c807105ea0d1c060959d01b6021c2d98c81000e10fc0de4007868e0bd403880110032001c0058e81053e02a206dc5ed00e1036601b801101fd009e1c98026819b0334012801118f20304069c1090016172c20440cd8032001c03a8109005a01c41c98f7500de10fc0f285750229030601b849102621a14ae4402d818246cc0744027818e083200cc027000d005e008809c800f060400b800700e201d40728109027e050c0a7839301ea197c03784c503c6111416e8044802f001c03880e50212060409f8143027a0e4c080806f0b9a4de400b8437088a36cc00c8546802f11340374007827e03b410980ed041a03340728011000e39dc78881130091001e069801701da00b400340d381da005c003801101ca0424005810f0c9d00b607680a701460044066802501ca04240058e0101b210948ba828305d6036c0058e01028e01d407280490226034c0ae80fb1545001e10b80ef019a01d4072810920663b547df8dd301ce435c7a88add005a20240038051228a3fe49fc82e7043655da00bc01701da084a00bc0110e26002c70080ef01ca042487180d7002d046622b9294819b06040668071072604040378445027e03940a1811b023a078c7888fad023213141778fbe823301bc21f811900e1047607281090cbe1134327411b819a06040388393020201bc21f813f00ea0394084814f023300443ab81bc820301d4072929901ea4a8a066c0cd00160044080810f81b23802080c00b002200dc09f80251c0245d409880bd806e024405e40cd820200440664101830200dc09f80c701ca0424073813d00ea053c32f82e301ea078c6ec81cd06260ac40a194fa81ff00940058e012962138a07cc05d1b6903d603a80e5253247c49334075840603bc0e6839300ea03b607681cc80eb0c040728095062e114c008810900160d1c09f813d0a3e081415385930b420bd48cb830f01ea1d5c640841b0df236cc05d80750b66021c6c840f5840a164c8cb813f0212097c07f81f11b5a36ac10c40ef868e03b6008800b07ca03a600882fa81b73aac1618e5e819b578c03880250016029c87284251c0103060088134816f10ec021857c815b12542be407781460ffc0f340618b9a166a02bcd0b181d00be062889f0eea1eba00bc13f01cd004617b8011002e56740729601005e0d1c02b402f8022005c17b85b4802f060400b80110eae0be428b8061005e0834012800b027e04f405380a3015651a4014810128aa0484a3d84a306a23b7c322402f80c2005c106821700221d5c17b82f9004a0394084800b0df2043c09f813d014e028c0559469005251549c7802f0c79018600b8517004a04fc67780a7014649fc8ba82830515005e09f82f9039a04b40088061002e) (q (ReplayFast.packedGroup 6 0xa40168021001601a4824908d000e0e1414a8eb5017a4cc4a694021800e00b40148021209201a4005821b04aa05fc7f2908d070a0a5475a80bd2662001c824838500e209fc5258ad5106a0d943ef82ca805b001c005802901220084824806900323e7c7198e37007a426401a803104aa3f94846838500663ad4016818f0226146c3598f3f25ea42cc2188013007e01e2019c00700b202f41308037266202249e0848524ad00c60038f9f0016006401e9099006a024401090491c6638dc2ce83eb09be46e40998839292a148c2fe82611fca146c0168eb48053001c02180291d6a00640058f9f009601c401981fb1012406c0c88fe5064a001c14d91150061012e00380570532168c2698495091e16c2021c0071f3e086c0148eb50016093c7f293db102e202c00c824b006600f402b881d10d622d480d86210bc6423402190b311ce16b48544043800e42641cb80eb215216dc1ef8604807b10ec02185fc8063123c2694029800e01b400c800b1f3e38cc71b894f018e3cfc01880290d420a6c127824b1fca406c0c882a5101246ac8544029800e3e7c005894f1e7e00c403680c7003251841e983fd215216dc2ee93468033001c0058f9f0cce428400c8eb500b20134014806d129e012c0638f3f21522a2401885b70bba46ac40988b50c060f4c1ec8083007a4262014c0070cce002c00c8eb5009a428482486b50052001caeb80512166004c013c02714cd01360038f9f009a412401081b7035242a46a58fe4809b001c7cf894f009642a40d68fe502d2093c9f782e7025d012e0038e331c6e00dc0944047a09242a42198fe48033001c7cf80470032001c850866721522a242db93be8033001c02380192092002c7cf84331fca012c0fd901a8097001c0d5819110124eb42e087572161011e0038019209200e602b80c680531bec5394019800e00640058269004200a47f281c70bae20e42914029800e3e7c0da90a10d6a009c0c74019800e09a40108f9f036a428435a800b0032001c12a8a5f045a4232005c0071f3e3bcc0239049004208bc0148eb5036a002c850844f0d6a00e42528835106244c44598583275900e600390a11de6113c3338a6d08ce550429785430cc9002e0038ef3008e00a475a8f9f0072001c02390491de600a475a8021016e42640bc90a91f3e06d40258a730eae002a025c0070d421acc2df8013216500e60039049036a08bc019880b106609fc0038027209100ce0038df702f642a41f790988053001c02390491de63e7c02686a1005201747f281a90bc600cc43a8007006e008404a92f5092a00e42694033800e3e7c0239049005201747f281a90096033c40b880b00d60134350803700420254779822f00f63b2c84c85c302f64bd421e849521f2134c0b69629215100a6003806b009a00dc02380211de641247cf94ed215217740198029010100ce00381b70b6e0f4c24983f12796098423090988053001c034803707a241247cf81b70042025401483e91e7e51a401880732356002c01992f480e7001c7198e37101245a4ac3807c80d7001c0268047004241240348ef31f3e199c37d806b00e6489c003808880e7001c7798047209242843338f9f0042013437d806b2a82113c02e8fe5035229b2035c0070d4209840d1805d059a3f92026c007006e011c8248ef30cce0134850844f0d6a2c5488884692a820d441e69205010101360038037008e41247798f9f009a3f9402a81a9019e205c405806b02f642641f88ecb010d01ae00380470042025433392f504ca01ca026c007008e41247cf8667017e42a40a481b714e5011e0038ef31f3e38cc71b80471d6a01340fd901b10be20943ef806b214201d403ec17d1fc901d60038e331c6e4f1c0d682a5215101ae003804d1de607ec80d885f105621ac11d8621008e3ad42278d85215201ac35080c50cee03e42f18fe480d7001c0238eb5009a07ec80d8ef310be20ac4358d85215201ac358875d216501ae0038ef3089e07ec80d885f105621ac11d86210cce01b433b85e31fca02ac95d805b0c55013600380471d6a01b4063404780d6001c02b8eb5000e3e7c779804d000e031c0fd901b10be20948988df7008d01360038ef300ea0314063800709a601340fd80ab203620a4225844f218e428203ac00709a6156c02d80c7053607ec8df84e7203501b60038397057e134a02bc007072e20ec2694051800e1ec42c08270809f08ac0ff40478eba42a201fc0950256133a016c1af00a208a425d402b800e06ec0da90a904563e7a013c385211900662218fe4802f001c7294011800e00fc09c8141229e50c486d80d519ba0ada005c0070022005c0108dd10ce6002c38087d5000e005c0108dd10ce60064005c0950c161844005802709063fd409c81fc8033001caf680170042025408580110df61c042b484150f8e48a4700821d008a26ac17b81050e3a2bcc02b945f2a19005e00b87d5018d005e00395ed020a009400b801903b645f4138833b07f2102200cc0072bda041400b80110032009c37b94e102de1084138833b081243bc34840278c2e184400587610986010c2604019800e005c062803f02720ab406a80f303263fd430b964b018e029417a83790685005e17c80c68023001c00b95ed020a009437a86e3018a004400c8763240610bc27284eb004e10ec2b080a50862) (ReplayFast.packedGroup 6 0x2c02284f902b600340018a57149230a4527400b804a002a00ac01b0022056c0048025000600442a7800f0002003452b8a450052011427c801d121a22f445291af26de325400c803501ba0052008c009003600340008a55000e2b3400780031572027c0088adf0ed6049401c87fa80230cdc0048001006200e400b8032801f0004011801a800f003c00d800d0006009400880270ad657b400095710a1e218c024804302ca0a1c0ab83372b4a01140158a3f0ea61d747fa9179008e017401b8417000d00ae28780010ab615ac39e8c84804f003417b80128023006c00187b10f82004443180091645003e007801a803b006c0068003148a295c19b871d2aca38140558a4e803700f4ab8802d001a00ac020803b05ee00ba006c00d05ae009a008c0030f6e1f0c00d95ed164d00368d9800c801f057407840078abe1424003400d805e24e491d804902ba075c5664003801a000c52c803f002100364ac800d26b6075c00e400d80060034024800100950036001815714b2003c0018111003a57b4594804d165a2b8c0068abc809b55c400e95710006012e91d801080430084194833715c501060ac804880770b5c01d403f81420006000805a807b0004042403b8002022a01cc00119f1006e000801a806f000423e40358002571a018c0012a0100be0008ac2805b0004577402b8002292a014c00100a50086a7f8abc803b0004103401980320074015802102ba48ec5174021949a00ac0ad8019003b55c457e4019960600b42ad850f241e00a43c98f410ae62c0401580250032055c0478005015612745588a4d066e00740d08a9a80330004010802c800b190c19c8019000900a6580802b2bda00a2016c02b00522c02015c00115cd00a60e78afc803f0bf418440198dd202ba008d45f164900260008009004a007c3e387392ae2006417d897500521d8c016802b285a229c37c85310ee24e5cab18011000d00ae000801f0f8e1ce4012801905f600a43b1831512ea002433e802b272e0004004801905f625d43e39571005a037c32c402d80020c540ef85a70096013a015c0590b520132014c7c70051006600f87c70e72009400c876300531844231401980121f1c3ab8019285a1be42a287710076558a00cc7c700321a0c00f8739001200a49cb802507c6114a014c68b24aa016200cc757003e1f1c39c80411eb10026000800905ee55c4058400980021f1c39c80c5020a00a400c8009004e00bc05a80cb1df1009e91d802680531a240aa402780020bea00fc0012ae2145c05c400980020414ab880230011007605180c3014e109200bc753006d004e0008e0080231ce42b780270955000e579800180260074038883b00060004025801703a600ac2bb830b1cda0be40084017800220ec025800300e20be441080e1002309dc01840019076000c096801d029a01c4008965925ba000400b8057012a0b841eb83eb0b42007c049401185f220ec0a680710022015c0a680710022007441d800102de000c0b58029005a4c241fc86070812190c2868004805b00740388239021900a60a680710022007441d800102de00a42b0829704720c2c315805f21a500a6038883b029a00440008055003a05bc04a8017000604b40b5930900a20c7c1fc824b0c0e1024aa0864321a6177c77e40119076000c00e816b029a01c403785eb00c2166c2b082f10b9e4c2421b8011063600f4142401d803a20ec001401d807e00d401493090eee0bd486d4001800200740168038803b0074a5c4001800200748344007800e01da02ec0070339016600380e280af001c1074055800e048a029c007043901460038664809f001c12c4015800e0052026c0070421000600380008097001c1384047800e014a021c007174d00fe003935c807b001c8be403b800e366201cc0071f4900de003904c806b001c18e4033800e413a018c105031500b60f880048007004c003802d00e200c41998002806300b40038071155a0cec001402d95c6001c0388abd065e004c001402b800e0e6200ec1f3003900a600383b0804f0f3c27a80670bed006600395710f8e000a005c0070131001600595ed000e002cab8883b211a021400d80052165002e00384d30026001c269800b211a00160038005215e0e1482486e10536001c1c29049000a42bc10d825304a209347798fe52036052c02a808d018e02cc3fb87f50fbe450415781c30b120d3c0cb400b80160bdc045400b810a02c40454005800e001400590490032009a010c05b0091001600380190026134c8599571000a29da00cc019001700a40054019800e002c82480191d6a06ec01590a903fe179a00cc0070016010482480191de6059c33380210822021c7f281b12152013c1fe818321420f7494f40218016454c003811f00160104b1b90490032199c7198e37004242a40d88fe504c6457a010c007001601047198e3702510066003800b00323ad40038021209200a601c82088043001c0dd92fb21510066003800b003241240488167017a00a401090a88053001c01d94b101fa016404185151c6638dc0d88fe529ae4cc40ca83c52769008697d800a803301b406382088017001c7cf800b003200840148eb500b2001c7198e3729da42a40d6807c8053001c0dc81b50356011a010c007001600b401080291fca00c405382ea80634cc40314029800e))) (q (ReplayFast.packedGroup 2 0x340018acd164e2ae44a580290089003e0248009001e0004003800d0006004452a8acd06de2c9a008c0490012006c0068003001701940ad8a5a8013003c003801b001a000c008854f001200540058017148e295c5228a49013e479c1a7890f10e6513c05540178036056c008400b8036005401080090022) (q (ReplayFast.packedGroup 1 0x44400995ed14ae1f040038187240e218cab88005050e02ac52785550c82007c19b8a448003006c006800300920024005800f0092002400080070036) (ReplayFast.packedGroup 0 0x36000c006800102ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37530 : (runProg 6 (evenMask 217) (s37530,get4 s37530 0) p37530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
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
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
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
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h72 h78 h84 h90 h92 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37530 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,Z7572,(R u1 Z3 1)⟩,⟨Z1128,Z4588,Z1128,Z1128⟩,⟨Z1884,Z5299,Z1884,Z1884⟩,⟨(R Z2650 u60 60),Z6438,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z189 u72 72),Z3641,Z7728,(R Z189 u72 72)⟩,⟨Z1223,(R (R Z4803 u8 8) u72 72),Z1223,Z1223⟩,⟨Z2066,Z5448,Z2066,Z2066⟩,⟨Z2817,Z6800,Z2817,Z2817⟩⟩,⟨⟨(R u107 Z547 107),Z3868,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1468,(R (R (R Z4874 u8 8) u72 72) u126 126),Z1468,Z1468⟩,⟨(R u43 Z2249 43),Z5682,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2892,Z7190,Z2892,Z2892⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z4206,(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u16 Z1628 16),Z5043,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R Z2486 u80 80),(R Z5864 u126 126),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3171,Z7429,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,(R Z7606 u95 95),(R u65 Z29 65)⟩,⟨Z1151,(R (R (R Z4735 u8 8) u72 72) u84 84),Z1151,Z1151⟩,⟨Z1949,(R Z5339 u84 84),Z1949,Z1949⟩,⟨(R u49 Z2694 49),(R Z6570 u95 95),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3710,Z7783,(R u65 Z239 65)⟩,⟨Z1255,(R (R Z4820 u8 8) u72 72),Z1255,Z1255⟩,⟨(R Z2100 u72 72),Z5527,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2840,Z6826,Z2840,Z2840⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z3974 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1515 u95 95),(R (R Z4893 u8 8) u72 72),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u45 Z2307 45),Z5743,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z2970 u60 60),Z7227,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4276 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5209 u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),Z6118,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3237,Z7458,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3563,(R Z7652 u95 95),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1167,(R (R Z4769 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1986,(R (R Z5371 u84 84) u126 126),Z1986,Z1986⟩,⟨Z2748,Z6600,Z2748,Z2748⟩⟩,⟨⟨Z345,Z3765,(R Z7807 u95 95),Z345⟩,⟨Z1314,(R (R Z4838 u8 8) u72 72),Z1314,Z1314⟩,⟨Z2204,Z5580,Z2204,Z2204⟩,⟨Z2856,(R Z6858 u95 95),Z2856,Z2856⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z4010 u8 8) u72 72),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R Z1543 u14 14),(R Z4946 u84 84),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u109 Z2325 109),Z5774,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3041 107),Z7263,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1044,(R Z4414 u126 126),Z1044,Z1044⟩,⟨Z1784,(R Z5236 u90 90),Z1784,Z1784⟩,⟨(R u49 Z2531 49),Z6308,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3279,Z7489,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3601,Z7678,(R u65 Z125 65)⟩,⟨Z1197,(R (R (R (R Z4786 u8 8) u72 72) u84 84) u90 90),Z1197,Z1197⟩,⟨Z2038,(R Z5407 u84 84),Z2038,Z2038⟩,⟨(R Z2784 u126 126),Z6779,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z475,Z3821,Z475,Z475⟩,⟨(R Z1382 u28 28),(R (R Z4855 u8 8) u72 72),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2230 107),(R (R Z5641 u90 90) u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2875,Z7098,Z2875,Z2875⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4056,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1582,(R (R Z4989 u90 90) u126 126),Z1582,Z1582⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5798,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7408,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨Z1095,Z4496,Z1095,Z1095⟩,⟨Z1856,Z5263,Z1856,Z1856⟩,⟨(R u49 Z2579 49),Z6368,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3324,Z7533,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,Z7576,(R u1 Z16 1)⟩,⟨(R u70 Z1133 70),Z4676,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1888,Z5306,Z1888,Z1888⟩,⟨(R Z2654 u60 60),Z6457,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3671,(R Z7770 u95 95),(R (R Z193 u72 72) u84 84)⟩,⟨(R Z1227 u8 8),(R (R Z4807 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2078,(R Z5462 u126 126),Z2078,Z2078⟩,⟨Z2821,Z6806,Z2821,Z2821⟩⟩,⟨⟨(R u107 Z556 107),Z3876,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1488,(R (R Z4878 u8 8) u72 72),Z1488,Z1488⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5701,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u113 Z2924 113),Z7196,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z934 u90 90),Z4216,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u16 Z1635 16),Z5053,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u49 Z2495 49),Z5903,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3180,Z7433,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,Z7621,(R u65 Z34 65)⟩,⟨Z1155,(R (R Z4739 u8 8) u72 72),Z1155,Z1155⟩,⟨(R Z1965 u6 6),(R (R Z5346 u84 84) u90 90),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2713 113),Z6578,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3716,Z7787,(R u78 (R u70 Z291 70) 78)⟩,⟨Z1278,(R (R Z4825 u8 8) u72 72),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5537,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2844,Z6833,Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z3984 u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1520,(R (R (R Z4899 u8 8) u72 72) u126 126),Z1520,Z1520⟩,⟨(R u45 Z2312 45),Z5749,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z2986 124),Z7236,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z990,(R Z4320 u90 90),Z990,Z990⟩,⟨Z1755,Z5217,Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z6160,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3260 u95 95),(R Z7466 u95 95),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,Z7656,(R u65 Z71 65)⟩,⟨Z1175,(R (R Z4773 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1990,(R (R Z5380 u84 84) u126 126),Z1990,Z1990⟩,⟨Z2755,(R Z6620 u95 95),Z2755,Z2755⟩⟩,⟨⟨(R Z349 u72 72),Z3793,(R Z7817 u95 95),(R Z349 u72 72)⟩,⟨Z1324,(R (R Z4842 u8 8) u72 72),Z1324,Z1324⟩,⟨(R u43 Z2213 43),(R Z5588 u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2860,Z6869,Z2860,Z2860⟩⟩,⟨⟨(R u16 Z726 16),(R (R Z4020 u8 8) u72 72),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u78 Z1553 78),(R Z4951 u84 84),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨Z2329,Z5779,Z2329,Z2329⟩,⟨(R u124 (R u92 Z3082 92) 124),(R Z7271 u95 95),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z1067,(R Z4426 u90 90),Z1067,Z1067⟩,⟨(R u107 Z1819 107),(R Z5242 u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),Z6326,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u124 Z3296 124),Z7500,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3610,Z7684,(R u65 Z130 65)⟩,⟨Z1201,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1201,Z1201⟩,⟨Z2047,(R (R Z5413 u84 84) u126 126),Z2047,Z2047⟩,⟨Z2789,Z6784,Z2789,Z2789⟩⟩,⟨⟨(R u78 Z486 78),Z3826,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u92 Z1389 92),(R (R Z4860 u8 8) u72 72),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2235 107),(R (R Z5648 u90 90) u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2880,Z7115,Z2880,Z2880⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4072 u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1586,(R Z5000 u126 126),Z1586,Z1586⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5819,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3111 45),Z7414,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z1100,Z4514,Z1100,Z1100⟩,⟨Z1869,Z5268,Z1869,Z1869⟩,⟨(R u113 Z2602 113),Z6404,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3339,Z7538,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z7584,(R u65 Z21 65)⟩,⟨(R u70 Z1137 70),(R Z4702 u126 126),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u45 Z1899 45),(R Z5328 u84 84),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u124 Z2665 124),(R Z6462 u95 95),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3680,(R Z7774 u95 95),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1242,(R (R Z4812 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2086,Z5499,Z2086,Z2086⟩,⟨Z2831,Z6814,Z2831,Z2831⟩⟩,⟨⟨Z565,Z3880,Z565,Z565⟩,⟨Z1498,(R (R Z4883 u8 8) u72 72),Z1498,Z1498⟩,⟨(R u107 Z2275 107),Z5711,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2942,Z7201,Z2942,Z2942⟩⟩,⟨⟨Z958,(R Z4246 u126 126),Z958,Z958⟩,⟨(R Z1647 u28 28),(R Z5196 u84 84),(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨(R u113 Z2506 113),Z5984,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3184,Z7440,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,Z7629,(R u1 Z43 1)⟩,⟨Z1159,(R (R Z4743 u8 8) u72 72),Z1159,Z1159⟩,⟨(R u70 Z1973 70),(R (R Z5351 u84 84) u90 90),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2720 113),Z6585,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z320,Z3733,Z7792,Z320⟩,⟨Z1299,(R (R (R Z4829 u8 8) u72 72) u90 90),Z1299,Z1299⟩,⟨Z2155,Z5547,Z2155,Z2155⟩,⟨Z2848,Z6850,Z2848,Z2848⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z3992 u8 8) u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1526,Z4925,Z1526,Z1526⟩,⟨(R u109 Z2316 109),(R Z5759 u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3016 43),Z7242,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z996,Z4350,Z996,Z996⟩,⟨Z1772,Z5223,Z1772,Z1772⟩,⟨(R u49 Z2523 49),(R Z6202 u95 95),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3264,Z7475,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,(R Z7662 u95 95),(R u1 Z91 1)⟩,⟨Z1181,(R (R Z4777 u8 8) u72 72),Z1181,Z1181⟩,⟨Z2017,(R (R Z5388 u84 84) u126 126),Z2017,Z2017⟩,⟨Z2763,Z6698,Z2763,Z2763⟩⟩,⟨⟨(R u1 Z414 1),Z3800,Z7837,(R u1 Z414 1)⟩,⟨(R Z1329 u28 28),(R (R (R Z4847 u8 8) u72 72) u126 126),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u43 Z2222 43),(R (R Z5606 u90 90) u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2865,Z6873,Z2865,Z2865⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (R Z4030 u8 8) u72 72),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1574,Z4955,Z1574,Z1574⟩,⟨(R u45 Z2334 45),Z5785,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3090 124),Z7292,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z1077,(R Z4454 u90 90),Z1077,Z1077⟩,⟨Z1833,Z5247,Z1833,Z1833⟩,⟨(R u113 Z2555 113),Z6336,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3300,Z7506,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3617,Z7701,(R Z163 u8 8)⟩,⟨Z1206,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1206,Z1206⟩,⟨Z2051,Z5426,Z2051,Z2051⟩,⟨Z2807,Z6789,Z2807,Z2807⟩⟩,⟨⟨(R u78 Z503 78),Z3830,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1412 u95 95),(R (R Z4864 u8 8) u72 72),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u107 Z2239 107),Z5658,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2884,Z7140,Z2884,Z2884⟩⟩,⟨⟨Z894,Z4100,Z894,Z894⟩,⟨Z1590,Z5012,Z1590,Z1590⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5833 u126 126),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3143 109),Z7419,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1108,Z4558,Z1108,Z1108⟩,⟨Z1876,Z5272,Z1876,Z1876⟩,⟨(R u113 Z2614 113),(R Z6418 u95 95),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3359,(R Z7545 u95 95),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,Z7600,(R u65 Z25 65)⟩,⟨Z1143,(R Z4716 u126 126),Z1143,Z1143⟩,⟨(R u109 Z1930 109),(R Z5334 u84 84),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2677 u84 84),Z6482,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z231 65),Z3686,Z7778,(R u65 Z231 65)⟩,⟨(R Z1251 u72 72),(R (R Z4816 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2096,(R Z5516 u90 90),Z2096,Z2096⟩,⟨Z2836,(R Z6821 u95 95),Z2836,Z2836⟩⟩,⟨⟨(R u92 Z599 92),Z3884,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1509,(R (R Z4888 u8 8) u72 72),Z1509,Z1509⟩,⟨(R u45 Z2299 45),Z5716,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2956,Z7218,Z2956,Z2956⟩⟩,⟨⟨Z979,(R Z4258 u84 84),Z979,Z979⟩,⟨(R (R Z1675 u80 80) u95 95),(R Z5204 u84 84),(R (R Z1675 u80 80) u95 95),(R (R Z1675 u80 80) u95 95)⟩,⟨(R u113 Z2510 113),Z6006,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3232,Z7454,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,Z7638,(R u65 Z63 65)⟩,⟨Z1163,(R (R Z4747 u8 8) u72 72),Z1163,Z1163⟩,⟨Z1981,(R Z5357 u84 84),Z1981,Z1981⟩,⟨Z2734,Z6592,Z2734,Z2734⟩⟩,⟨⟨Z341,Z3759,(R Z7797 u95 95),Z341⟩,⟨(R Z1305 u90 90),(R (R (R Z4833 u8 8) u72 72) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2195,Z5567,Z2195,Z2195⟩,⟨Z2852,Z6854,Z2852,Z2852⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4002 u8 8) u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1534,(R Z4938 u84 84),Z1534,Z1534⟩,⟨(R u109 Z2321 109),(R Z5766 u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7257 u95 95),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z1005,Z4378,Z1005,Z1005⟩,⟨Z1779,Z5231,Z1779,Z1779⟩,⟨(R u49 Z2527 49),Z6300,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3272,Z7483,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3594,Z7673,(R u65 Z115 65)⟩,⟨Z1190,(R (R (R Z4782 u8 8) u72 72) u126 126),Z1190,Z1190⟩,⟨Z2025,(R Z5396 u84 84),Z2025,Z2025⟩,⟨Z2776,Z6749,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z449 65),Z3816,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,(R (R Z4851 u8 8) u72 72),Z1371,Z1371⟩,⟨(R u107 Z2226 107),(R (R Z5615 u90 90) u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2870,Z7073,Z2870,Z2870⟩⟩,⟨⟨(R u16 Z784 16),(R (R (R Z4042 u8 8) u72 72) u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1578,(R Z4981 u90 90),Z1578,Z1578⟩,⟨(R u109 Z2357 109),Z5791,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R u92 Z3094 92) 124),(R Z7403 u95 95),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨Z1090,(R Z4466 u90 90),Z1090,Z1090⟩,⟨Z1849,(R Z5256 u126 126),Z1849,Z1849⟩,⟨Z2574,Z6348,Z2574,Z2574⟩,⟨(R Z3314 u126 126),Z7513,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3633,(R Z7710 u95 95),(R Z167 u8 8)⟩,⟨Z1214,(R (R Z4799 u8 8) u72 72),Z1214,Z1214⟩,⟨Z2057,(R Z5438 u90 90),Z2057,Z2057⟩,⟨Z2811,Z6793,Z2811,Z2811⟩⟩,⟨⟨(R u43 Z522 43),Z3848,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u124 (R u92 Z1458 92) 124),(R (R Z4869 u8 8) u72 72),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u43 Z2243 43),Z5667,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2888,(R Z7151 u95 95),Z2888,Z2888⟩⟩,⟨⟨Z905,Z4118,Z905,Z905⟩,⟨Z1594,Z5028,Z1594,Z1594⟩,⟨Z2482,(R Z5855 u126 126),Z2482,Z2482⟩,⟨(R u109 Z3151 109),Z7423,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1122,Z4576,Z1122,Z1122⟩,⟨Z1880,Z5287,Z1880,Z1880⟩,⟨Z2628,Z6428,Z2628,Z2628⟩,⟨Z3388,Z7566,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3439,Z7573,(R u1 Z4 1)⟩,⟨(R u70 Z1129 70),(R Z4616 u126 126),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1885,Z5302,Z1885,Z1885⟩,⟨Z2651,Z6440,Z2651,Z2651⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3652,Z7729,(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1224 u8 8),(R (R Z4804 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2072 u8 8),Z5449,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2818,Z6801,Z2818,Z2818⟩⟩,⟨⟨(R u107 Z548 107),Z3873,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1471,(R (R Z4875 u8 8) u72 72),Z1471,Z1471⟩,⟨(R u43 Z2251 43),(R Z5691 u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2893,Z7191,Z2893,Z2893⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z4208,(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1629,Z5047,Z1629,Z1629⟩,⟨(R u49 Z2490 49),Z5865,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3173,Z7430,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3519,(R Z7608 u95 95),(R u65 Z30 65)⟩,⟨Z1152,(R (R Z4736 u8 8) u72 72),Z1152,Z1152⟩,⟨Z1955,(R (R Z5340 u84 84) u90 90),Z1955,Z1955⟩,⟨(R u49 Z2700 49),(R Z6572 u95 95),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3712,Z7784,(R u78 (R u70 Z281 70) 78)⟩,⟨Z1261,(R (R Z4821 u8 8) u72 72),Z1261,Z1261⟩,⟨(R Z2101 u72 72),(R Z5530 u126 126),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2841,Z6827,Z2841,Z2841⟩⟩,⟨⟨Z618,(R (R Z3975 u8 8) u72 72),Z618,Z618⟩,⟨(R Z1516 u95 95),(R (R Z4894 u8 8) u72 72),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u45 Z2309 45),(R Z5745 u126 126),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2971,Z7229,Z2971,Z2971⟩⟩,⟨⟨(R Z985 u84 84),(R Z4296 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1731,Z5210,Z1731,Z1731⟩,⟨(R u113 Z2516 113),Z6120,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3238,Z7459,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3566,Z7653,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1168,(R (R Z4770 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u70 Z1987 70),(R Z5372 u84 84),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2749,(R Z6602 u95 95),Z2749,Z2749⟩⟩,⟨⟨Z346,Z3767,(R Z7811 u95 95),Z346⟩,⟨Z1315,(R (R Z4839 u8 8) u72 72),Z1315,Z1315⟩,⟨Z2205,(R Z5582 u126 126),Z2205,Z2205⟩,⟨Z2857,(R Z6860 u95 95),Z2857,Z2857⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z4012 u8 8) u72 72),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R Z1544 u14 14),(R Z4947 u84 84),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 Z2326 109),Z5775,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3042 107),Z7264,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1063,(R Z4415 u126 126),Z1063,Z1063⟩,⟨(R u43 Z1789 43),(R Z5237 u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),Z6314,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3280,Z7490,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3606,Z7679,(R u65 Z126 65)⟩,⟨(R Z1198 u95 95),(R (R (R Z4787 u8 8) u72 72) u84 84),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2043,(R Z5408 u84 84),Z2043,Z2043⟩,⟨(R Z2785 u126 126),Z6780,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z480 u14 14),Z3823,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1383 u28 28),(R (R (R Z4857 u8 8) u72 72) u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2232 107),(R Z5643 u90 90),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2876,Z7103,Z2876,Z2876⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4058 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1583,Z4991,Z1583,Z1583⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5809 u126 126),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 Z3099 124),Z7410,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z1096,(R Z4506 u126 126),Z1096,Z1096⟩,⟨Z1862,Z5264,Z1862,Z1862⟩,⟨(R u49 Z2588 49),(R Z6370 u95 95),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3326,Z7534,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z7577,(R u1 Z18 1)⟩,⟨Z1134,(R Z4688 u126 126),Z1134,Z1134⟩,⟨Z1889,(R Z5308 u126 126),Z1889,Z1889⟩,⟨(R u124 Z2659 124),Z6458,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z194,Z3672,(R Z7771 u95 95),Z194⟩,⟨Z1229,(R (R Z4808 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2080,Z5473,Z2080,Z2080⟩,⟨Z2822,Z6809,Z2822,Z2822⟩⟩,⟨⟨(R u107 Z557 107),Z3877,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1489,(R (R Z4879 u8 8) u72 72),Z1489,Z1489⟩,⟨(R u107 Z2272 107),(R Z5707 u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u113 Z2928 113),Z7197,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z936,Z4232,Z936,Z936⟩,⟨(R u16 Z1639 16),(R Z5056 u126 126),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2496 49),Z5970,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3181,Z7435,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z35,Z3525,Z7622,Z35⟩,⟨Z1156,(R (R Z4740 u8 8) u72 72),Z1156,Z1156⟩,⟨(R Z1966 u6 6),(R (R Z5347 u84 84) u90 90),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2714 113),Z6580,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3718,Z7788,(R u78 (R u70 Z293 70) 78)⟩,⟨Z1279,(R (R (R Z4826 u8 8) u72 72) u90 90),Z1279,Z1279⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5540 u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2845,Z6838,Z2845,Z2845⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1521,(R (R Z4900 u8 8) u72 72),Z1521,Z1521⟩,⟨(R u109 Z2313 109),(R Z5752 u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7237,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z992,Z4322,Z992,Z992⟩,⟨Z1756,(R Z5220 u126 126),Z1756,Z1756⟩,⟨(R u113 Z2520 113),Z6174,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3261 u95 95),(R Z7467 u95 95),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z7657,Z88⟩,⟨Z1177,(R (R Z4774 u8 8) u72 72),Z1177,Z1177⟩,⟨Z1996,(R Z5381 u84 84),Z1996,Z1996⟩,⟨Z2756,(R Z6622 u95 95),Z2756,Z2756⟩⟩,⟨⟨(R Z350 u72 72),Z3794,Z7819,(R Z350 u72 72)⟩,⟨Z1325,(R (R Z4843 u8 8) u72 72),Z1325,Z1325⟩,⟨(R u43 Z2214 43),(R Z5593 u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2861,Z6870,Z2861,Z2861⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4024 u8 8) u72 72),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u78 Z1559 78),Z4952,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2330 45),(R Z5781 u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3083 124),Z7281,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z1068,(R Z4450 u90 90),Z1068,Z1068⟩,⟨(R u107 Z1827 107),(R Z5243 u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),Z6328,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u124 Z3297 124),Z7501,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨Z141,Z3613,Z7687,Z141⟩,⟨Z1202,(R (R (R Z4791 u8 8) u72 72) u84 84),Z1202,Z1202⟩,⟨Z2048,(R Z5414 u84 84),Z2048,Z2048⟩,⟨Z2795,(R Z6785 u95 95),Z2795,Z2795⟩⟩,⟨⟨(R u78 Z492 78),Z3827,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u92 Z1390 92),(R (R Z4861 u8 8) u72 72),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2236 107),(R Z5649 u90 90),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2881,(R Z7137 u95 95),Z2881,Z2881⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4076,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1587,Z5007,Z1587,Z1587⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5828,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 Z3115 45),(R Z7415 u95 95),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1102,Z4534,Z1102,Z1102⟩,⟨Z1870,Z5269,Z1870,Z1870⟩,⟨(R u113 Z2603 113),Z6406,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3351,(R Z7541 u95 95),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R Z7597 u95 95),(R u65 Z22 65)⟩,⟨(R u70 Z1138 70),(R Z4704 u126 126),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u45 Z1904 45),(R Z5329 u84 84),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2666,Z6476,Z2666,Z2666⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3682,(R Z7775 u95 95),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z4813 u8 8) u72 72) u90 90),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2087,(R Z5501 u126 126),Z2087,Z2087⟩,⟨Z2833,Z6815,Z2833,Z2833⟩⟩,⟨⟨(R u16 Z576 16),Z3881,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1499,(R (R Z4884 u8 8) u72 72),Z1499,Z1499⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5712,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z2946,Z7214,Z2946,Z2946⟩⟩,⟨⟨Z959,(R Z4248 u126 126),Z959,Z959⟩,⟨(R u92 Z1662 92),(R Z5197 u84 84),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2507 113),Z5994,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3211,Z7442,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,Z7632,(R u1 Z44 1)⟩,⟨Z1160,(R (R Z4744 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1975,(R Z5352 u84 84),Z1975,Z1975⟩,⟨(R u113 Z2725 113),Z6586,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3735,Z7793,(R Z321 u8 8)⟩,⟨(R Z1301 u90 90),(R (R (R Z4830 u8 8) u72 72) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2175,(R Z5549 u126 126),Z2175,Z2175⟩,⟨Z2849,Z6851,Z2849,Z2849⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z3996 u8 8) u72 72),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1528,Z4927,Z1528,Z1528⟩,⟨(R u109 Z2317 109),Z5760,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3018 43),Z7244,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z999,(R Z4362 u126 126),Z999,Z999⟩,⟨Z1774,Z5224,Z1774,Z1774⟩,⟨(R u49 Z2524 49),Z6232,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3266,Z7477,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R Z7663 u95 95),(R u1 Z92 1)⟩,⟨Z1184,(R (R Z4778 u8 8) u72 72),Z1184,Z1184⟩,⟨Z2018,(R Z5389 u84 84),Z2018,Z2018⟩,⟨Z2764,Z6700,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),Z3810,Z7839,(R u65 Z434 65)⟩,⟨(R Z1330 u28 28),(R (R Z4848 u8 8) u72 72),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2223 43),(R Z5608 u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2866,Z6875,Z2866,Z2866⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (R Z4032 u8 8) u72 72),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1575,Z4961,Z1575,Z1575⟩,⟨(R u45 Z2335 45),(R Z5788 u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7398,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z1082,(R Z4456 u90 90),Z1082,Z1082⟩,⟨Z1837,Z5248,Z1837,Z1837⟩,⟨(R u113 Z2556 113),Z6342,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u124 Z3307 124),Z7507,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3619,Z7703,(R Z164 u8 8)⟩,⟨Z1208,(R (R (R Z4795 u8 8) u72 72) u84 84),Z1208,Z1208⟩,⟨Z2052,Z5430,Z2052,Z2052⟩,⟨Z2808,Z6790,Z2808,Z2808⟩⟩,⟨⟨(R Z509 u90 90),Z3835,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u92 Z1445 92),(R (R (R Z4866 u8 8) u72 72) u126 126),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2240 107),Z5662,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2885,Z7141,Z2885,Z2885⟩⟩,⟨⟨Z895,Z4104,Z895,Z895⟩,⟨Z1591,Z5023,Z1591,Z1591⟩,⟨Z2435,(R Z5837 u126 126),Z2435,Z2435⟩,⟨(R u109 Z3145 109),Z7420,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1110,Z4570,Z1110,Z1110⟩,⟨Z1877,Z5273,Z1877,Z1877⟩,⟨(R u113 Z2616 113),(R Z6420 u95 95),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3382,Z7552,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,Z7601,(R u65 Z26 65)⟩,⟨Z1148,(R Z4730 u126 126),Z1148,Z1148⟩,⟨(R u109 Z1931 109),(R Z5335 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,Z6490,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z232 65),Z3691,Z7779,(R u65 Z232 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z4817 u8 8) u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2097 u72 72),(R Z5520 u90 90),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2837,Z6823,Z2837,Z2837⟩⟩,⟨⟨(R u92 Z605 92),Z3885,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1510,(R (R Z4889 u8 8) u72 72),Z1510,Z1510⟩,⟨(R u45 Z2300 45),(R Z5723 u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2963,Z7223,Z2963,Z2963⟩⟩,⟨⟨Z980,(R (R Z4262 u84 84) u90 90),Z980,Z980⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5206 u84 84) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),Z6008,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3234,Z7455,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3555,Z7639,(R u65 Z64 65)⟩,⟨Z1164,(R (R (R Z4749 u8 8) u72 72) u126 126),Z1164,Z1164⟩,⟨(R u70 Z1982 70),(R Z5358 u84 84),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2736,Z6597,Z2736,Z2736⟩⟩,⟨⟨Z342,Z3761,(R Z7798 u95 95),Z342⟩,⟨Z1306,(R (R (R Z4834 u8 8) u72 72) u90 90),Z1306,Z1306⟩,⟨Z2201,(R Z5575 u126 126),Z2201,Z2201⟩,⟨Z2853,Z6855,Z2853,Z2853⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4004 u8 8) u72 72),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1537,(R (R Z4939 u84 84) u90 90),Z1537,Z1537⟩,⟨(R u109 Z2322 109),Z5767,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7258,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z1008,Z4382,Z1008,Z1008⟩,⟨Z1780,(R Z5233 u126 126),Z1780,Z1780⟩,⟨(R u49 Z2528 49),Z6302,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3273,Z7484,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,Z7674,(R u65 Z116 65)⟩,⟨Z1193,(R (R Z4783 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2028,(R Z5399 u84 84),Z2028,Z2028⟩,⟨(R Z2781 u126 126),Z6758,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z455,Z3817,Z455,Z455⟩,⟨Z1377,(R (R Z4852 u8 8) u72 72),Z1377,Z1377⟩,⟨(R u107 Z2227 107),(R Z5616 u90 90),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2872,Z7078,Z2872,Z2872⟩⟩,⟨⟨(R u16 Z787 16),(R (R (R Z4044 u8 8) u72 72) u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1579,(R Z4985 u90 90),Z1579,Z1579⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5792,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u124 Z3095 124),Z7405,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z1091,Z4470,Z1091,Z1091⟩,⟨Z1850,Z5257,Z1850,Z1850⟩,⟨Z2575,Z6350,Z2575,Z2575⟩,⟨Z3318,(R Z7514 u95 95),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z176,Z3635,(R Z7711 u95 95),Z176⟩,⟨Z1216,(R (R (R Z4800 u8 8) u72 72) u90 90),Z1216,Z1216⟩,⟨Z2060,(R Z5439 u90 90),Z2060,Z2060⟩,⟨Z2812,Z6794,Z2812,Z2812⟩⟩,⟨⟨(R u43 Z531 43),Z3854,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 (R (R Z1460 u84 84) u90 90) 92),(R (R Z4870 u8 8) u72 72),(R u92 (R (R Z1460 u84 84) u90 90) 92),(R u92 (R (R Z1460 u84 84) u90 90) 92)⟩,⟨(R u43 Z2244 43),(R Z5670 u126 126),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2889,Z7167,Z2889,Z2889⟩⟩,⟨⟨Z906,Z4120,Z906,Z906⟩,⟨Z1596,Z5031,Z1596,Z1596⟩,⟨(R Z2483 u80 80),Z5856,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R Z3153 u126 126),Z7425,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u70 Z1124 70),(R Z4582 u126 126),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1881,Z5288,Z1881,Z1881⟩,⟨Z2640,Z6430,Z2640,Z2640⟩,⟨Z3417,Z7567,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,Z7574,(R u1 Z5 1)⟩,⟨Z1130,Z4632,Z1130,Z1130⟩,⟨Z1886,Z5303,Z1886,Z1886⟩,⟨(R Z2652 u60 60),Z6442,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z191 u84 84),Z3654,Z7732,(R Z191 u84 84)⟩,⟨(R Z1225 u8 8),(R (R Z4805 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2076,(R Z5452 u126 126),Z2076,Z2076⟩,⟨Z2819,Z6803,Z2819,Z2819⟩⟩,⟨⟨(R u107 Z551 107),Z3874,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1477,(R (R Z4876 u8 8) u72 72),Z1477,Z1477⟩,⟨(R u107 Z2269 107),Z5697,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u49 Z2902 49),Z7193,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z932 u84 84),Z4210,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u16 Z1633 16),Z5050,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2491 49),(R Z5868 u126 126),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3176,Z7431,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,(R Z7611 u95 95),(R u65 Z31 65)⟩,⟨Z1153,(R (R Z4737 u8 8) u72 72),Z1153,Z1153⟩,⟨Z1960,(R (R Z5341 u84 84) u90 90),Z1960,Z1960⟩,⟨(R u113 Z2708 113),Z6574,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3713,Z7785,(R u78 (R u70 Z282 70) 78)⟩,⟨Z1275,(R (R Z4822 u8 8) u72 72),Z1275,Z1275⟩,⟨Z2102,Z5531,Z2102,Z2102⟩,⟨Z2842,Z6828,Z2842,Z2842⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z3976 u8 8) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1518 u95 95),(R (R (R Z4896 u8 8) u72 72) u126 126),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u45 Z2310 45),Z5746,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2972 u60 60),Z7232,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4308 u84 84) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1742,Z5213,Z1742,Z1742⟩,⟨(R u113 Z2517 113),Z6136,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3239,Z7460,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3569,Z7654,(R u65 Z69 65)⟩,⟨Z1170,(R (R (R Z4771 u8 8) u72 72) u90 90),Z1170,Z1170⟩,⟨(R u70 Z1988 70),(R Z5377 u84 84),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2750,(R Z6610 u95 95),Z2750,Z2750⟩⟩,⟨⟨(R Z347 u72 72),Z3769,(R Z7814 u95 95),(R Z347 u72 72)⟩,⟨Z1316,(R (R Z4840 u8 8) u72 72),Z1316,Z1316⟩,⟨Z2206,Z5583,Z2206,Z2206⟩,⟨Z2858,(R Z6862 u95 95),Z2858,Z2858⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z4016 u8 8) u72 72),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1547,(R Z4948 u84 84),Z1547,Z1547⟩,⟨(R u109 Z2327 109),(R Z5777 u126 126),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3044 107),(R Z7269 u95 95),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1064,(R Z4416 u126 126),Z1064,Z1064⟩,⟨(R u107 Z1815 107),(R Z5239 u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),Z6316,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3284,Z7492,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3608,Z7682,(R u65 Z127 65)⟩,⟨(R Z1199 u95 95),(R (R (R Z4788 u8 8) u72 72) u84 84),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2044,(R (R Z5410 u84 84) u126 126),Z2044,Z2044⟩,⟨(R Z2786 u126 126),Z6781,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z484 u14 14),Z3824,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1385 u28 28),(R (R Z4858 u8 8) u72 72),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2233 107),(R (R Z5645 u90 90) u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2878,Z7109,Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4060 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1584,Z4996,Z1584,Z1584⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5810,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3105,Z7411,Z3105,Z3105⟩⟩,⟨⟨Z1097,(R Z4508 u126 126),Z1097,Z1097⟩,⟨Z1866,(R Z5266 u126 126),Z1866,Z1866⟩,⟨(R u49 Z2590 49),Z6384,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3328,Z7535,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,Z7579,(R u65 Z19 65)⟩,⟨(R u70 Z1135 70),Z4694,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1890,Z5309,Z1890,Z1890⟩,⟨Z2660,Z6459,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z206 1),Z3675,(R Z7772 u95 95),(R u1 Z206 1)⟩,⟨Z1231,(R (R Z4809 u8 8) u72 72),Z1231,Z1231⟩,⟨Z2081,Z5483,Z2081,Z2081⟩,⟨Z2823,(R Z6810 u95 95),Z2823,Z2823⟩⟩,⟨⟨(R u107 Z558 107),Z3878,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1490,(R (R (R Z4881 u8 8) u72 72) u126 126),Z1490,Z1490⟩,⟨(R u107 Z2273 107),Z5708,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u113 Z2934 113),Z7198,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z941,Z4236,Z941,Z941⟩,⟨(R u16 Z1641 16),(R Z5194 u84 84),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2499 49),Z5972,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3182,(R Z7436 u95 95),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,Z7627,(R u1 Z38 1)⟩,⟨Z1157,(R (R Z4741 u8 8) u72 72),Z1157,Z1157⟩,⟨(R Z1967 u6 6),(R (R Z5348 u84 84) u90 90),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2718 113),Z6582,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3719,Z7790,(R (R u70 Z296 70) u72 72)⟩,⟨Z1293,(R (R (R Z4827 u8 8) u72 72) u90 90),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5541,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2846,(R Z6848 u95 95),Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R Z3988 u8 8) u72 72) u84 84),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1523,(R (R (R Z4903 u8 8) u72 72) u126 126),Z1523,Z1523⟩,⟨(R u109 Z2314 109),Z5756,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,Z7239,Z2999,Z2999⟩⟩,⟨⟨Z993,Z4324,Z993,Z993⟩,⟨Z1768,Z5221,Z1768,Z1768⟩,⟨(R u113 Z2521 113),Z6176,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3262 u95 95),Z7473,(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3577,Z7658,(R u1 Z89 1)⟩,⟨Z1178,(R (R Z4775 u8 8) u72 72),Z1178,Z1178⟩,⟨Z2003,(R Z5382 u84 84),Z2003,Z2003⟩,⟨Z2757,(R Z6626 u95 95),Z2757,Z2757⟩⟩,⟨⟨(R Z351 u72 72),Z3795,Z7833,(R Z351 u72 72)⟩,⟨Z1326,(R (R Z4844 u8 8) u72 72),Z1326,Z1326⟩,⟨(R u43 Z2217 43),(R Z5598 u90 90),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2862,Z6871,Z2862,Z2862⟩⟩,⟨⟨Z750,(R (R Z4026 u8 8) u72 72),Z750,Z750⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z4953 u90 90),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2331 45),Z5782,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7288,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨Z1070,(R Z4451 u90 90),Z1070,Z1070⟩,⟨(R u107 Z1828 107),(R (R Z5245 u90 90) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),Z6332,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3298,Z7503,Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z161,Z3614,(R Z7697 u95 95),Z161⟩,⟨Z1203,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1203,Z1203⟩,⟨Z2049,(R (R Z5417 u84 84) u126 126),Z2049,Z2049⟩,⟨Z2796,Z6787,Z2796,Z2796⟩⟩,⟨⟨(R u78 Z496 78),Z3828,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u92 Z1394 92),(R (R Z4862 u8 8) u72 72),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2237 107),(R (R Z5652 u90 90) u126 126),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2882,Z7138,Z2882,Z2882⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4088,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1588,Z5008,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5830 u126 126),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3117 45),Z7417,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1104,(R Z4546 u126 126),Z1104,Z1104⟩,⟨Z1873,Z5270,Z1873,Z1873⟩,⟨(R u113 Z2604 113),Z6414,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3353,(R Z7543 u95 95),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,Z7598,(R u65 Z23 65)⟩,⟨(R u70 Z1140 70),Z4708,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 Z1918 109),(R Z5330 u84 84),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2668 124),Z6478,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3683,Z7776,(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1249 u84 84),(R (R Z4814 u8 8) u72 72),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2089,(R Z5504 u126 126),Z2089,Z2089⟩,⟨Z2834,Z6816,Z2834,Z2834⟩⟩,⟨⟨(R Z589 u28 28),Z3882,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1500,(R (R Z4885 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u107 Z2277 107),Z5713,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2952,Z7215,Z2952,Z2952⟩⟩,⟨⟨Z960,Z4250,Z960,Z960⟩,⟨(R u92 Z1664 92),(R Z5198 u84 84),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨(R u113 Z2508 113),Z5996,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3213,Z7443,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,Z7634,(R u1 Z45 1)⟩,⟨Z1161,(R (R Z4745 u8 8) u72 72),Z1161,Z1161⟩,⟨(R u70 Z1976 70),(R Z5353 u84 84),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2726 113),Z6587,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3756,Z7795,(R Z323 u8 8)⟩,⟨(R Z1302 u90 90),(R (R (R Z4831 u8 8) u72 72) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2176,Z5550,Z2176,Z2176⟩,⟨Z2850,Z6852,Z2850,Z2850⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R Z3998 u8 8) u72 72) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1530,Z4932,Z1530,Z1530⟩,⟨(R u109 Z2319 109),Z5763,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u43 Z3019 43),Z7246,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z1001,(R Z4370 u90 90),Z1001,Z1001⟩,⟨Z1775,Z5225,Z1775,Z1775⟩,⟨(R u49 Z2525 49),Z6296,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3267,Z7479,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,(R Z7664 u95 95),(R u1 Z100 1)⟩,⟨Z1186,(R (R Z4779 u8 8) u72 72),Z1186,Z1186⟩,⟨Z2020,(R Z5392 u84 84),Z2020,Z2020⟩,⟨Z2772,Z6739,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z440 65),Z3811,Z7843,(R u65 Z440 65)⟩,⟨(R Z1333 u28 28),(R (R Z4849 u8 8) u72 72),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u43 Z2224 43),(R Z5609 u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2867,Z6883,Z2867,Z2867⟩⟩,⟨⟨(R Z776 u95 95),(R (R Z4034 u8 8) u72 72),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1576,(R Z4964 u126 126),Z1576,Z1576⟩,⟨(R u45 Z2337 45),Z5789,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3092 124),Z7399,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z1083,(R (R Z4462 u90 90) u126 126),Z1083,Z1083⟩,⟨Z1838,Z5253,Z1838,Z1838⟩,⟨(R u113 Z2557 113),Z6344,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u124 Z3308 124),Z7508,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨Z165,Z3620,Z7704,Z165⟩,⟨Z1210,(R (R (R (R Z4797 u8 8) u72 72) u84 84) u126 126),Z1210,Z1210⟩,⟨Z2054,(R Z5431 u90 90),Z2054,Z2054⟩,⟨Z2809,Z6791,Z2809,Z2809⟩⟩,⟨⟨Z512,Z3845,Z512,Z512⟩,⟨(R u124 (R u92 Z1446 92) 124),(R (R Z4867 u8 8) u72 72),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u107 Z2241 107),Z5663,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2886,Z7142,Z2886,Z2886⟩⟩,⟨⟨Z898,Z4108,Z898,Z898⟩,⟨Z1592,Z5024,Z1592,Z1592⟩,⟨(R u16 Z2455 16),Z5846,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u109 Z3147 109),Z7421,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1113,Z4572,Z1113,Z1113⟩,⟨Z1878,(R Z5275 u126 126),Z1878,Z1878⟩,⟨(R u113 Z2617 113),Z6422,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3384,Z7558,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,Z7602,(R u65 Z27 65)⟩,⟨Z1149,(R Z4732 u126 126),Z1149,Z1149⟩,⟨Z1939,(R Z5336 u84 84),Z1939,Z1939⟩,⟨(R u49 Z2682 49),(R Z6502 u95 95),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3696,Z7781,(R u65 Z233 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z4818 u8 8) u72 72),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R Z2098 u72 72),Z5521,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2838,Z6824,Z2838,Z2838⟩⟩,⟨⟨(R u92 Z607 92),Z3886,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1513 u95 95),(R (R Z4890 u8 8) u72 72),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u45 Z2301 45),(R Z5736 u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2965,Z7225,Z2965,Z2965⟩⟩,⟨⟨Z981,(R Z4266 u84 84),Z981,Z981⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5207 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),Z6012,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3235,Z7456,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3557,Z7641,(R u65 Z65 65)⟩,⟨Z1165,(R (R Z4750 u8 8) u72 72),Z1165,Z1165⟩,⟨(R u70 Z1984 70),(R (R Z5361 u84 84) u126 126),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2743,Z6598,Z2743,Z2743⟩⟩,⟨⟨Z343,Z3762,(R Z7800 u95 95),Z343⟩,⟨Z1312,(R (R (R (R Z4836 u8 8) u72 72) u90 90) u126 126),Z1312,Z1312⟩,⟨Z2202,Z5577,Z2202,Z2202⟩,⟨Z2854,(R Z6856 u95 95),Z2854,Z2854⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z4006 u8 8) u72 72),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R Z1540 u14 14),(R Z4940 u84 84),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u109 Z2323 109),Z5770,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7259,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R Z1010 u28 28),Z4402,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1781,Z5234,Z1781,Z1781⟩,⟨(R u49 Z2529 49),Z6304,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3274,Z7485,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,Z7675,(R u65 Z117 65)⟩,⟨(R Z1195 u95 95),(R (R (R Z4784 u8 8) u72 72) u84 84),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2029,(R (R Z5401 u84 84) u126 126),Z2029,Z2029⟩,⟨(R Z2782 u126 126),Z6762,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z459,Z3818,Z459,Z459⟩,⟨Z1378,(R (R Z4853 u8 8) u72 72),Z1378,Z1378⟩,⟨(R u107 Z2228 107),(R (R Z5630 u90 90) u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2873,Z7086,Z2873,Z2873⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4046 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1580,(R Z4986 u90 90),Z1580,Z1580⟩,⟨(R u109 Z2360 109),(R Z5794 u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7406,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z1093,Z4474,Z1093,Z1093⟩,⟨Z1852,Z5258,Z1852,Z1852⟩,⟨(R u49 Z2576 49),Z6356,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3321,(R Z7531 u95 95),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z182,Z3637,Z7721,Z182⟩,⟨Z1219,(R (R Z4801 u8 8) u72 72),Z1219,Z1219⟩,⟨Z2061,(R (R Z5441 u90 90) u126 126),Z2061,Z2061⟩,⟨Z2815,Z6797,Z2815,Z2815⟩⟩,⟨⟨(R u107 Z542 107),Z3861,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1466,(R (R Z4871 u8 8) u72 72),Z1466,Z1466⟩,⟨(R u43 Z2246 43),Z5671,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2890,Z7169,Z2890,Z2890⟩⟩,⟨⟨Z907,(R Z4192 u84 84),Z907,Z907⟩,⟨Z1625,Z5032,Z1625,Z1625⟩,⟨(R Z2484 u80 80),(R Z5858 u126 126),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3160,(R Z7426 u95 95),Z3160,Z3160⟩⟩,⟨⟨Z1125,(R Z4584 u126 126),Z1125,Z1125⟩,⟨Z1882,(R Z5290 u126 126),Z1882,Z1882⟩,⟨Z2647,Z6434,Z2647,Z2647⟩,⟨Z3418,Z7569,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,Z7575,(R u1 Z8 1)⟩,⟨(R u70 Z1131 70),Z4675,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1887,(R Z5305 u126 126),Z1887,Z1887⟩,⟨(R Z2653 u60 60),Z6446,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3658,(R Z7769 u95 95),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1226 u8 8),(R (R Z4806 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2077,Z5459,Z2077,Z2077⟩,⟨Z2820,Z6805,Z2820,Z2820⟩⟩,⟨⟨(R u107 Z554 107),Z3875,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1487,(R (R Z4877 u8 8) u72 72),Z1487,Z1487⟩,⟨(R u107 Z2270 107),(R Z5700 u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2916,(R Z7194 u95 95),Z2916,Z2916⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z4214,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1634,(R Z5052 u126 126),Z1634,Z1634⟩,⟨(R u49 Z2492 49),(R Z5871 u126 126),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3179,Z7432,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3522,Z7619,(R u65 Z32 65)⟩,⟨Z1154,(R (R (R Z4738 u8 8) u72 72) u90 90),Z1154,Z1154⟩,⟨Z1964,(R (R Z5343 u84 84) u90 90),Z1964,Z1964⟩,⟨(R u113 Z2712 113),Z6576,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3715,Z7786,(R u78 (R u70 Z290 70) 78)⟩,⟨Z1276,(R (R (R Z4824 u8 8) u72 72) u126 126),Z1276,Z1276⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5532,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2843,Z6830,Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z3982 u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1519,(R (R Z4897 u8 8) u72 72),Z1519,Z1519⟩,⟨(R u45 Z2311 45),(R Z5748 u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z2975 124),Z7234,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z988,(R Z4318 u90 90),Z988,Z988⟩,⟨Z1754,Z5216,Z1754,Z1754⟩,⟨(R u113 Z2518 113),(R Z6140 u95 95),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3258,(R Z7464 u95 95),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3570,Z7655,(R u65 Z70 65)⟩,⟨Z1173,(R (R Z4772 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u70 Z1989 70),(R Z5378 u84 84),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2754,(R Z6614 u95 95),Z2754,Z2754⟩⟩,⟨⟨(R Z348 u72 72),Z3773,(R Z7816 u95 95),(R Z348 u72 72)⟩,⟨Z1317,(R (R Z4841 u8 8) u72 72),Z1317,Z1317⟩,⟨(R u43 Z2212 43),(R Z5586 u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2859,Z6863,Z2859,Z2859⟩⟩,⟨⟨Z724,(R (R Z4018 u8 8) u72 72),Z724,Z724⟩,⟨(R u78 Z1548 78),(R (R Z4950 u84 84) u126 126),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2328 109),Z5778,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3079 124),(R Z7270 u95 95),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z1065,(R Z4422 u90 90),Z1065,Z1065⟩,⟨(R u107 Z1818 107),(R Z5240 u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),(R Z6318 u95 95),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u124 Z3295 124),(R Z7493 u95 95),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3609,Z7683,(R u65 Z128 65)⟩,⟨(R Z1200 u95 95),(R (R (R Z4789 u8 8) u72 72) u84 84),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2046,(R Z5411 u84 84),Z2046,Z2046⟩,⟨Z2787,Z6782,Z2787,Z2787⟩⟩,⟨⟨(R Z485 u14 14),Z3825,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u92 Z1388 92),(R (R Z4859 u8 8) u72 72),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2234 107),(R Z5646 u90 90),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2879,(R Z7110 u95 95),Z2879,Z2879⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4070 u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1585,Z4997,Z1585,Z1585⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5816 u126 126),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3108 45),Z7412,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1099,Z4510,Z1099,Z1099⟩,⟨Z1867,Z5267,Z1867,Z1867⟩,⟨(R u49 Z2591 49),Z6402,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3337,Z7536,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R Z7580 u95 95),(R u65 Z20 65)⟩,⟨Z1136,Z4696,Z1136,Z1136⟩,⟨(R u45 Z1892 45),(R Z5312 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2662 124),Z6460,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z211 1),Z3677,(R Z7773 u95 95),(R u1 Z211 1)⟩,⟨Z1236,(R (R (R Z4811 u8 8) u72 72) u126 126),Z1236,Z1236⟩,⟨Z2083,Z5494,Z2083,Z2083⟩,⟨Z2828,Z6812,Z2828,Z2828⟩⟩,⟨⟨Z559,Z3879,Z559,Z559⟩,⟨Z1497,(R (R Z4882 u8 8) u72 72),Z1497,Z1497⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5709,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u113 Z2937 113),Z7200,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z957,Z4240,Z957,Z957⟩,⟨(R u16 Z1645 16),(R (R Z5195 u84 84) u90 90),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2505 49),Z5978,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3183,Z7438,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,Z7628,(R u1 Z39 1)⟩,⟨Z1158,(R (R Z4742 u8 8) u72 72),Z1158,Z1158⟩,⟨(R Z1969 u6 6),(R (R (R Z5350 u84 84) u90 90) u126 126),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2719 113),Z6584,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z3722,Z7791,Z300⟩,⟨Z1296,(R (R (R Z4828 u8 8) u72 72) u90 90),Z1296,Z1296⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5546,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2847,Z6849,Z2847,Z2847⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z3990 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1524,Z4922,Z1524,Z1524⟩,⟨(R u109 Z2315 109),Z5757,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3011 43),(R Z7240 u95 95),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z995,Z4326,Z995,Z995⟩,⟨Z1769,(R Z5222 u90 90),Z1769,Z1769⟩,⟨Z2522,Z6182,Z2522,Z2522⟩,⟨(R Z3263 u95 95),Z7474,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3578,Z7659,(R u1 Z90 1)⟩,⟨Z1180,(R (R Z4776 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2006,(R Z5385 u84 84),Z2006,Z2006⟩,⟨Z2759,(R Z6628 u95 95),Z2759,Z2759⟩⟩,⟨⟨Z406,Z3799,Z7834,Z406⟩,⟨Z1327,(R (R Z4845 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u43 Z2221 43),(R Z5603 u90 90),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2864,Z6872,Z2864,Z2864⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (R Z4028 u8 8) u72 72),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1573,Z4954,Z1573,Z1573⟩,⟨(R u45 Z2332 45),(R Z5784 u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7289,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z1076,(R Z4452 u90 90),Z1076,Z1076⟩,⟨(R u107 Z1830 107),(R Z5246 u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2554 113),Z6334,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3299,(R Z7504 u95 95),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3615,Z7699,(R Z162 u8 8)⟩,⟨Z1205,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1205,Z1205⟩,⟨Z2050,(R Z5418 u90 90),Z2050,Z2050⟩,⟨Z2801,Z6788,Z2801,Z2801⟩⟩,⟨⟨(R u78 Z498 78),Z3829,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u92 Z1395 92),(R (R Z4863 u8 8) u72 72),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2238 107),Z5653,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2883,Z7139,Z2883,Z2883⟩⟩,⟨⟨Z883,Z4092,Z883,Z883⟩,⟨Z1589,(R Z5010 u126 126),Z1589,Z1589⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5831,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3121 45),Z7418,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1106,Z4550,Z1106,Z1106⟩,⟨Z1875,Z5271,Z1875,Z1875⟩,⟨(R u113 Z2605 113),Z6416,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3357,(R Z7544 u95 95),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,Z7599,(R u65 Z24 65)⟩,⟨(R u70 Z1141 70),(R Z4714 u126 126),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u109 Z1924 109),(R Z5332 u84 84),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2671 124),Z6480,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3684,Z7777,(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z4815 u8 8) u72 72),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2092,(R Z5509 u90 90),Z2092,Z2092⟩,⟨Z2835,Z6820,Z2835,Z2835⟩⟩,⟨⟨(R u92 Z594 92),Z3883,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1501,(R (R (R Z4887 u8 8) u72 72) u126 126),Z1501,Z1501⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z5715 u126 126),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z2953,Z7216,Z2953,Z2953⟩⟩,⟨⟨Z962,Z4252,Z962,Z962⟩,⟨(R u92 Z1669 92),(R Z5202 u84 84),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R u113 Z2509 113),(R Z5998 u95 95),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3220,(R Z7453 u95 95),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3551,(R Z7635 u95 95),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1162,(R (R Z4746 u8 8) u72 72),Z1162,Z1162⟩,⟨(R u70 Z1979 70),(R Z5355 u84 84),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2731,Z6588,Z2731,Z2731⟩⟩,⟨⟨Z340,Z3758,Z7796,Z340⟩,⟨(R Z1304 u90 90),(R (R (R Z4832 u8 8) u72 72) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2178,Z5561,Z2178,Z2178⟩,⟨Z2851,Z6853,Z2851,Z2851⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4000 u8 8) u72 72) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1532,Z4933,Z1532,Z1532⟩,⟨(R u109 Z2320 109),Z5764,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7247,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z1002,Z4374,Z1002,Z1002⟩,⟨Z1778,Z5230,Z1778,Z1778⟩,⟨(R u49 Z2526 49),Z6298,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3268,Z7480,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3593,(R Z7666 u95 95),(R u1 Z104 1)⟩,⟨Z1187,(R (R Z4780 u8 8) u72 72),Z1187,Z1187⟩,⟨Z2021,(R Z5393 u84 84),Z2021,Z2021⟩,⟨Z2773,Z6742,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z446 65),Z3813,Z7851,(R u65 Z446 65)⟩,⟨Z1360,(R (R Z4850 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u43 Z2225 43),(R Z5613 u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2869,Z7069,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4036 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1577,(R Z4979 u90 90),Z1577,Z1577⟩,⟨(R u109 Z2356 109),Z5790,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7402,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z1089,(R (R Z4464 u90 90) u126 126),Z1089,Z1089⟩,⟨Z1841,Z5254,Z1841,Z1841⟩,⟨(R u113 Z2558 113),Z6346,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u124 Z3309 124),Z7511,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3632,(R Z7708 u95 95),(R Z166 u8 8)⟩,⟨Z1212,(R (R (R Z4798 u8 8) u72 72) u84 84),Z1212,Z1212⟩,⟨Z2055,(R Z5435 u90 90),Z2055,Z2055⟩,⟨Z2810,Z6792,Z2810,Z2810⟩⟩,⟨⟨(R u43 Z519 43),Z3847,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z4868 u8 8) u72 72),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨Z2242,Z5664,Z2242,Z2242⟩,⟨Z2887,Z7144,Z2887,Z2887⟩⟩,⟨⟨Z904,(R Z4116 u126 126),Z904,Z904⟩,⟨Z1593,(R Z5027 u126 126),Z1593,Z1593⟩,⟨Z2456,(R Z5852 u126 126),Z2456,Z2456⟩,⟨(R u109 Z3150 109),Z7422,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z1119 u6 6),Z4574,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1879,Z5276,Z1879,Z1879⟩,⟨Z2626,Z6426,Z2626,Z2626⟩,⟨Z3385,Z7561,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3512,Z7604,(R u65 Z28 65)⟩,⟨Z1150,(R (R Z4734 u8 8) u72 72),Z1150,Z1150⟩,⟨Z1943,(R (R Z5338 u84 84) u126 126),Z1943,Z1943⟩,⟨(R u49 Z2688 49),Z6532,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3708,Z7782,(R u65 Z237 65)⟩,⟨Z1254,(R (R Z4819 u8 8) u72 72),Z1254,Z1254⟩,⟨(R Z2099 u72 72),Z5522,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2839,Z6825,Z2839,Z2839⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z3973 u8 8) u72 72),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1514 u95 95),(R (R (R Z4892 u8 8) u72 72) u126 126),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u45 Z2306 45),Z5739,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2968 u60 60),Z7226,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z983 u84 84),(R Z4270 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5208,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),Z6110,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3236,Z7457,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3559,Z7642,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1166,(R (R (R Z4768 u8 8) u72 72) u84 84),Z1166,Z1166⟩,⟨(R u70 Z1985 70),(R Z5362 u84 84),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2744,Z6599,Z2744,Z2744⟩⟩,⟨⟨Z344,Z3763,(R Z7803 u95 95),Z344⟩,⟨Z1313,(R (R (R Z4837 u8 8) u72 72) u90 90),Z1313,Z1313⟩,⟨Z2203,(R Z5579 u126 126),Z2203,Z2203⟩,⟨Z2855,(R Z6857 u95 95),Z2855,Z2855⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z4008 u8 8) u72 72),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1541,(R Z4944 u84 84),Z1541,Z1541⟩,⟨(R u109 Z2324 109),Z5773,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3037 107),Z7261,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1042,(R Z4413 u126 126),Z1042,Z1042⟩,⟨Z1782,(R Z5235 u90 90),Z1782,Z1782⟩,⟨(R u49 Z2530 49),Z6306,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3278,Z7488,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3598,Z7676,(R u65 Z118 65)⟩,⟨(R Z1196 u95 95),(R (R (R Z4785 u8 8) u72 72) u84 84),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2032,(R Z5403 u84 84),Z2032,Z2032⟩,⟨Z2783,Z6763,Z2783,Z2783⟩⟩,⟨⟨Z469,Z3820,Z469,Z469⟩,⟨(R Z1381 u28 28),(R (R Z4854 u8 8) u72 72),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2229 107),(R Z5638 u90 90),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2874,Z7091,Z2874,Z2874⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4048 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1581,(R Z4987 u90 90),Z1581,Z1581⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5795,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7407,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨Z1094,Z4494,Z1094,Z1094⟩,⟨Z1853,Z5260,Z1853,Z1853⟩,⟨(R u49 Z2577 49),Z6366,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3322,Z7532,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3639,Z7722,(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1222 u8 8),(R (R Z4802 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2063,Z5443,Z2063,Z2063⟩,⟨Z2816,(R Z6798 u95 95),Z2816,Z2816⟩⟩,⟨⟨(R u107 Z545 107),Z3866,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1467,(R (R Z4872 u8 8) u72 72),Z1467,Z1467⟩,⟨(R u43 Z2247 43),(R Z5678 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2891,Z7189,Z2891,Z2891⟩⟩,⟨⟨Z908,(R Z4202 u90 90),Z908,Z908⟩,⟨Z1627,(R Z5034 u126 126),Z1627,Z1627⟩,⟨(R Z2485 u80 80),(R Z5862 u126 126),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3169,Z7428,Z3169,Z3169⟩⟩,⟨⟨(R u70 Z1127 70),Z4586,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1883,Z5298,Z1883,Z1883⟩,⟨(R Z2649 u60 60),Z6436,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3434,(R Z7570 u95 95),Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37530 ok37530)
