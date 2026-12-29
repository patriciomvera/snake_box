import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s28497 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 34142502014) (lf 3589) (lf 3589)) (node (lf 89647) (lf 17482168990796) (lf 89647) (lf 89647)) (node (lf 107089) (lf 14311925749768) (lf 107089) (lf 107089)) (node (lf 32408720081) (lf 8601227433662506) (lf 32408720081) (lf 32408720081))) (node (node (lf 7047339141565572) (lf 22590070824) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 15717386773) (lf 25817053236) (lf 15717386773) (lf 15717386773)) (node (lf 8670640303869078) (lf 22831715340) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 9024343486091480) (lf 8600957656027216) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 40185491) (lf 12392094263336) (lf 40185491) (lf 40185491)) (node (lf 31285) (lf 28362950668) (lf 31285) (lf 31285)) (node (lf 30722629) (lf 8596414117465108) (lf 30722629) (lf 30722629)) (lf 205077)) (node (node (lf 24607805063) (lf 17483241159764) (lf 24607805063) (lf 24607805063)) (node (lf 14112033289) (lf 15971282112550) (lf 14112033289) (lf 14112033289)) (node (lf 62772907) (lf 16239836557348) (lf 62772907) (lf 62772907)) (lf 213369))) (node (node (node (lf 99987) (lf 16518892544046) (lf 99987) (lf 99987)) (node (lf 23533014671) (lf 13217537481768) (lf 23533014671) (lf 23533014671)) (node (lf 32401365705) (lf 9018624975064072) (lf 32401365705) (lf 32401365705)) (node (lf 16808995413) (lf 8319478650687538) (lf 16808995413) (lf 16808995413))) (node (node (lf 18560436671494) (lf 17065016619048) (lf 18560436671494) (lf 18560436671494)) (node (lf 16791892478100) (lf 17066890424374) (lf 16791892478100) (lf 16791892478100)) (node (lf 63051) (lf 17616110380044) (lf 63051) (lf 63051)) (lf 13378874296035436)) (node (node (lf 29031214216) (lf 17478140886062) (lf 29031214216) (lf 29031214216)) (node (lf 34276212399) (lf 34418262028) (lf 34276212399) (lf 34276212399)) (node (lf 64869095) (lf 8597238751192084) (lf 64869095) (lf 64869095)) (lf 214325)) (node (node (lf 27546151) (lf 17065020289064) (lf 27546151) (lf 27546151)) (node (lf 8177644761352328) (lf 14525357653042) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32274499788) (lf 8600951750447140) (lf 32274499788) (lf 32274499788)) (lf 217471))) (node (node (node (lf 69127) (lf 33337213048) (lf 69127) (lf 69127)) (node (lf 57897) (lf 17480560999464) (lf 57897) (lf 57897)) (node (lf 11970669802988612) (lf 8386818101245960) (lf 11970669802988612) (lf 11970669802988612)) (node (lf 17075373451444) (lf 16795500060728) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 7259959083474570) (lf 27699257422) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 8668436843023510) (lf 27699247182) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 58043085) (lf 17618526308364) (lf 58043085) (lf 58043085)) (lf 9024755801373886)) (node (node (lf 15281266963598) (lf 16517141946422) (lf 15281266963598) (lf 15281266963598)) (node (lf 34410429628) (lf 16247765915668) (lf 34410429628) (lf 34410429628)) (node (lf 6489131342348980264) (lf 9023436949084180) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 218445)) (node (node (lf 31317118601) (lf 14042973902900) (lf 31317118601) (lf 31317118601)) (node (lf 28105348805) (lf 15971287879740) (lf 28105348805) (lf 28105348805)) (node (lf 34288293551) (lf 9020140830095398) (lf 34288293551) (lf 34288293551)) (lf 27431612492))) (node (node (node (lf 18151616025094) (lf 33337178232) (lf 18151616025094) (lf 18151616025094)) (node (lf 7664330261) (lf 8953345766645800) (lf 7664330261) (lf 7664330261)) (node (lf 45591) (lf 16787446966284) (lf 45591) (lf 45591)) (node (lf 17345866345) (lf 8319479992864828) (lf 17345866345) (lf 17345866345))) (node (node (lf 22309397) (lf 17488070900856) (lf 22309397) (lf 22309397)) (node (lf 65895091) (lf 17483234342996) (lf 65895091) (lf 65895091)) (node (lf 120551) (lf 6626363338413070) (lf 120551) (lf 120551)) (lf 34559353537)) (node (node (lf 15692244011682) (lf 26883455048) (lf 15692244011682) (lf 15692244011682)) (node (lf 28642216581) (lf 15971281588260) (lf 28642216581) (lf 28642216581)) (node (lf 33481396905) (lf 8596691142857764) (lf 33481396905) (lf 33481396905)) (lf 217441)) (node (node (lf 16012837) (lf 27430829132) (lf 16012837) (lf 16012837)) (node (lf 11757088458443790) (lf 16248990390376) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 33874543) (lf 16790399774762) (lf 33874543) (lf 33874543)) (lf 26219723828)))) (node (node (node (node (lf 71301) (lf 13770111881256) (lf 71301) (lf 71301)) (node (lf 29122091) (lf 17482437426254) (lf 29122091) (lf 29122091)) (node (lf 21274185) (lf 7328538151626760) (lf 21274185) (lf 21274185)) (node (lf 17624595028200) (lf 9023989657692202) (lf 17624595028200) (lf 17624595028200))) (node (node (lf 7048439728771716) (lf 50412688) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 25414690453) (lf 8458842018981940) (lf 25414690453) (lf 25414690453)) (node (lf 31765077) (lf 15965762901004) (lf 31765077) (lf 31765077)) (node (lf 17625670865112) (lf 8390129521055848) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 41758355) (lf 16515262898216) (lf 41758355) (lf 41758355)) (node (lf 50690741) (lf 29975139340) (lf 50690741) (lf 50690741)) (node (lf 61196965) (lf 6626364143719444) (lf 61196965) (lf 61196965)) (lf 204071)) (node (node (lf 6415535501558918) (lf 33325906040) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 27030030985) (lf 16795915839526) (lf 27030030985) (lf 27030030985)) (node (lf 121453) (lf 6909078220601380) (lf 121453) (lf 121453)) (lf 199555))) (node (node (node (lf 9703941) (lf 14044993460278) (lf 9703941) (lf 9703941)) (node (lf 32123999887) (lf 13218342791208) (lf 32123999887) (lf 32123999887)) (node (lf 16520780028104) (lf 6908387267732488) (lf 16520780028104) (lf 16520780028104)) (node (lf 33484564181) (lf 8390122273298482) (lf 33484564181) (lf 33484564181))) (node (node (lf 27821153931) (lf 17065821925422) (lf 27821153931) (lf 27821153931)) (node (lf 7664854567) (lf 16519568351304) (lf 7664854567) (lf 7664854567)) (node (lf 113355) (lf 32779563020) (lf 113355) (lf 113355)) (lf 130687)) (node (node (lf 81563) (lf 14042972330036) (lf 81563) (lf 81563)) (node (lf 66944695) (lf 14525079779342) (lf 66944695) (lf 66944695)) (node (lf 62770887) (lf 16237689073684) (lf 62770887) (lf 62770887)) (lf 202041)) (node (node (lf 14963237) (lf 12530340097070) (lf 14963237) (lf 14963237)) (node (lf 20748875) (lf 17622163324978) (lf 20748875) (lf 20748875)) (node (lf 15195741743) (lf 8601364067310628) (lf 15195741743) (lf 15195741743)) (lf 50415248))) (node (node (node (lf 37556871) (lf 34142519422) (lf 37556871) (lf 37556871)) (node (lf 5516420680164066322) (lf 7262021992618024) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 32940337861) (lf 8601222870259720) (lf 32940337861) (lf 32940337861)) (node (lf 33353271) (lf 16799258171448) (lf 33353271) (lf 33353271))) (node (node (lf 38083720) (lf 50405500) (lf 38083720) (lf 38083720)) (node (lf 16255314473) (lf 28504553556) (lf 16255314473) (lf 16255314473)) (node (lf 114335) (lf 16248963387404) (lf 114335) (lf 114335)) (lf 17347443313)) (node (node (lf 22051) (lf 26893955144) (lf 22051) (lf 22051)) (node (lf 101059) (lf 14522669618212) (lf 101059) (lf 101059)) (node (lf 32407670473) (lf 6626091413294116) (lf 32407670473) (lf 32407670473)) (lf 216399)) (node (node (lf 15965644998792) (lf 17066630901812) (lf 15965644998792) (lf 15965644998792)) (node (lf 31864494789) (lf 16385215355964) (lf 31864494789) (lf 31864494789)) (node (lf 34288279215) (lf 8319477040074790) (lf 34288279215) (lf 34288279215)) (lf 32255062128))) (node (node (node (lf 27015844487) (lf 23393804334) (lf 27015844487) (lf 27015844487)) (node (lf 15719492147) (lf 13218344364078) (lf 15719492147) (lf 15719492147)) (node (lf 114393) (lf 12254091692044) (lf 114393) (lf 114393)) (node (lf 6777925770117435480) (lf 8601229849581628) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 28635900563) (lf 24200687668) (lf 28635900563) (lf 28635900563)) (node (lf 50161307) (lf 17488066181240) (lf 50161307) (lf 50161307)) (node (lf 124651) (lf 8316450161850382) (lf 124651) (lf 124651)) (lf 34559090880)) (node (node (lf 85543) (lf 16520094736460) (lf 85543) (lf 85543)) (node (lf 8036632797480068) (lf 16383598451748) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 8741766846058664) (lf 6697284791723044) (lf 8741766846058664) (lf 8741766846058664)) (lf 199017)) (node (node (lf 28604971) (lf 33336409208) (lf 28604971) (lf 28604971)) (node (lf 28105873039) (lf 16386966215788) (lf 28105873039) (lf 28105873039)) (node (lf 29678161) (lf 8175716430542890) (lf 29678161) (lf 29678161)) (lf 51216542)))) (node (node (node (node (lf 71303) (lf 17477338463272) (lf 71303) (lf 71303)) (node (lf 16539151) (lf 17483242732628) (lf 16539151) (lf 16539151)) (node (lf 29663817) (lf 6625950216243208) (lf 29663817) (lf 29663817)) (node (lf 17624594501840) (lf 16241715605554) (lf 17624594501840) (lf 17624594501840))) (node (node (lf 40705675) (lf 28495650900) (lf 40705675) (lf 40705675)) (node (lf 32930883221) (lf 17066621988916) (lf 32930883221) (lf 32930883221)) (node (lf 56994505) (lf 17615036634124) (lf 56994505) (lf 56994505)) (node (lf 66975467) (lf 9023998784497774) (lf 66975467) (lf 66975467))) (node (node (lf 48049799) (lf 12392899569710) (lf 48049799) (lf 48049799)) (node (lf 42697780270) (lf 28369254412) (lf 42697780270) (lf 42697780270)) (node (lf 64342725) (lf 8596688995374100) (lf 64342725) (lf 64342725)) (lf 219437)) (node (node (lf 8104935922943110) (lf 12392095836200) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 28104297097) (lf 14525087119402) (lf 28104297097) (lf 28104297097)) (node (lf 32823885) (lf 8386821859342372) (lf 32823885) (lf 32823885)) (lf 213919))) (node (node (node (lf 18094597) (lf 26893960776) (lf 18094597) (lf 18094597)) (node (lf 32128196239) (lf 7190141419416616) (lf 32128196239) (lf 32128196239)) (node (lf 16520779501712) (lf 8386130906473480) (lf 16520779501712) (lf 16520779501712)) (node (lf 33484556981) (lf 15968178829368) (lf 33484556981) (lf 33484556981))) (node (node (lf 23529857679) (lf 14042970232884) (lf 23529857679) (lf 23529857679)) (node (lf 5588619561984085014) (lf 14595959859276) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 114331) (lf 15968178829324) (lf 114331) (lf 114331)) (lf 13449243308645438)) (node (node (lf 31253) (lf 17066629328948) (lf 31253) (lf 31253)) (node (lf 34275684015) (lf 14522128550932) (lf 34275684015) (lf 34275684015)) (node (lf 8671741968485542) (lf 8316588406111252) (lf 8671741968485542) (lf 8671741968485542)) (lf 222127)) (node (node (lf 14107824677) (lf 14591924414510) (lf 14107824677) (lf 14107824677)) (node (lf 54367883) (lf 31193878584) (lf 54367883) (lf 54367883)) (node (lf 34288819947) (lf 12941557526566) (lf 34288819947) (lf 34288819947)) (lf 26218147886))) (node (node (node (lf 39657095) (lf 26894727240) (lf 39657095) (lf 39657095)) (node (lf 63793843) (lf 7473265665678376) (lf 63793843) (lf 63793843)) (node (lf 32939281045) (lf 11289867855884) (lf 32939281045) (lf 32939281045)) (node (lf 65400503) (lf 9020281221839932) (lf 65400503) (lf 65400503))) (node (node (lf 54600328) (lf 26881357896) (lf 54600328) (lf 54600328)) (node (lf 21456597838888) (lf 17487009741936) (lf 21456597838888) (lf 21456597838888)) (node (lf 52837) (lf 17623895037964) (lf 52837) (lf 52837)) (lf 33881713)) (node (node (lf 87715) (lf 32262664304) (lf 87715) (lf 87715)) (node (lf 11428729413) (lf 28362960932) (lf 11428729413) (lf 11428729413)) (node (lf 31333388969) (lf 8385310030842916) (lf 31333388969) (lf 31333388969)) (lf 214357)) (node (node (lf 45962891) (lf 13768364429366) (lf 45962891) (lf 45962891)) (node (lf 15146256012484) (lf 17622165946428) (lf 15146256012484) (lf 15146256012484)) (node (lf 8953355324464302) (lf 12254898578474) (lf 8953355324464302) (lf 8953355324464302)) (lf 51196028))) (node (node (node (lf 22720877189) (lf 26883465288) (lf 22720877189) (lf 22720877189)) (node (lf 8202250789) (lf 14182027664430) (lf 8202250789) (lf 8202250789)) (node (lf 108231) (lf 15964957591564) (lf 108231) (lf 108231)) (node (lf 6777925769845846072) (lf 8388199738548286) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 28635900549) (lf 27421913164) (lf 28635900549) (lf 28635900549)) (node (lf 65889963) (lf 14522662278152) (lf 65889963) (lf 65889963)) (node (lf 124579) (lf 5992633124538388) (lf 124579) (lf 124579)) (lf 198921)) (node (node (lf 5299825134215644166) (lf 14596217808974) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 52792967) (lf 14522670142502) (lf 52792967) (lf 52792967)) (node (lf 29153899) (lf 8315765919867940) (lf 29153899) (lf 29153899)) (lf 209257)) (node (node (lf 55845) (lf 16519559438408) (lf 55845) (lf 55845)) (node (lf 32132404935) (lf 17623916806252) (lf 32132404935) (lf 32132404935)) (node (lf 6633810031209926736) (lf 9020141366966314) (lf 6633810031209926736) (lf 6633810031209926736)) (lf 28505357396)))) (node (node (node (node (lf 75403) (lf 25815500334) (lf 75403) (lf 75403)) (node (lf 14910510631) (lf 33327478904) (lf 14910510631) (lf 14910510631)) (node (lf 28105874065) (lf 9018487536109576) (lf 28105874065) (lf 28105874065)) (node (lf 64349875) (lf 8597929972496434) (lf 64349875) (lf 64349875))) (node (node (lf 53302923) (lf 34132795518) (lf 53302923) (lf 53302923)) (node (lf 32930876053) (lf 16518491988022) (lf 32930876053) (lf 32930876053)) (node (lf 56988313) (lf 14317562913804) (lf 56988313) (lf 56988313)) (lf 17346914925)) (node (node (lf 20574709896) (lf 14591922841646) (lf 20574709896) (lf 20574709896)) (node (lf 66945727) (lf 31730751500) (lf 66945727) (lf 66945727)) (node (lf 29151847) (lf 6908388878345236) (lf 29151847) (lf 29151847)) (lf 197939)) (node (node (lf 5513169417) (lf 14041363290152) (lf 5513169417) (lf 5513169417)) (node (lf 31327621769) (lf 16246161070122) (lf 31327621769) (lf 31327621769)) (node (lf 32274502884) (lf 8598477849266212) (lf 32274502884) (lf 32274502884)) (lf 210303))) (node (node (node (lf 43330181) (lf 27700068430) (lf 43330181) (lf 43330181)) (node (lf 16380782793870) (lf 14594342955048) (lf 16380782793870) (lf 16380782793870)) (node (lf 124627) (lf 6909074462504968) (lf 124627) (lf 124627)) (node (lf 17075377129652) (lf 16243326221368) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 27824823943) (lf 14043238668342) (lf 27824823943) (lf 27824823943)) (node (lf 16930540709030) (lf 17482177903692) (lf 16930540709030) (lf 16930540709030)) (node (lf 128715) (lf 17617452562444) (lf 128715) (lf 128715)) (lf 34290392767)) (node (node (lf 21381328527) (lf 13768362856502) (lf 21381328527) (lf 21381328527)) (node (lf 34544647869) (lf 15350788818964) (lf 34544647869) (lf 34544647869)) (node (lf 15194165801) (lf 8319474624155668) (lf 15194165801) (lf 15194165801)) (lf 209221)) (node (node (lf 27546121) (lf 17478142458926) (lf 27546121) (lf 27546121)) (node (lf 10891856397) (lf 32804497464) (lf 10891856397) (lf 10891856397)) (node (lf 32409243311) (lf 17614499770406) (lf 32409243311) (lf 32409243311)) (lf 26220245046))) (node (node (node (lf 52252295) (lf 17482178690124) (lf 52252295) (lf 52252295)) (node (lf 8527149196461202) (lf 8740315387177000) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 8599858840176788) (lf 12939141589004) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 66973367) (lf 9020693538703420) (lf 66973367) (lf 66973367))) (node (node (lf 40708755) (lf 17074680295536) (lf 40708755) (lf 40708755)) (node (lf 50166427) (lf 8742245438120020) (lf 50166427) (lf 50166427)) (node (lf 120549) (lf 6274107298039822) (lf 120549) (lf 120549)) (lf 33878641)) (node (node (lf 24337795717) (lf 14183095639112) (lf 24337795717) (lf 24337795717)) (node (lf 30789702341) (lf 14525353983012) (lf 30789702341) (lf 30789702341)) (node (lf 31332864681) (lf 11704337454116) (lf 31332864681) (lf 31332864681)) (lf 207763)) (node (node (lf 22053) (lf 17066899337270) (lf 22053) (lf 22053)) (node (lf 16247379040964) (lf 17620555857982) (lf 16247379040964) (lf 16247379040964)) (node (lf 15195757161) (lf 8315766725174314) (lf 15195757161) (lf 15195757161)) (lf 26216578088))) (node (node (node (lf 27017945737) (lf 32252174448) (lf 27017945737) (lf 27017945737)) (node (lf 15718443557) (lf 25815480366) (lf 15718443557) (lf 15718443557)) (node (lf 114327) (lf 12941557517324) (lf 114327) (lf 114327)) (node (lf 34559355625) (lf 8599306777960516) (lf 34559355625) (lf 34559355625))) (node (node (lf 7471476828873860) (lf 33327493240) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 17205419922586) (lf 15349711927304) (lf 17205419922586) (lf 17205419922586)) (node (lf 28627557) (lf 7329639273875476) (lf 28627557) (lf 28627557)) (lf 197903)) (node (node (lf 31050257063) (lf 17482435853390) (lf 31050257063) (lf 31050257063)) (node (lf 8106588688450694) (lf 14525086070822) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62248651) (lf 12941289091108) (lf 62248651) (lf 62248651)) (lf 211313)) (node (node (lf 16009741) (lf 14595950946380) (lf 16009741) (lf 16009741)) (node (lf 7825252091006094) (lf 10188741416968) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34557255401) (lf 9020691122784298) (lf 34557255401) (lf 34557255401)) (lf 33337195640))))) (node (node (node (node (node (lf 9735) (lf 12392097146920) (lf 9735) (lf 9735)) (node (lf 12342823) (lf 14596219381838) (lf 12342823) (lf 12342823)) (node (lf 10892384841) (lf 16236078438408) (lf 10892384841) (lf 10892384841)) (node (lf 34557254353) (lf 9023439901874218) (lf 34557254353) (lf 34557254353))) (node (node (lf 7048438653193348) (lf 23395377198) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 5552520258378024980) (lf 17480564145204) (lf 5552520258378024980) (lf 5552520258378024980)) (node (lf 111193) (lf 12942094390284) (lf 111193) (lf 111193)) (node (lf 17625670871272) (lf 8390126299830352) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 41759383) (lf 12529533217832) (lf 41759383) (lf 41759383)) (node (lf 32799285) (lf 29973563404) (lf 32799285) (lf 32799285)) (node (lf 62247653) (lf 9018626585676820) (lf 62247653) (lf 62247653)) (lf 220445)) (node (node (lf 31052357287) (lf 17074682392688) (lf 31052357287) (lf 31052357287)) (node (lf 14114132489) (lf 15972892725286) (lf 14114132489) (lf 14114132489)) (node (lf 65918635) (lf 16377276035108) (lf 65918635) (lf 65918635)) (lf 214393))) (node (node (node (lf 6836920372497540) (lf 12531146714164) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 32123999911) (lf 7259960408300584) (lf 32123999911) (lf 32123999911)) (node (lf 28105347729) (lf 6274518809596936) (lf 28105347729) (lf 28105347729)) (node (lf 16808995381) (lf 8389847395389490) (lf 16808995381) (lf 16808995381))) (node (node (lf 18564739767818) (lf 22586390568) (lf 18564739767818) (lf 18564739767818)) (node (lf 16792832788628) (lf 14045667170376) (lf 16792832788628) (lf 16792832788628)) (node (lf 63003) (lf 25248690188) (lf 63003) (lf 63003)) (lf 13378874296035388)) (node (node (lf 29031213192) (lf 12531143830580) (lf 29031213192) (lf 29031213192)) (node (lf 34276212383) (lf 14521858541582) (lf 34276212383) (lf 34276212383)) (node (lf 61198023) (lf 9019451219403796) (lf 61198023) (lf 61198023)) (lf 220469)) (node (node (lf 7661178377) (lf 22590060584) (lf 7661178377) (lf 7661178377)) (node (lf 8177645701663880) (lf 16246163167282) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 122479) (lf 9023164218658852) (lf 122479) (lf 122479)) (lf 219519))) (node (node (node (lf 3936775) (lf 50415228) (lf 3936775) (lf 3936775)) (node (lf 40831573032) (lf 7191378370007080) (lf 40831573032) (lf 40831573032)) (node (lf 11968745254193172) (lf 9020136803563528) (lf 11968745254193172) (lf 11968745254193172)) (node (lf 126583) (lf 16248963387448) (lf 126583) (lf 126583))) (node (node (lf 7259959083474566) (lf 28504563796) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 7664855593) (lf 17482446339150) (lf 7664855593) (lf 7664855593)) (node (lf 58042572) (lf 16245742149644) (lf 58042572) (lf 58042572)) (lf 8989227831901374)) (node (node (lf 15281266961550) (lf 17066897764406) (lf 15281266961550) (lf 15281266961550)) (node (lf 67207870) (lf 16795911120916) (lf 67207870) (lf 67207870)) (node (lf 6489413298765205544) (lf 5992772710976548) (lf 6489413298765205544) (lf 6489413298765205544)) (lf 210255)) (node (node (lf 31317117577) (lf 14180412857396) (lf 31317117577) (lf 31317117577)) (node (lf 31864494795) (lf 16246165788732) (lf 31864494795) (lf 31864494795)) (node (lf 34288291535) (lf 8386959566732326) (lf 34288291535) (lf 34288291535)) (lf 27700047950))) (node (node (node (lf 18151616025092) (lf 17488084270200) (lf 18151616025092) (lf 18151616025092)) (node (lf 15718443571) (lf 17065011376168) (lf 15718443571) (lf 15718443571)) (node (lf 60999) (lf 17612083832844) (lf 60999) (lf 60999)) (node (lf 17345866297) (lf 8389848737566780) (lf 17345866297) (lf 17345866297))) (node (node (lf 9716666117399556) (lf 34129116284) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 49632923) (lf 17074675052656) (lf 49632923) (lf 49632923)) (node (lf 124647) (lf 8315762967077902) (lf 124647) (lf 124647)) (lf 34560667888)) (node (node (lf 15690632610948) (lf 17481630547016) (lf 15690632610948) (lf 15690632610948)) (node (lf 7473132551373956) (lf 15972892200996) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 8742248285587656) (lf 9018903611069476) (lf 8742248285587656) (lf 8742248285587656)) (lf 218465)) (node (node (lf 11291149) (lf 27699264590) (lf 11291149) (lf 11291149)) (node (lf 11759150178276366) (lf 16798746208360) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 29679185) (lf 17615036641322) (lf 29679185) (lf 29679185)) (lf 24470436918)))) (node (node (node (node (lf 75397) (lf 16518890971176) (lf 75397) (lf 75397)) (node (lf 16539175) (lf 16521170051156) (lf 16539175) (lf 16539175)) (node (lf 29663823) (lf 8313700577454088) (lf 29663823) (lf 29663823)) (node (lf 16593399697616) (lf 12943168139314) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 71179) (lf 26885038152) (lf 71179) (lf 71179)) (node (lf 32932981427) (lf 8742241143152692) (lf 32932981427) (lf 32932981427)) (node (lf 45641) (lf 16240641856524) (lf 45641) (lf 45641)) (node (lf 17625670340824) (lf 8601235755161704) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 48049811) (lf 17065018716200) (lf 48049811) (lf 48049811)) (node (lf 50428596) (lf 28366627852) (lf 50428596) (lf 50428596)) (node (lf 64346853) (lf 6907839122527252) (lf 64346853) (lf 64346853)) (lf 207143)) (node (node (lf 8104935923207842) (lf 17488072998008) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 31327621831) (lf 17620549566502) (lf 31327621831) (lf 31327621831)) (node (lf 16806894157) (lf 7331290688813092) (lf 16806894157) (lf 16806894157)) (lf 201607))) (node (node (node (lf 18092549) (lf 17066900647990) (lf 18092549) (lf 18092549)) (node (lf 25681546895) (lf 12392086923304) (lf 25681546895) (lf 25681546895)) (node (lf 14390073069712) (lf 7330599735944200) (lf 14390073069712) (lf 14390073069712)) (node (lf 33484564149) (lf 8601228507404338) (lf 33484564149) (lf 33484564149))) (node (node (lf 21378702983) (lf 23391696942) (lf 21378702983) (lf 21378702983)) (node (lf 15986880051) (lf 17069324169288) (lf 15986880051) (lf 15986880051)) (node (lf 128733) (lf 34393321484) (lf 128733) (lf 128733)) (lf 17347436095)) (node (node (lf 79507) (lf 14180411284532) (lf 79507) (lf 79507)) (node (lf 50159263) (lf 14525348215822) (lf 50159263) (lf 50159263)) (node (lf 62770855) (lf 16787446984724) (lf 62770855) (lf 62770855)) (lf 203071)) (node (node (lf 10766857) (lf 25815497774) (lf 10766857) (lf 10766857)) (node (lf 54368971) (lf 28369254456) (lf 54368971) (lf 54368971)) (node (lf 17074804303) (lf 9023988852385828) (lf 17074804303) (lf 17074804303)) (lf 51216528))) (node (node (node (lf 39654023) (lf 14045667956808) (lf 39654023) (lf 39654023)) (node (lf 10774259140674578) (lf 7473128226723880) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 32940337813) (lf 9023435338471432) (lf 32940337813) (lf 32940337813)) (node (lf 65400563) (lf 17623895038008) (lf 65400563) (lf 65400563))) (node (node (lf 27955371144) (lf 34141708414) (lf 27955371144) (lf 27955371144)) (node (lf 21448141334568) (lf 17483251645524) (lf 21448141334568) (lf 21448141334568)) (node (lf 45649) (lf 17623358165004) (lf 45649) (lf 45649)) (lf 33881725)) (node (node (lf 26147) (lf 27430826060) (lf 26147) (lf 26147)) (node (lf 102083) (lf 15347303339044) (lf 102083) (lf 102083)) (node (lf 32407670441) (lf 7329778860313636) (lf 32407670441) (lf 32407670441)) (lf 218447)) (node (node (lf 31182900360) (lf 24200673332) (lf 31182900360) (lf 31182900360)) (node (lf 31867642573) (lf 16795921606716) (lf 31867642573) (lf 31867642573)) (node (lf 8953355324476622) (lf 8601226896791590) (lf 8953355324476622) (lf 8953355324476622)) (lf 32263450736))) (node (node (node (lf 22722974343) (lf 24199110708) (lf 22722974343) (lf 22722974343)) (node (lf 7126927893) (lf 7190004785768494) (lf 7126927893) (lf 7126927893)) (node (lf 111303) (lf 22026405900) (lf 111303) (lf 111303)) (node (lf 6777925770117435448) (lf 9023442317793340) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 24333593221) (lf 24469123126) (lf 24333593221) (lf 24333593221)) (node (lf 50157211) (lf 15344343197704) (lf 50157211) (lf 50157211)) (node (lf 120515) (lf 8386818906552334) (lf 120515) (lf 120515)) (lf 205711)) (node (node (lf 7394316839) (lf 17069850554444) (lf 7394316839) (lf 7394316839)) (node (lf 20746823) (lf 16795915315236) (lf 20746823) (lf 20746823)) (node (lf 8742248285573288) (lf 6908391025828900) (lf 8742248285573288) (lf 8742248285573288)) (lf 201065)) (node (node (lf 28595725) (lf 50412668) (lf 28595725) (lf 28595725)) (node (lf 32132931271) (lf 16386969361516) (lf 32132931271) (lf 32132931271)) (node (lf 33874537) (lf 8316453919946794) (lf 33874537) (lf 33874537)) (lf 26894744648)))) (node (node (node (node (lf 75399) (lf 12530341407790) (lf 75399) (lf 75399)) (node (lf 29130287) (lf 17074683965552) (lf 29130287) (lf 29130287)) (node (lf 11829656495364168) (lf 7329637663262728) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 30729779) (lf 16791473516594) (lf 30729779) (lf 30729779))) (node (node (lf 44899979) (lf 32253747312) (lf 44899979) (lf 44899979)) (node (lf 25414683285) (lf 8953897133076532) (lf 25414683285) (lf 25414683285)) (node (lf 65385173) (lf 23905461260) (lf 65385173) (lf 65385173)) (lf 130811)) (node (node (lf 6414433838244998) (lf 12530338524206) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 50691767) (lf 29979867148) (lf 50691767) (lf 50691767)) (node (lf 64342693) (lf 9018901463585812) (lf 64342693) (lf 64342693)) (lf 198961)) (node (node (lf 86569) (lf 12529534790696) (lf 86569) (lf 86569)) (node (lf 31329718981) (lf 15349720840234) (lf 31329718981) (lf 31329718981)) (node (lf 32408721101) (lf 8597928093448228) (lf 32408721101) (lf 32408721101)) (lf 215421))) (node (node (node (lf 39129733) (lf 26894762056) (lf 39129733) (lf 39129733)) (node (lf 13080233331854) (lf 8738253802859560) (lf 13080233331854) (lf 13080233331854)) (node (lf 43603) (lf 12937530994696) (lf 43603) (lf 43603)) (node (lf 33484548789) (lf 16243057784888) (lf 33484548789) (lf 33484548789))) (node (node (lf 27824824975) (lf 17066627231796) (lf 27824824975) (lf 27824824975)) (node (lf 25683644055) (lf 16520105222220) (lf 25683644055) (lf 25683644055)) (node (lf 108235) (lf 16243057784844) (lf 108235) (lf 108235)) (lf 13449243307596862)) (node (node (lf 31245) (lf 24199100468) (lf 31245) (lf 31245)) (node (lf 34275683999) (lf 14522665423892) (lf 34275683999) (lf 34275683999)) (node (lf 119401) (lf 8598063384919060) (lf 119401) (lf 119401)) (lf 200005)) (node (node (lf 14103628297) (lf 16516069777454) (lf 14103628297) (lf 14103628297)) (node (lf 8247326714725514) (lf 31197024312) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 32409245359) (lf 14315952304166) (lf 32409245359) (lf 32409245359)) (lf 24201998388))) (node (node (node (lf 43851399) (lf 14183643782220) (lf 43851399) (lf 43851399)) (node (lf 32662447763) (lf 8458428091505704) (lf 32662447763) (lf 32662447763)) (node (lf 8600134121530564) (lf 11702186289164) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 66973427) (lf 7331843665856572) (lf 66973427) (lf 66973427))) (node (node (lf 75283) (lf 16520092639308) (lf 75283) (lf 75283)) (node (lf 21456597837864) (lf 33336391800) (lf 21456597837864) (lf 21456597837864)) (node (lf 58983) (lf 17624163474444) (lf 58983) (lf 58983)) (lf 17346916977)) (node (node (lf 91811) (lf 33336406136) (lf 91811) (lf 91811)) (node (lf 5840188786643076100) (lf 29973573668) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 33483510501) (lf 8596416264948772) (lf 33483510501) (lf 33483510501)) (lf 218453)) (node (node (lf 61693611) (lf 14043242338358) (lf 61693611) (lf 61693611)) (node (lf 16245767640260) (lf 15971288404030) (lf 16245767640260) (lf 16245767640260)) (node (lf 8953355323415726) (lf 6908391831135274) (lf 8953355323415726) (lf 8953355323415726)) (lf 34134110334))) (node (node (node (lf 27015844485) (lf 27420336204) (lf 27015844485) (lf 27015844485)) (node (lf 8202250773) (lf 14594344527918) (lf 8202250773) (lf 8202250773)) (node (lf 126675) (lf 16239836547084) (lf 126675) (lf 126675)) (node (lf 34559356661) (lf 8601230118017086) (lf 34559356661) (lf 34559356661))) (node (node (lf 12389946041476) (lf 27690348622) (lf 12389946041476) (lf 12389946041476)) (node (lf 13081980261530) (lf 28355620872) (lf 13081980261530) (lf 13081980261530)) (node (lf 100003) (lf 6274108103346196) (lf 100003) (lf 100003)) (lf 201993)) (node (node (lf 5299825683971458054) (lf 16520363171918) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 60661447) (lf 14523743888422) (lf 60661447) (lf 60661447)) (node (lf 29152811) (lf 8386134664569892) (lf 29152811) (lf 29152811)) (lf 197999)) (node (node (lf 31245) (lf 17069315256392) (lf 31245) (lf 31245)) (node (lf 32132404879) (lf 17623919951980) (lf 32132404879) (lf 32132404879)) (node (lf 32409246441) (lf 8316591358901290) (lf 32409246441) (lf 32409246441)) (lf 32255065200)))) (node (node (node (node (lf 83595) (lf 26222877742) (lf 83595) (lf 83595)) (node (lf 8468057615) (lf 17488074570872) (lf 8468057615) (lf 8468057615)) (node (lf 32401366729) (lf 11425701448712) (lf 32401366729) (lf 32401366729)) (node (lf 65922739) (lf 8316592432643122) (lf 65922739) (lf 65922739))) (node (node (lf 13904191757451) (lf 11979775302696) (lf 13904191757451) (lf 13904191757451)) (node (lf 12943601780884) (lf 17068247806006) (lf 12943601780884) (lf 12943601780884)) (node (lf 65385113) (lf 15966836646924) (lf 65385113) (lf 65385113)) (lf 17346914877)) (node (node (lf 14863981684872) (lf 16516068204590) (lf 14863981684872) (lf 14863981684872)) (node (lf 25954184879) (lf 32002333708) (lf 25954184879) (lf 25954184879)) (node (lf 27577895) (lf 7330601346556948) (lf 27577895) (lf 27577895)) (lf 199987)) (node (node (lf 14103629349) (lf 14178802244648) (lf 14103629349) (lf 14103629349)) (node (lf 8177645701663940) (lf 16795916888106) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16524545476812) (lf 8599302482993188) (lf 16524545476812) (lf 16524545476812)) (lf 211867))) (node (node (node (lf 51718789) (lf 28505374804) (lf 51718789) (lf 51718789)) (node (lf 24105) (lf 16518488317992) (lf 24105) (lf 24105)) (node (lf 108179) (lf 7331286930716680) (lf 108179) (lf 108179)) (node (lf 17075377121460) (lf 16244131530808) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 27829026447) (lf 17066895667254) (lf 27829026447) (lf 27829026447)) (node (lf 16930540709014) (lf 14596228294734) (lf 16930540709014) (lf 16930540709014)) (node (lf 104091) (lf 14319173532684) (lf 104091) (lf 104091)) (lf 9024756340350174)) (node (node (lf 25677346447) (lf 14043240765494) (lf 25677346447) (lf 25677346447)) (node (lf 50691260) (lf 15352399437844) (lf 50691260) (lf 50691260)) (node (lf 16267907625) (lf 8389843368857620) (lf 16267907625) (lf 16267907625)) (lf 214345)) (node (node (lf 14107824649) (lf 12531145403444) (lf 14107824649) (lf 14107824649)) (node (lf 14651005453) (lf 34418262072) (lf 14651005453) (lf 14651005453)) (node (lf 34288819919) (lf 6697972254930982) (lf 34288819919) (lf 34288819919)) (lf 50415256))) (node (node (node (lf 70153) (lf 17074693664880) (lf 70153) (lf 70153)) (node (lf 92725) (lf 8951421621282856) (lf 92725) (lf 92725)) (node (lf 8600133718083732) (lf 13488899500044) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 64868023) (lf 8177093236006972) (lf 64868023) (lf 64868023))) (node (node (lf 47000211) (lf 32250067056) (lf 47000211) (lf 47000211)) (node (lf 65896125) (lf 16521161138260) (lf 65896125) (lf 65896125)) (node (lf 124645) (lf 6625951021549582) (lf 124645) (lf 124645)) (lf 34560930545)) (node (node (lf 30783394469) (lf 14595412502600) (lf 30783394469) (lf 30783394469)) (node (lf 30791799493) (lf 14526159292452) (lf 30791799493) (lf 30791799493)) (node (lf 33483510473) (lf 6626366291203108) (lf 33483510473) (lf 33483510473)) (lf 211297)) (node (node (lf 31275) (lf 24469108790) (lf 31275) (lf 31275)) (node (lf 106063) (lf 17622166470718) (lf 106063) (lf 106063)) (node (lf 29679213) (lf 8597241703982122) (lf 29679213) (lf 29679213)) (lf 23396695086))) (node (node (node (lf 27022140041) (lf 33325916280) (lf 27022140041) (lf 27022140041)) (node (lf 15718443541) (lf 17480562572334) (lf 15718443541) (lf 15718443541)) (node (lf 126663) (lf 15965226028044) (lf 126663) (lf 126663)) (node (lf 34559355609) (lf 8601230923323460) (lf 34559355609) (lf 34559355609))) (node (node (lf 14592727393412) (lf 41496700) (lf 14592727393412) (lf 14592727393412)) (node (lf 17205148865690) (lf 15971274248200) (lf 17205148865690) (lf 17205148865690)) (node (lf 30724709) (lf 8314801699702804) (lf 30724709) (lf 30724709)) (lf 204047)) (node (node (lf 24606232199) (lf 16521168478292) (lf 24606232199) (lf 24606232199)) (node (lf 102985) (lf 15349719791654) (lf 102985) (lf 102985)) (node (lf 62248619) (lf 13491047002148) (lf 62248619) (lf 62248619)) (lf 216433)) (node (node (lf 28592653) (lf 16520096309324) (lf 28592653) (lf 28592653)) (node (lf 8389164252632206) (lf 11288257239048) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32409244369) (lf 8317828309491754) (lf 32409244369) (lf 32409244369)) (lf 42810492))))) (node (node (node (node (node (lf 4650039322884967428) (lf 12529536101416) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 16539179) (lf 17070120562766) (lf 16539179) (lf 16539179)) (node (lf 21274189) (lf 6624438387743752) (lf 21274189) (lf 21274189)) (node (lf 34557252305) (lf 8601364872617002) (lf 34557252305) (lf 34557252305))) (node (node (lf 7048439726935172) (lf 24200683572) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 5552520258781464596) (lf 14042964990004) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 45653) (lf 13079533868044) (lf 45653) (lf 45653)) (node (lf 17625670871256) (lf 8601232533936208) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 40185479) (lf 25813921832) (lf 40185479) (lf 40185479)) (node (lf 32799285) (lf 28363475980) (lf 32799285) (lf 32799285)) (node (lf 64344805) (lf 6274520420209684) (lf 64344805) (lf 64344805)) (lf 197927)) (node (node (lf 31050256007) (lf 32252164208) (lf 31050256007) (lf 31050256007)) (node (lf 5912387943877872648) (lf 16246160021542) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 61707947) (lf 16789594468388) (lf 61707947) (lf 61707947)) (lf 215971))) (node (node (node (lf 68101) (lf 25817597494) (lf 68101) (lf 68101)) (node (lf 25681548943) (lf 8456229068233768) (lf 25681548943) (lf 25681548943)) (node (lf 32401365649) (lf 6626362533106696) (lf 32401365649) (lf 32401365649)) (node (lf 16271059509) (lf 8600953629495346) (lf 16271059509) (lf 16271059509))) (node (node (lf 21378702987) (lf 17477333482536) (lf 21378702987) (lf 21378702987)) (node (lf 93751) (lf 14183106124872) (lf 93751) (lf 93751)) (node (lf 114397) (lf 27938287628) (lf 114397) (lf 114397)) (lf 13378874296031292)) (node (node (lf 41760403) (lf 25817067572) (lf 41760403) (lf 41760403)) (node (lf 50163375) (lf 14522126978062) (lf 50163375) (lf 50163375)) (node (lf 61197991) (lf 12939141607444) (lf 61197991) (lf 61197991)) (lf 214327)) (node (node (lf 14107824679) (lf 17477337152552) (lf 14107824679) (lf 14107824679)) (node (lf 8177645701662856) (lf 16247773780018) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 17075330639) (lf 8601226628356132) (lf 17075330639) (lf 17075330639)) (lf 51196048))) (node (node (node (lf 10228231) (lf 51216508) (lf 10228231) (lf 10228231)) (node (lf 91699) (lf 7472853348814888) (lf 91699) (lf 91699)) (node (lf 11970669802988564) (lf 8598474091169800) (lf 11970669802988564) (lf 11970669802988564)) (node (lf 33354359) (lf 16386402865208) (lf 33354359) (lf 33354359))) (node (node (lf 7259959083209862) (lf 32262660208) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 16255315509) (lf 16521178964052) (lf 16255315509) (lf 16255315509)) (node (lf 114383) (lf 16795500060684) (lf 114383) (lf 114383)) (lf 131713)) (node (node (lf 7824008685366414) (lf 24467535926) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 67207868) (lf 14522132745252) (lf 67207868) (lf 67207868)) (node (lf 6489413298764681256) (lf 6274247689784356) (lf 6489413298764681256) (lf 6489413298764681256)) (lf 213327)) (node (node (lf 22726396040) (lf 14592729720884) (lf 22726396040) (lf 22726396040)) (node (lf 31863445189) (lf 16247776401468) (lf 31863445189) (lf 31863445189)) (node (lf 34288291503) (lf 9020278269049894) (lf 34288291503) (lf 34288291503)) (lf 28496965716))) (node (node (node (lf 20573393543) (lf 34142485628) (lf 20573393543) (lf 20573393543)) (node (lf 8201201189) (lf 8953895522463784) (lf 8201201189) (lf 8201201189)) (node (lf 12041175985327126) (lf 11429454825484) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 16271069753) (lf 9023167439884348) (lf 16271069753) (lf 16271069753))) (node (node (lf 24333593235) (lf 22590074920) (lf 24333593235) (lf 24333593235)) (node (lf 65895083) (lf 8953905186140272) (lf 65895083) (lf 65895083)) (node (lf 118467) (lf 6909075267811342) (lf 118467) (lf 118467)) (lf 34560667840)) (node (node (lf 8034428933981316) (lf 14183632510028) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 8036082504795268) (lf 16246159497252) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 8742248285587624) (lf 12254093272100) (lf 8742248285587624) (lf 8742248285587624)) (lf 220075)) (node (node (lf 28595749) (lf 28504570964) (lf 28595749) (lf 28595749)) (node (lf 11759150178274318) (lf 17623379935336) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 29678185) (lf 6909079025907754) (lf 29678185) (lf 29678185)) (lf 26220248118)))) (node (node (node (node (lf 83589) (lf 17065021599784) (lf 83589) (lf 83589)) (node (lf 12340751) (lf 17070925869140) (lf 12340751) (lf 12340751)) (node (lf 21273161) (lf 5851894024521736) (lf 21273161) (lf 21273161)) (node (lf 17624595028176) (lf 14317562916914) (lf 17624595028176) (lf 17624595028176))) (node (node (lf 3938827) (lf 27421909068) (lf 3938827) (lf 3938827)) (node (lf 24340417173) (lf 16516866170932) (lf 24340417173) (lf 24340417173)) (node (lf 62041) (lf 16378081334284) (lf 62041) (lf 62041)) (node (lf 33356411) (lf 9023448223373416) (lf 33356411) (lf 33356411))) (node (node (lf 41758343) (lf 22588487720) (lf 41758343) (lf 41758343)) (node (lf 97855) (lf 55341068) (lf 97855) (lf 97855)) (node (lf 62245573) (lf 8174476527162388) (lf 62245573) (lf 62245573)) (lf 208167)) (node (node (lf 8104385361822854) (lf 34131213436) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 31325523593) (lf 14523744937002) (lf 31325523593) (lf 31325523593)) (node (lf 32825965) (lf 8175715625236516) (lf 32825965) (lf 32825965)) (lf 211325))) (node (node (node (lf 5511685) (lf 24470419510) (lf 5511685) (lf 5511685)) (node (lf 32128196263) (lf 8949222598010920) (lf 32128196263) (lf 32128196263)) (node (lf 16520780028048) (lf 8175024672367624) (lf 16520780028048) (lf 16520780028048)) (node (lf 32947153589) (lf 9023440975616050) (lf 32947153589) (lf 32947153589))) (node (node (lf 23526186631) (lf 17478138788910) (lf 23526186631) (lf 23526186631)) (node (lf 8470687271) (lf 26893940808) (lf 8470687271) (lf 8470687271)) (node (lf 113307) (lf 13494268229644) (lf 113307) (lf 113307)) (lf 13449243308649582)) (node (node (lf 79499) (lf 14592728148020) (lf 79499) (lf 79499)) (node (lf 66944687) (lf 16246153730062) (lf 66944687) (lf 66944687)) (node (lf 64868007) (lf 17612083851284) (lf 64868007) (lf 64868007)) (lf 205119)) (node (node (lf 27546149) (lf 13767290687534) (lf 27546149) (lf 27546149)) (node (lf 61709003) (lf 28369779768) (lf 61709003) (lf 61709003)) (node (lf 17074789935) (lf 6626366559638566) (lf 17074789935) (lf 17074789935)) (lf 42810520))) (node (node (node (lf 43848327) (lf 14183106911304) (lf 43848327) (lf 43848327)) (node (lf 48065203) (lf 14041354377256) (lf 48065203) (lf 48065203)) (node (lf 29718055573) (lf 12938336279564) (lf 29718055573) (lf 29718055573)) (node (lf 66974455) (lf 17624968783928) (lf 66974455) (lf 66974455))) (node (node (lf 54600334) (lf 14045654587464) (lf 54600334) (lf 54600334)) (node (lf 10985778093516840) (lf 17074692878448) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 66129) (lf 16386939738124) (lf 66129) (lf 66129)) (lf 17347441265)) (node (node (lf 84643) (lf 27699261518) (lf 84643) (lf 84643)) (node (lf 104131) (lf 14523743364132) (lf 104131) (lf 104131)) (node (lf 33481412297) (lf 8174203796737060) (lf 33481412297) (lf 33481412297)) (lf 201041)) (node (node (lf 31182899336) (lf 17478947765300) (lf 31182899336) (lf 31182899336)) (node (lf 31867640517) (lf 16797532219452) (lf 31867640517) (lf 31867640517)) (node (lf 8953355324476590) (lf 9023439365003302) (lf 8953355324476590) (lf 8953355324476590)) (lf 33337192568))) (node (node (node (lf 27017941639) (lf 24467546166) (lf 27017941639) (lf 27017941639)) (node (lf 15717393957) (lf 13218612800558) (lf 15717393957) (lf 15717393957)) (node (lf 126681) (lf 12941289080844) (lf 126681) (lf 126681)) (node (lf 6777925770117427256) (lf 9023579756747836) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 28628560517) (lf 50412696) (lf 28628560517) (lf 28628560517)) (node (lf 65896107) (lf 14521856968712) (lf 65896107) (lf 65896107)) (node (lf 120483) (lf 9020137608869902) (lf 120483) (lf 120483)) (lf 206083)) (node (node (lf 5298136284355380230) (lf 27420325964) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 54366919) (lf 17620549042212) (lf 54366919) (lf 54366919)) (node (lf 8742248285049000) (lf 7330603494040612) (lf 8742248285049000) (lf 8742248285049000)) (lf 202089)) (node (node (lf 31269) (lf 34141715582) (lf 31269) (lf 31269)) (node (lf 28105870991) (lf 16799283079276) (lf 28105870991) (lf 28105870991)) (node (lf 29676113) (lf 8386822664648746) (lf 29676113) (lf 29676113)) (lf 27431615564)))) (node (node (node (node (lf 83591) (lf 12530316241966) (lf 83591) (lf 83591)) (node (lf 29122063) (lf 32253737072) (lf 29122063) (lf 29122063)) (node (lf 28105874121) (lf 8174062599686152) (lf 28105874121) (lf 28105874121)) (node (lf 64875251) (lf 17616110383154) (lf 64875251) (lf 64875251))) (node (node (lf 53288587) (lf 33327489144) (lf 53288587) (lf 53288587)) (node (lf 32932981413) (lf 17478939375668) (lf 32932981413) (lf 32932981413)) (node (lf 56994457) (lf 12943168136204) (lf 56994457) (lf 56994457)) (lf 128755)) (node (node (lf 20574972553) (lf 25815494702) (lf 20574972553) (lf 20574972553)) (node (lf 50691759) (lf 28371355660) (lf 50691759) (lf 50691759)) (node (lf 60132005) (lf 12251945788436) (lf 60132005) (lf 60132005)) (lf 203057)) (node (node (lf 10767909) (lf 25813924904) (lf 10767909) (lf 10767909)) (node (lf 31325522569) (lf 14526160865322) (lf 31325522569) (lf 31325522569)) (node (lf 32408718029) (lf 9020140561659940) (lf 32408718029) (lf 32408718029)) (lf 217469))) (node (node (node (lf 43324037) (lf 27431632972) (lf 43324037) (lf 43324037)) (node (lf 16380782793894) (lf 13769709228072) (lf 16380782793894) (lf 16380782793894)) (node (lf 109267) (lf 15961199505416) (lf 109267) (lf 109267)) (node (lf 32943483573) (lf 16792815695928) (lf 32943483573) (lf 32943483573))) (node (node (lf 27829019279) (lf 24197003316) (lf 27829019279) (lf 27829019279)) (node (lf 33201942183) (lf 17069861040204) (lf 33201942183) (lf 33201942183)) (node (lf 128723) (lf 16380497262604) (lf 128723) (lf 128723)) (lf 34560925375)) (node (node (lf 16001549) (lf 17478946192436) (lf 16001549) (lf 16001549)) (node (lf 34275679903) (lf 28358766612) (lf 34275679903) (lf 34275679903)) (node (lf 16270021193) (lf 8317000722974740) (lf 16270021193) (lf 16270021193)) (lf 204101)) (node (node (lf 14963209) (lf 17065825595438) (lf 14963209) (lf 14963209)) (node (lf 105037) (lf 31730751544) (lf 105037) (lf 105037)) (node (lf 34288819943) (lf 15965226037286) (lf 34288819943) (lf 34288819943)) (lf 26219720756))) (node (node (node (lf 52240007) (lf 16520106008652) (lf 52240007) (lf 52240007)) (node (lf 48064147) (lf 8951009304419368) (lf 48064147) (lf 48064147)) (node (lf 7755433910044820) (lf 12251944200204) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 64874167) (lf 8176268602279996) (lf 64874167) (lf 64874167))) (node (node (lf 13380115) (lf 17069848457292) (lf 13380115) (lf 13380115)) (node (lf 50166451) (lf 17488083483768) (lf 50166451) (lf 50166451)) (node (lf 6381115388755739682) (lf 17624968783884) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 33880697)) (node (node (lf 84517) (lf 50409596) (lf 84517) (lf 84517)) (node (lf 5840189336935760900) (lf 14525085546532) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 32407669417) (lf 9018628733160484) (lf 32407669417) (lf 32407669417)) (lf 221525)) (node (node (lf 61691531) (lf 14592998156342) (lf 61691531) (lf 61691531)) (node (lf 16247379040970) (lf 16246166313022) (lf 16247379040970) (lf 16247379040970)) (node (lf 8953285932850350) (lf 7330604299346986) (lf 8953285932850350) (lf 8953285932850350)) (lf 34142498942))) (node (node (node (lf 22722974341) (lf 27688771662) (lf 22722974341) (lf 22722974341)) (node (lf 15719494197) (lf 16518489890862) (lf 15719494197) (lf 15719494197)) (node (lf 108183) (lf 16789594458124) (lf 108183) (lf 108183)) (node (lf 33485089513) (lf 8601367556971582) (lf 33485089513) (lf 33485089513))) (node (node (lf 14588969297028) (lf 28495654996) (lf 14588969297028) (lf 14588969297028)) (node (lf 17205419926698) (lf 29966233608) (lf 17205419926698) (lf 17205419926698)) (node (lf 8530729332999330) (lf 11289873106964) (lf 8530729332999330) (lf 8530729332999330)) (lf 206089)) (node (node (lf 24607806119) (lf 17070118989902) (lf 24607806119) (lf 24607806119)) (node (lf 54365831) (lf 28363485222) (lf 54365831) (lf 54365831)) (node (lf 62773995) (lf 8597240898675748) (lf 62773995) (lf 62773995)) (lf 205711)) (node (node (lf 55869) (lf 26885027912) (lf 55869) (lf 55869)) (node (lf 32132402831) (lf 17624990548084) (lf 32132402831) (lf 32132402831)) (node (lf 34557255405) (lf 8598066337709098) (lf 34557255405) (lf 34557255405)) (lf 32263453808)))) (node (node (node (node (lf 99979) (lf 13770113454126) (lf 99979) (lf 99979)) (node (lf 14910508559) (lf 34132786300) (lf 14910508559) (lf 14910508559)) (node (lf 28105872017) (lf 6626087655197704) (lf 28105872017) (lf 28105872017)) (node (lf 8813030826419378) (lf 8317004749506610) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 39437) (lf 25813917736) (lf 39437) (lf 39437)) (node (lf 16792832795812) (lf 17480564669494) (lf 16792832795812) (lf 16792832795812)) (node (lf 17071611154584) (lf 16241715602444) (lf 17071611154584) (lf 17071611154584)) (lf 17346910781)) (node (node (lf 29031214228) (lf 17065824022574) (lf 29031214228) (lf 29031214228)) (node (lf 34276212407) (lf 32804497420) (lf 34276212407) (lf 34276212407)) (node (lf 29150759) (lf 8175026282980372) (lf 29150759) (lf 29150759)) (lf 205107)) (node (node (lf 14963239) (lf 14591119108136) (lf 14963239) (lf 14963239)) (node (lf 7614145052117128) (lf 28366630962) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32274502860) (lf 9021514951204900) (lf 32274502860) (lf 32274502860)) (lf 213375))) (node (node (node (lf 51726981) (lf 32262669936) (lf 51726981) (lf 51726981)) (node (lf 57903) (lf 17068244135976) (lf 57903) (lf 57903)) (node (lf 109141) (lf 8175711867140104) (lf 109141) (lf 109141)) (node (lf 8742593090398388) (lf 15970863194168) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 6132957785691270) (lf 26893951048) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 16929599868054) (lf 16520373657678) (lf 16929599868054) (lf 16929599868054)) (node (lf 128667) (lf 16243326221324) (lf 128667) (lf 128667)) (lf 9024756340341950)) (node (node (lf 15277104901262) (lf 14180679719990) (lf 15277104901262) (lf 15277104901262)) (node (lf 34410429628) (lf 15972888006676) (lf 34410429628) (lf 34410429628)) (node (lf 6489413298765219912) (lf 8390118246766612) (lf 6489413298765219912) (lf 6489413298765219912)) (lf 211277)) (node (node (lf 22726658697) (lf 25817070644) (lf 22726658697) (lf 22726658697)) (node (lf 14649952781) (lf 14525360274492) (lf 14649952781) (lf 14649952781)) (node (lf 34288819887) (lf 8175715893671974) (lf 34288819887) (lf 34288819887)) (lf 51216536))) (node (node (node (lf 18147312929796) (lf 32263436400) (lf 18147312929796) (lf 18147312929796)) (node (lf 8202250803) (lf 8742239532539944) (lf 8202250803) (lf 8202250803)) (node (lf 45639) (lf 15962810099724) (lf 45639) (lf 45639)) (node (lf 8953906156129462) (lf 8317830725410876) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 7400970914441363) (lf 17486997159024) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 49637035) (lf 8953351672225876) (lf 49637035) (lf 49637035)) (node (lf 117443) (lf 8314800894396430) (lf 117443) (lf 117443)) (lf 34560930497)) (node (node (lf 30783392389) (lf 16519557865544) (lf 30783392389) (lf 30783392389)) (node (lf 28641168005) (lf 14527769911332) (lf 28641168005) (lf 28641168005)) (node (lf 33483510441) (lf 6696735035905060) (lf 33483510441) (lf 33483510441)) (lf 213345)) (node (node (lf 22029) (lf 17479216200758) (lf 22029) (lf 22029)) (node (lf 14919441935) (lf 16246167885892) (lf 14919441935) (lf 14919441935)) (node (lf 15195755089) (lf 12942094397482) (lf 15195755089) (lf 15195755089)) (lf 26218150958))) (node (node (node (lf 27022144137) (lf 39919740) (lf 27022144137) (lf 27022144137)) (node (lf 8201194005) (lf 7190143030029364) (lf 8201194005) (lf 8201194005)) (node (lf 102039) (lf 16240104983564) (lf 102039) (lf 102039)) (node (lf 33484559065) (lf 8319482677219408) (lf 33484559065) (lf 33484559065))) (node (node (lf 14592728181380) (lf 34132799614) (lf 14592728181380) (lf 14592728181380)) (node (lf 17205417301146) (lf 16246152157192) (lf 17205417301146) (lf 17205417301146)) (node (lf 27576901) (lf 8596276678510612) (lf 27576901) (lf 27576901)) (lf 206095)) (node (node (lf 31052354215) (lf 17070924296276) (lf 31052354215) (lf 31052354215)) (node (lf 14114132549) (lf 14525354507302) (lf 14114132549) (lf 14114132549)) (node (lf 65920747) (lf 14315683868708) (lf 65920747) (lf 65920747)) (lf 218023)) (node (node (lf 28604941) (lf 17069852127308) (lf 28604941) (lf 28604941)) (node (lf 8389164252630158) (lf 12250333583368) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34557255377) (lf 8600952555753514) (lf 34557255377) (lf 34557255377)) (lf 51199100))))) (node (node (node (node (node (lf 69253) (lf 26222874664) (lf 69253) (lf 69253)) (node (lf 12342799) (lf 27690334286) (lf 12342799) (lf 12342799)) (node (lf 15187877453) (lf 5991532002289672) (lf 15187877453) (lf 15187877453)) (node (lf 9023792654438608) (lf 9023577340828714) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 7048439728771718) (lf 24469119030) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 25414690469) (lf 8458429702118452) (lf 25414690469) (lf 25414690469)) (node (lf 23374409) (lf 13491852301324) (lf 23374409) (lf 23374409)) (node (lf 17144231350488) (lf 9023582441102416) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 48050839) (lf 14591117535272) (lf 48050839) (lf 48050839)) (node (lf 64061) (lf 28364526604) (lf 64061) (lf 64061)) (node (lf 61196997) (lf 11702189970452) (lf 61196997) (lf 61196997)) (lf 200999)) (node (node (lf 31052353159) (lf 17486999256176) (lf 31052353159) (lf 31052353159)) (node (lf 31325523653) (lf 16247770634278) (lf 31325523653) (lf 31325523653)) (node (lf 8812479994762410) (lf 17614231334948) (lf 8812479994762410) (lf 8812479994762410)) (lf 219513))) (node (node (node (lf 3412485) (lf 26222881846) (lf 3412485) (lf 3412485)) (node (lf 32128196267) (lf 8948810281147432) (lf 32128196267) (lf 32128196267)) (node (lf 32401363601) (lf 7330049980126216) (lf 32401363601) (lf 32401363601)) (node (lf 16807930421) (lf 9023166097707058) (lf 16807930421) (lf 16807930421))) (node (node (lf 23526186635) (lf 25815490606) (lf 23526186635) (lf 23526186635)) (node (lf 8470687283) (lf 14595422988360) (lf 8470687283) (lf 8470687283)) (node (lf 113363) (lf 31703724044) (lf 113363) (lf 113363)) (lf 13378874294458428)) (node (node (lf 41760395) (lf 13768094421044) (lf 41760395) (lf 41760395)) (node (lf 50163359) (lf 28357193742) (lf 50163359) (lf 50163359)) (node (lf 64872167) (lf 14313536385044) (lf 64872167) (lf 64872167)) (lf 198969)) (node (node (lf 14103629321) (lf 12392901142574) (lf 14103629321) (lf 14103629321)) (node (lf 104011) (lf 16795918985266) (lf 104011) (lf 104011)) (node (lf 17075330607) (lf 9023439096567844) (lf 17075330607) (lf 17075330607)) (lf 51199120))) (node (node (node (lf 10231303) (lf 34141718142) (lf 10231303) (lf 10231303)) (node (lf 10774259140945442) (lf 8458015774642216) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 32941388501) (lf 8317823746088968) (lf 32941388501) (lf 32941388501)) (node (lf 31780407) (lf 16386939738168) (lf 31780407) (lf 31780407))) (node (node (lf 28089589385) (lf 33336402040) (lf 28089589385) (lf 28089589385)) (node (lf 16255315497) (lf 17070934782036) (lf 16255315497) (lf 16255315497)) (node (lf 130783) (lf 17620136927244) (lf 130783) (lf 130783)) (lf 17347443321)) (node (node (lf 20003) (lf 17479214627894) (lf 20003) (lf 20003)) (node (lf 35395) (lf 15346766466084) (lf 35395) (lf 35395)) (node (lf 33483510503) (lf 11429459545124) (lf 33483510503) (lf 33483510503)) (lf 215375)) (node (node (lf 31182900388) (lf 16516875083828) (lf 31182900388) (lf 31182900388)) (node (lf 29717011141) (lf 16383604743228) (lf 29717011141) (lf 29717011141)) (node (lf 32138698415) (lf 8177090283216934) (lf 32138698415) (lf 32138698415)) (lf 28505354324))) (node (node (node (lf 22720877191) (lf 41496720) (lf 22720877191) (lf 22720877191)) (node (lf 8201201173) (lf 17477328762920) (lf 8201201173) (lf 8201201173)) (node (lf 111315) (lf 11704333781004) (lf 111315) (lf 111315)) (node (lf 17345860153) (lf 8390123615475772) (lf 17345860153) (lf 17345860153))) (node (node (lf 28628560531) (lf 23395381294) (lf 28628560531) (lf 28628560531)) (node (lf 50161323) (lf 17486992439408) (lf 50161323) (lf 50161323)) (node (lf 118435) (lf 8175712672446478) (lf 118435) (lf 118435)) (lf 34560663744)) (node (node (lf 15692243223684) (lf 14595949373516) (lf 15692243223684) (lf 15692243223684)) (node (lf 8036632260609156) (lf 16247770109988) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 8460291869348008) (lf 6626916047021092) (lf 8460291869348008) (lf 8460291869348008)) (lf 207203)) (node (node (lf 16012813) (lf 32262667376) (lf 16012813) (lf 16012813)) (node (lf 32132931275) (lf 17623383081064) (lf 32132931275) (lf 32132931275)) (node (lf 33874541) (lf 7331291494119466) (lf 33874541) (lf 33874541)) (lf 50415262)))) (node (node (node (node (lf 99973) (lf 22591371304) (lf 99973) (lf 99973)) (node (lf 29122087) (lf 28495640660) (lf 29122087) (lf 29122087)) (node (lf 29663821) (lf 6274106492733448) (lf 29663821) (lf 29663821)) (node (lf 17624595026128) (lf 15966836650034) (lf 17624595026128) (lf 17624595026128))) (node (node (lf 11279883) (lf 27690344526) (lf 11279883) (lf 11279883)) (node (lf 32930883237) (lf 8953347377258548) (lf 32930883237) (lf 32930883237)) (node (lf 31765065) (lf 16790399767564) (lf 31765065) (lf 31765065)) (node (lf 66975475) (lf 9023998516062316) (lf 66975475) (lf 66975475))) (node (node (lf 48053911) (lf 17477335579688) (lf 48053911) (lf 48053911)) (node (lf 17062194735) (lf 58486796) (lf 17062194735) (lf 17062194735)) (node (lf 62245541) (lf 8315214016566292) (lf 62245541) (lf 62245541)) (lf 216365)) (node (node (lf 8104935117636742) (lf 11979778972712) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 31327621829) (lf 28364533802) (lf 31327621829) (lf 31327621829)) (node (lf 29678157) (lf 8316453114640420) (lf 29678157) (lf 29678157)) (lf 212349))) (node (node (node (lf 9705989) (lf 17479217511478) (lf 9705989) (lf 9705989)) (node (lf 32123997839) (lf 13218611227688) (lf 32123997839) (lf 32123997839)) (node (lf 16520780026000) (lf 8315762161771528) (lf 16520780026000) (lf 16520780026000)) (node (lf 33484557013) (lf 9023990731434034) (lf 33484557013) (lf 33484557013))) (node (node (lf 27821153927) (lf 25817063476) (lf 27821153927) (lf 27821153927)) (node (lf 8470160935) (lf 17481641032776) (lf 8470160935) (lf 8470160935)) (node (lf 128735) (lf 14318905096204) (lf 128735) (lf 128735)) (lf 13449243308649534)) (node (node (lf 10765) (lf 16516873510964) (lf 10765) (lf 10765)) (node (lf 66944671) (lf 14521860114452) (lf 66944671) (lf 66944671)) (node (lf 60657319) (lf 8316450967156756) (lf 60657319) (lf 60657319)) (lf 209815)) (node (node (lf 7661177353) (lf 14179607551022) (lf 7661177353) (lf 7661177353)) (node (lf 53843595) (lf 29985120312) (lf 53843595) (lf 53843595)) (node (lf 6597710796861000750) (lf 8315766188303398) (lf 6597710796861000750) (lf 6597710796861000750)) (lf 51199128))) (node (node (node (lf 52236935) (lf 16519569137736) (lf 52236935) (lf 52236935)) (node (lf 47539859) (lf 8950871865464872) (lf 47539859) (lf 47539859)) (node (lf 32941386389) (lf 16236883745804) (lf 32941386389) (lf 32941386389)) (node (lf 65400551) (lf 7331431348993084) (lf 65400551) (lf 65400551))) (node (node (lf 27955371144) (lf 16519555768392) (lf 27955371144) (lf 27955371144)) (node (lf 21456597838900) (lf 32262649968) (lf 21456597838900) (lf 21456597838900)) (node (lf 47278239824) (lf 16799258171404) (lf 47278239824) (lf 47278239824)) (lf 33881721)) (node (node (lf 85667) (lf 28504567892) (lf 85667) (lf 85667)) (node (lf 100933) (lf 15348377084964) (lf 100933) (lf 100933)) (node (lf 33481412265) (lf 8314941286140964) (lf 33481412265) (lf 33481412265)) (lf 212309)) (node (node (lf 87595) (lf 25817594934) (lf 87595) (lf 87595)) (node (lf 8318658068976836) (lf 17620555333692) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 8460704723606702) (lf 9023576803957798) (lf 8460704723606702) (lf 8460704723606702)) (lf 42807420))) (node (node (node (lf 20573393541) (lf 50409616) (lf 20573393541) (lf 20573393541)) (node (lf 15717393941) (lf 8738254608165934) (lf 15717393941) (lf 15717393941)) (node (lf 111255) (lf 13078728558604) (lf 111255) (lf 111255)) (node (lf 6777925770114281528) (lf 9023992073611324) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 28635902613) (lf 26885042248) (lf 28635902613) (lf 28635902613)) (node (lf 47011483) (lf 15346490689544) (lf 47011483) (lf 47011483)) (node (lf 124611) (lf 5851895635134484) (lf 124611) (lf 124611)) (lf 220075)) (node (node (lf 5299825684777029154) (lf 17482167417932) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 60658375) (lf 17622159654948) (lf 60658375) (lf 60658375)) (node (lf 120427) (lf 8175028430464036) (lf 120427) (lf 120427)) (lf 207209)) (node (node (lf 18957) (lf 14595414075464) (lf 18957) (lf 18957)) (node (lf 32132931215) (lf 16799286225004) (lf 32132931215) (lf 32132931215)) (node (lf 33874513) (lf 8597928898754602) (lf 33874513) (lf 33874513)) (lf 27700051022)))) (node (node (node (node (lf 99975) (lf 13424771230766) (lf 99975) (lf 99975)) (node (lf 6319525391) (lf 17487000829040) (lf 6319525391) (lf 6319525391)) (node (lf 32401366733) (lf 8314800089090056) (lf 32401366733) (lf 32401366733)) (node (lf 65923827) (lf 8316454993688626) (lf 65923827) (lf 65923827))) (node (node (lf 44906123) (lf 41492604) (lf 44906123) (lf 44906123)) (node (lf 32932981397) (lf 14594346625078) (lf 32932981397) (lf 32932981397)) (node (lf 65385161) (lf 13492926047244) (lf 65385161) (lf 65385161)) (lf 128747)) (node (node (lf 29165431433) (lf 14179605978158) (lf 29165431433) (lf 29165431433)) (node (lf 50691743) (lf 31193878540) (lf 50691743) (lf 50691743)) (node (lf 118375) (lf 6626913899537428) (lf 118375) (lf 118375)) (lf 207153)) (node (node (lf 7661178405) (lf 13766485381160) (lf 7661178405) (lf 7661178405)) (node (lf 31329723081) (lf 15971283161130) (lf 31329723081) (lf 31329723081)) (node (lf 16524545476812) (lf 8316590553594916) (lf 16524545476812) (lf 16524545476812)) (lf 219517))) (node (node (node (lf 51712645) (lf 27699267150) (lf 51712645) (lf 51712645)) (node (lf 16378768215182) (lf 14182026091560) (lf 16378768215182) (lf 16378768215182)) (node (lf 108227) (lf 17610473238536) (lf 108227) (lf 108227)) (node (lf 17075377129684) (lf 17617452562488) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 27824823947) (lf 25817587766) (lf 27824823947) (lf 27824823947)) (node (lf 13081309170838) (lf 27430811724) (lf 13081309170838) (lf 13081309170838)) (node (lf 108187) (lf 16792815695884) (lf 108187) (lf 108187)) (lf 34291441343)) (node (node (lf 19524391282700) (lf 25817591862) (lf 19524391282700) (lf 19524391282700)) (node (lf 8950050333482142) (lf 14525081352212) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 16270021161) (lf 8599300335509524) (lf 16270021161) (lf 16270021161)) (lf 206149)) (node (node (lf 27554345) (lf 23395366958) (lf 27554345) (lf 27554345)) (node (lf 14651005509) (lf 31733897272) (lf 14651005509) (lf 14651005509)) (node (lf 32409243343) (lf 16240104992806) (lf 32409243343) (lf 32409243343)) (lf 24470433846))) (node (node (node (lf 43855495) (lf 27431598156) (lf 43855495) (lf 43855495)) (node (lf 63794867) (lf 8458840408369192) (lf 63794867) (lf 63794867)) (node (lf 8600134121530516) (lf 19878914060) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 66973415) (lf 8317006091683900) (lf 66973415) (lf 66973415))) (node (node (lf 39660179) (lf 17070922199124) (lf 39660179) (lf 39660179)) (node (lf 50166443) (lf 34141699196) (lf 50166443) (lf 50166443)) (node (lf 118501) (lf 8313701382760462) (lf 118501) (lf 118501)) (lf 33880689)) (node (node (lf 13914661) (lf 34141712510) (lf 13914661) (lf 13914661)) (node (lf 28642218693) (lf 15349719267364) (lf 28642218693) (lf 28642218693)) (node (lf 33481411241) (lf 6274522567693348) (lf 33481411241) (lf 33481411241)) (lf 214359)) (node (node (lf 16103756350602) (lf 16517143519286) (lf 16103756350602) (lf 16103756350602)) (node (lf 16247378252996) (lf 16795922131006) (lf 16247378252996) (lf 16247378252996)) (node (lf 123505) (lf 8175029235770410) (lf 123505) (lf 123505)) (lf 22591388712))) (node (node (node (lf 22722978441) (lf 28494078036) (lf 22722978441) (lf 22722978441)) (node (lf 7664323093) (lf 17068245708846) (lf 7664323093) (lf 7664323093)) (node (lf 126687) (lf 17614231324684) (lf 126687) (lf 126687)) (node (lf 34559356649) (lf 9023580025183294) (lf 34559356649) (lf 34559356649))) (node (node (lf 14592728181394) (lf 32253751408) (lf 14592728181394) (lf 14592728181394)) (node (lf 17205419926682) (lf 14525078206472) (lf 17205419926682) (lf 17205419926682)) (node (lf 117349) (lf 6625951826855956) (lf 117349) (lf 117349)) (lf 208137)) (node (node (lf 23532490375) (lf 27688761422) (lf 23532490375) (lf 23532490375)) (node (lf 60657287) (lf 29974097958) (lf 60657287) (lf 60657287)) (node (lf 65919723) (lf 9019453366887460) (lf 65919723) (lf 65919723)) (lf 209263)) (node (node (lf 55821) (lf 17481632119880) (lf 55821) (lf 55821)) (node (lf 8389164252632262) (lf 17624993693812) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32409246417) (lf 8317003675764778) (lf 32409246417) (lf 32409246417)) (lf 33328807032)))) (node (node (node (node (lf 83603) (lf 14044991363118) (lf 83603) (lf 83603)) (node (lf 25681548967) (lf 6415535471877160) (lf 25681548967) (lf 25681548967)) (node (lf 32401366673) (lf 8174200038640648) (lf 32401366673) (lf 32401366673)) (node (lf 125557) (lf 8599304362041394) (lf 125557) (lf 125557))) (node (node (lf 73231) (lf 14041359620136) (lf 73231) (lf 73231)) (node (lf 16792832795796) (lf 14043233425462) (lf 16792832795796) (lf 16792832795796)) (node (lf 63059) (lf 16791473513484) (lf 63059) (lf 63059)) (lf 16807942717)) (node (node (lf 14863981684872) (lf 23393794094) (lf 14863981684872) (lf 14863981684872)) (node (lf 25954180767) (lf 34415116300) (lf 25954180767) (lf 25954180767)) (node (lf 62771943) (lf 8315763772384276) (lf 62771943) (lf 62771943)) (lf 212277)) (node (node (lf 10767881) (lf 16515264471080) (lf 10767881) (lf 10767881)) (node (lf 8177095005538440) (lf 14525089216562) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 31871060172) (lf 8319476771639332) (lf 31871060172) (lf 31871060172)) (lf 215423))) (node (node (node (lf 13491068014725) (lf 32263471216) (lf 13491068014725) (lf 13491068014725)) (node (lf 29646377) (lf 25813907496) (lf 29646377) (lf 29646377)) (node (lf 15725791765) (lf 8316449356544008) (lf 15725791765) (lf 15725791765)) (node (lf 16868812368052) (lf 16245742149688) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 7259957204161670) (lf 27430821964) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 16930540702870) (lf 17070129475662) (lf 16930540702870) (lf 16930540702870)) (node (lf 8811378329097370) (lf 16244131530764) (lf 8811378329097370) (lf 8811378329097370)) (lf 9024756338244798)) (node (node (lf 15281266963606) (lf 14592996583478) (lf 15281266963606) (lf 15281266963606)) (node (lf 34410429628) (lf 16246155302932) (lf 34410429628) (lf 34410429628)) (node (lf 6489413298765219880) (lf 8601224480872468) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 212301)) (node (node (lf 31317118629) (lf 13768095993908) (lf 31317118629) (lf 31317118629)) (node (lf 11688643994620940) (lf 14526165583932) (lf 11688643994620940) (lf 11688643994620940)) (node (lf 32409231023) (lf 8316453383075878) (lf 32409231023) (lf 32409231023)) (lf 26894741576))) (node (node (node (lf 9293627404848132) (lf 17487010528368) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 7664330277) (lf 16515255558184) (lf 7664330277) (lf 7664330277)) (node (lf 61017) (lf 16237689055244) (lf 61017) (lf 61017)) (node (lf 127609) (lf 9021518172430396) (lf 127609) (lf 127609))) (node (node (lf 76309) (lf 33323808888) (lf 76309) (lf 76309)) (node (lf 49637019) (lf 17070916956244) (lf 49637019) (lf 49637019)) (node (lf 117411) (lf 6626088460504078) (lf 117411) (lf 117411)) (lf 34560926401)) (node (node (lf 12392097727620) (lf 17069313683528) (lf 12392097727620) (lf 12392097727620)) (node (lf 30791801541) (lf 15352403632164) (lf 30791801541) (lf 30791801541)) (node (lf 32407655081) (lf 8315216164049956) (lf 32407655081) (lf 32407655081)) (lf 215393)) (node (node (lf 55851) (lf 26893958216) (lf 55851) (lf 55851)) (node (lf 11759150178276422) (lf 16795923703876) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 29679209) (lf 16240641863722) (lf 29679209) (lf 29679209)) (lf 24202001460))) (node (node (node (lf 5921439234722948) (lf 34131222654) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 15719492133) (lf 12531136490548) (lf 15719492133) (lf 15719492133)) (node (lf 126615) (lf 12254897001484) (lf 126615) (lf 126615)) (node (lf 34559349465) (lf 8389851421921360) (lf 34559349465) (lf 34559349465))) (node (node (lf 77335) (lf 11979777399848) (lf 77335) (lf 77335)) (node (lf 96829) (lf 28358748172) (lf 96829) (lf 96829)) (node (lf 27576869) (lf 9018489146722324) (lf 27576869) (lf 27576869)) (lf 198933)) (node (node (lf 31048683143) (lf 28494067796) (lf 31048683143) (lf 31048683143)) (node (lf 10890807817) (lf 14526159816742) (lf 10890807817) (lf 10890807817)) (node (lf 62772939) (lf 15964957601828) (lf 62772939) (lf 62772939)) (lf 203659)) (node (node (lf 10562741394229260) (lf 27421898828) (lf 10562741394229260) (lf 10562741394229260)) (node (lf 8389164117101710) (lf 12937530972168) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34557254377) (lf 8390121199556650) (lf 34557254377) (lf 34557254377)) (lf 34134113406))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3548d1a3738d462ad8c3e3435f935ff98f20d399617e3cd0a3448c5278f5f8b08e82420739efd7a1c9927a15f871c689017e0c69e7dfcb121ec5e5b3139e597dec0f23b2c2067534e833b28e81796c8661829e597ddcea63cb5f732848acd7dbc20e08f5e5b35181c27965f6b3268d0a3448c5678f5f6705281560115f6321380f208d9f5f23e87457ccc58e3238cd97bacc8a3638d1a1828c467cc8d453c7cf023344e9f3228d8e34689123108cda3c08f223a78f1e7ba5ed30779f193cdc29a7b44e773c28e75381ce623814f333cd8f323575f5b3288d117d5c58e3238cdd785c9921999e15221c866221470b1b587097d3c29a14e4ddb14e9f4e14f400b0028eb23765f431949f417d4ca0627a5e1b2639e197d3c0720b15e7b23e82353a9ceca3a94e873cd8e853bcc2a279e48c379c8ef1158c8c222f85617d2c86624481c23128889229c86a2295e2321a9e213bdcefa3bd5f4723788fe3425f431269e3178ac65e2639e297cfc99278a5d332649d317cec206264827a090823a05281ca7bf5f3720d9d4122bc86a22b5f33336857315c8f1d7cbdf0233641d307881d20115f2b264821e09482897c9c75625f5f232de8dd115ccf223c0456f15b88fe15c5f1f36f867d7c6c20e7c5c92a08e5f13255895a17b5f0f2198c422225e1b1949e197c2c65279a5f0703c9d4d7c0ca863c05eff03780ca0115efb3128cd9795c9927954b832e09ef73298cae27a5ef33d08e933be8e917bbc9127bac8663108d4609888897b9c2067b25ee3264865e74c48af07788ad7b7c916208899d751c1667515edb21c897d1fec83e1fe5ed73288d097b4ca120b05ecb2649ec91e9c866242899e22188021a787a57b3c8ee23f9ecb18b9d317b1c16a7514e4b3c28e497b0cc9e32589e97afc98e1918d7a25e827d7aecd2234789e97adc8723478c397acc98e349865e3615eaf21a898222b5eab21a88ad229c6ae2295ea72818b313b1c86a22941133b28ec5043c10e003811178fcaa678f5ea32e08b8a27a5e9f3158c6227a5e9b12685e57a5c49a17b5e932d88b6a27a5e8f24d82397a2c93678e5e87093814a09e5e8324b8ab63445e4f7938e9d79fc20a0115e7b2bd83ad79dceb679ccf363cc5e6f328821e79ac49a15d5e67094899274c85ee084821e12c45830c18581798ce963515e5f3c88f1d796cf263a88889791c9367914ea33c28ea1795c64e0879d31794cf1e793cf223ce5e4b3498c9a2638dba18c8d79791c20608e5e4328f8d753a5ce963c75e3f326898e2a389ea3488b6235d5e3b083823978dc86a3178afa27a4f0f3b18eca3c35e330838cb215d5e2f3468d4578ac20674c5e272498d09788c9821ab88a9382c0be3828f123784a5f2978a5a2405e1f2c08b99786cd26785ccb235e4d170a78a5e345580360498260f79801784ca062b25d8f2818b35613d8126099d8e61385ba0f69875780ca4a7805e0f2858b3d782c92e2405e0724d823d75dca562c09d760c85e03029832177fca2231c5dfb028890177dcca277cc92e2b08d0d39bceb239b5def1b7874577aca4227a46e31b88045779c9222405de32828acd777c07622881f5345c0b20c74aff01d8afd341cd062368d153b6ce2a3bf8ed9776caea2cc5dd709682560115dd318e8b99773c44202983ae2708321772c25617b588f2878b31604d88e60498760f99801771cbbe29f58136049801767dd9e1215813770825e6045dc30a6807214982cd375c79a1e2897d1aac68e2cf8a0221f876a37586a938ccf1238c5dbf25c87a976eccfe33b89011b4c6921b45db702c890139aca3e2b34e0328f8ac9375c1aa39a8dd638081c576cc0a60c65daf3c48e0976ac29a01e8a2a0b2588f6008a1e0fb988d769c69602a87ea29486f1768caee2bc897d767ce0a3c48e250c3c9ea011830e27a804632d9d9b088857d765c29a2898c320b3801612c5d9333c8c71763c3ba6005d8b00380120c689c20eb4e3b3758e39761c69201e8a2a1b25d831a4807a28a86cd75fcaf62cd5d7b3838e373c58e35001c2960d28552001474b24a8241001c74a001849175dc0220eb47b31ec89521e94b431d787a92cec29a01e8a2a0b142932ce89b22d041870a4808e10b82e1060c182008818546bd16646b8c4e46f5d730228a360b85d6f0e5838a2848ac575ac13225f4adb2958aea2ea4ad72b689ae2b55d432629d411c9c446759470f1c9870e2405d672c08b9d2c1cb060eb5d632f68bd27215d5f17d9d5b34b8d2a27a5d5709380451d2ca360b9473f1d288d61cf4aff1a488a228886d12becafe2be897d754c93208f5d4f24c82412a2ceba2a1cf223a749a32a289a22a14e973c88eb9377cdde3a55d4b077823d751c98a1b6875620a87f1750c6da1fe5d3f3498d7d2e9c65648a4ba32e989c22e84e9b24d8241091cb0a25f423309188de08c45eb3998f163a645e717a897a1795d3b084824a0a25d37117832174cc25209f5d2f23d88da03e874174ac9da26c80720b35d2706d84b1) (ReplayFast.packedGroup 6 0x35e621718b825217b62130948281883c8de23e8741882c6ea05787f1881c3e26ae61cf03da1cd084c24a084827d880cd964c561ff2c8857187ec84e0684cdb0849ec915cccda15c8d4d87dca8202fa1f337a8edd3c5c84e3c561ef3499ece35e61eb1f78859879c7521f14c3730d84b17f7c21a7f761e30588281877c63e0588285876c64635e61d705d8281874cb2235261cf2af884e1cf61c787183b20f783da64161c787198ce0f99ab5872c3b20f883da6f561c70ee83b663661c30ec83de64761bf06b822586ec07286dca260b361b301d86d186bc16a06761ab324928579dcd661cbde7626747171cb87162404a472918a4224041fb07e899d869ca1e0b357ef05982795f9d7e634f97ed7dddf7678b516b3129169868ccda867cf0e267619b3228c8e4a3619717b8b06179619300483ad863c9123109f2d862cc4a31192fd20dc6da20d8745861c0fa0839d4d860cb7a360617f18986121269f113cccb7a35f41fb3cc8eb507bc1fa00581ed85ee05a1f2617724b8ab61cd6173292832185bc84a065616b12b849a31f41030048101859c63619e616304980453bbc1263bb615f0498b05856cd1a796610f189861284361572b08861854cb0211183ad853caf6623610f328a10e1268d0e15b853e14e8072284837e0b1614b20b87f5851ca2631b614318ca13f2de985584ec69e1e861373709e8184cc62a19e612f2dd87ed84ac6422e48d81849ca3e7ae612323f8289847c2ea766856e12a8045846ca3e28289e9845deba35d611304983ad843c8de236862679a610b0ba838d841ca16840caea27a60ff0ba839526ac9aa39b86a52e1ccb22e1a0ed83ec49a83dcd2617b60f31178b9d83bc63a7ae8d7983aca1a1b2424f093816e09e60e71bc8901838df0233460df2718c71836c75e1eb60d730b8c71834c20a04160cf1628cd9832cd2636160c723d8745830c6da1fb60bf083824182ede863c260b7250877d82cc45275960af03e823182ac0d60829e05829c0f208c60a33258c39827c9367e6a091826c9761ea60971b59f89824c936823caba3445fe3242881a1a89fe1822c15e01160872ae8d05222c0a6222608329d9f5581fcdb63268d11604c6fa2998702604607b03b823181dcc9a35d607303b824181bc4ae30e5e7b2359e7981acc927f560672ab89e9818ca2a1b4605f23f8241816ce923b060570818241814ca66334604f1b68859812caea2cd604723d87fd810c66609f5f2f7cb886580fdf76350603b752839980dc8fe09f60330be8cb6298602f0248101807cda63468c8a807602b197a0273498d79808cd1a356601f2d28d59806c8f634460171d689e9804c942356600f0e885f1802c6ba1ce60073468c8a356600300c81e5377cdde3cb47e72be87e61d95fff1b687f17fec75e1e8581360483997fdc06e1b15ff32858b317fbc75a25f4f1703d81a1088c2223c55feb2a288817f9c0f624b8ac27ea5ef31f29ef23585fe32218a863ae899d7f7c2120115fdb3229fd73468d5d7d8c25209e584f7d88741609d84e12f9825320c7561fb4c7732089b631d5fd31d487c17f3cdaa310899e7f2ca8a2195fc732c8d797f0c2ea15f5d9b0bd9d997efc07a28a82cd7e2c7521ef5f6b126856d7d8c8f63435f5b1d587f178fcb4e1878d6578dc2ea15b5dcf1e1897d762cac21cf5d770ad82b21b45d733288d0d752c06601b88a974dc09e2404f231af8ec53c5c21601146ab13186a93c4cc5278d4f0b24a9f893c1c9367da4eff24c9f613becdb678f47fb26287f93bbc2a27734eeb0a89d753b9c34e75c4ee30a89d89398c92a75242db0a382d9222c29e74d44970a58495124c296124448f0a5848d0b8c28e0b842df0a382dd1a9c68e1a948672198889220c8662204e473988e45379cefe3794e533bf8e51399cf163994e1f3be8e1d232cf0a2324ecf3c28f05390cf0a3904e7f3c88e7d38fcf2238f4e5f3978eed3acce5e3b84e733978e7137eceb237e4deb3ac8de9396ceea3964eaf3c48ee537ccf1237c49ab3b389a9232ceae23242e70a382e5764ca0a76448a724889822295e432639e41780c9367d65db30a79e01765c29e76c5d3f1479d951c9ca561c94b070a88b05615c98e74f42cf0a682cd0b2c29a0b246cf1a486cd30ec87230e41bb21d81b90b0c29a0b042c70a682c50afc29a0af431f0a7831d0c8c29e0c8431b0a783190c5c29e0c543130a7831122dc86a22d48ab21a88a922cc86a22c47671a687651b1c6921b146cb1a486c91fcc98a1fc46f31a586f10ebc2a20eb47f726287f51fbc98a1fb47ff26287fd361c98e3614d772638d7535fc98e35f58276049825613d84e61544b30a984b1749c2a67495fbb0838e990a1c9920a1427b264827909fc99209f4d7b2638d79360c98e3605f2b1939f297adcca67ad5d3b2649d397edc20208d5fb324b8ab6343428b26482897ebc6de2405fab1b6883a1d15fa71d587a97e8c1627e7c25219582832648281790ccae7905f9b23f82397e5cd8a)) (q (ReplayFast.packedGroup 6 0x67e63eb2e687fd8f9c84e8f363e318a86758f7c6921a589321d063db8839d4d8f5caba0e563d3175897d7afc3b20f89bbd672ccb27af50a7672840e6f2509b429880a2069099429d0a620490958f3c6921a580f224c87398f2c83e8ed63c74208d9e42463c365383be64063b71a6869684b61771a4869685d50c336889ea36c90c28ed63bf24988a98eec93621b86963289ebf0838901430cda236b8d8a43090ca3268ffa3e882067af63b742090923de898e21b8c9a1a5893624082063f463b318e9e318ebc56e0bd82fa7759d5a17b476305487621fc63a736da07580fc90a2674ec380f88650f5c3d63b063870ba864a15f637322886cd8dac65a80960672a7a0657f3c91a7f35a2b0498b0268a633f36286895f3c62a3bc4d3334c96ad2d9cb722d989e95d9c7927614d3334ca3728e9976534cc8f22348d328e182c534cc8ee2348a1e2898a128cf8d0a34c947e8da97cd8e1c0728e163ab003801206263a723c88d281c63638d894cd8e8d5c6572cd965724ee72628992447428f0a38ee58e7c09a03f639b27083ad8e5c3ee5db639329283155abd6ae58983da58156af0f783e65ab57cf5dd836e5f3638f28483868e2633f23b898e234a33d8e2c06a0b1637b0e0a3793abceae3b45767264911157cd5f20d596ad5c1ca560c756ef5c196ee0d097655c1c33a0db97058e1c23a8dc6383292831d8dfc09a024846d8dcc99247663234f286a24ef56a78c8a3715a3d6a65a383525bb56a70ce832a5a9637b292a377026831d8dcc9924f5636f18986758dac98e56b8d9e569636729583158d7c0a60c463431288c398c8cdae8c85e9714785ed5f9c9622579e955bdcd9653d55eb5ab832a5bd55df292a34152ad6c657a96c60c996a60ce836a5a394aa57755eb0c9832a0d483565bb94aa57a57df02683195e6c09a0c454ab0268d3b292831934ccd3a5e697a234c978934ed7e634e8d365f7544f262898e8d794aa51363633658d9e53154ab262898e8d78b5252a635f2d38b4a511635b262898e530944a2d694a55e4c2665e4635702180b98d4d34a1879325532cd96532634f18686758d2ccf231b6347245954d8d0c31a00b89e98c6c08a8c6633f3438dc98ceca560c6633715682dd8ccc08a0b9632f02481898cacbbe28c8a818c9c0a6115818910ec08e10ea3198c8c98e568a31f365959d8c6ca3a0b863172fe8ba138acd123428a8e7a74de73798e298c4ceb23865ceb2959d95702c0a606256c75b197660d696a56fac93634456c70d4836e5b1440b1029cea1049be9102c40a1099c098c3c92e24d81098c2c12611083ad8c1c0b202987f183ccaea2958bee1f7a0f11b2dd861b2806e0e663031c89d8568ac4520eb44fb39c8ded133c4ce68a84fa6b244cf13384ca67a61e318fa1e18bfcb5a35862fb1b588121f05c1b2d488161f15a4f3228d9a3565a3730c84b167cd9f26939afa1359c1967cd9f268d84ee6b659f312f84c267c62f78bd84ee1309ae18bddb021359c212dbcb6e1b987ed8bcc9821d5882e2ca86be1e75fdb3639fd98bbc72a283806e1b3584f24b984d8bac8fa1c682358b9ca062858d018b8c916204899d8b7c1b204880458b6c91626762d74a488a64a562d3029a25d8b3c8162d2a2ca35688be231899e81687bd8b2cf423d18e9204487be22e899d8b1c92a03781da08d5c7f245882207e5c7b2ab8d0d6adc06e283872a1b258e371f8bca71e582b2bd8a1e2cd520749885864854ef7164858a4814ec33b09afe6a6834660a4ec33b0832e0d7983d3b0d86a0cc9b690fccef63b043d70d683420dc98190f3c3ce6c683de65843cf0f983da63843cb2dd885630843c70f183ce64183ca63643cf0f59ab50f1d9666c783c66f543c30f083ce0fc9abd0f0d9160f098e58b0c01200c81e98afc00e00981e98aecbe678462b701aa2b328782c58abd94633399718aac4460c562a728982c18a8c13a45c5ab70fd9ab58a7c3ba649629b6b083be6d2629763a83ee6d2629363b83ee6d3619f8678cdd713c0ea712c0d60115a4369083be0ec9ae16abc03207d5a436ec83e26ab45031409a426ba84f66795a4313c84ee69045037099a2a1409ac9707dc1e70a9c5e3329c4d707e2927128cc670762933338cc2709628f0ee83b2634628b63f83de6ab61ab28782c1222ca56222619b354a19a86a628743c881e439628301d8045549d522365952589fcd7e3608cae7ae48372af883589ec6467d96277207899d89ccc3e229626f01c88b589ad3923239375899c07201e88a9898c9ca2758b9d897c32232b8a56361625b03881a1542cb1a2c79509895c92220d62532a58b72307624f2e49855857e15e17b624b30ca2472858c7188ecec688e9ea9890c98222d623f7aa8ec606da23b01d81e588dc95625685f188cce261215e232489e217d9c2127d9622f28183917d9df66755c2120a182820869d5573bcb5a73b622b7bd8d81889c14e0568045888c0e20338045887deba2e0cd7a2e08d7d886cd2618c8dbe) (ReplayFast.packedGroup 6 0x8bcc86a262875620b8b6e8bc5f272629f25990c6c222a663f0bc838d98eca821a98ed73998ed5830c75620aa0c1957c65a2e062f38bca55d7b6c9ea7569ed998dccb218e8d8184bc75620ba12d98cc82e320662f20fa12d98ac6da1fe6627096897d7c0cc4a7d29f023356373208a371988e22606460e38388865552c816552661f1b98901986e05a267600f775a00e0115f5729b9f55985c2020728235160c64a1605de77798d79984c6c222d5547208881e551637320495791b4ca1a1b4605f01da371397c8da8174e1b3978e19983c0720af6447072a44501fc932076807d1f0c192068813e20087c18c6c33e8c6660b0a982a2179660704f819d1fec16a2df87f9980c98a1d5a2f22db9d5a25fa5ff8829dd597ecf3a2a19e5e7bb65f71649ee997cc58a15c65ef0839f0597ac46a979c472978c0a60c765df7ed8045976ca1a2858ec5975cc46833652b23d88da2afa5297d6c8327d665d32708b31973c0ee068613b0448ea62678882200a139963c5929635f0f206954d793dfda7939f0d972c63a1a165572c6a5567b765c7044a2e1970cb120fba3c196fc6c21e865bb181a09596dc8461ab87a175dc0f62af9d768735dfb02a9df996ccf2e0449edd820c0de08c491f247a08196bc84a0686447095a44596ac0ea969c1d608c65a321287b11afcc6a1af88b5967cc5a30e5f837e08d4d966c75620c87a9955e5563ae60972c68d4d01fc6ba752a26601f4807201a095953dea295365970ba8cb2198857d964c1be7c6658f29d8cd5962c6ae1cf65633c98ece958658724aa439960c9ea2c9875a0e98b0d868c91a868657f2dea54d1f5c7d62405dff22a9dfe7aa657b2138c217f4c80a7f465772faa0c995ccb7695a6563164a56195bc0fa20d656b32c86528325efb1b6883a7be656703e9d51958ca6e33547672c28765957dd5a25f655b729877a657613f196a13d947d7960fa97d9544e51e54495191b8c6961b865577978d4d915c2ea91565532868a061cd654f32c8662361654b32c866286065472c7877d950ccb235d653f2af8c1594ec3b26ca65372818ac594ccc42351652f32b8d85002c00a38546ef1bb8a61750c83a750652b03d8745837c1a21f78191692c9ae83744cf1339af270584d6692652726e89de31c65238838235947d51231295b5946c3221b98a561ff651727289de32ea449944c9ba2728ac5943c38a76c83998fac9ca1a589d61a6a3e97cbc9127cb650b10f838d941c09205e6503190a18187ec0f287e606301ea06193fcbee35d64fb01c82c986bc83a86b64f701ca1a593cca060e664ef18984b193adb02939c3de65364e30c4831602b8a5d937c0ce0bd8389936c68a19d863237164d71a2867618e8dc57c3c9127c364d349a858a4a364cf28782c9932c8da2378575931c9b22748c7192ecd1a92e5fc718e9fc5930c9b22748c6d723dc862ef9c8d8bde2f669499f612f9a3d92fccb236064bb9029fd992dcc3291b64b31d4880a2d6a4af8b28d6592ac80a267614336fa141822c15282264a736f868576addaa1cf64a328982c9927c2ae142649b6f883da6b161ff311a1fd1f9c98a1b687e5925c63261564931b78a61923cdbe786648b1869fd90f2c3ca3045f1f18e9f1d921c632809648336f863219e647f1918dc5813c742813873d91ecd1a07e6477286a1b191cc6da1d860cf323a0cd7fac81a1a89fea267646f2898c7191ac7f61ff86da2185d6b2638d2675a85f1544cc423119511919c29a14d519f206919d918d25e1629281917c8da237a385916cc462c58d4d915c64a7da64532a58aaa7ae644f6ef8cca700644b1a5886e2405fb724a81ce7ed5d7775d8399911c49e90f644323388ea08d629b8a683e20ec9c016fedd160ef9bf96fbc3ee0ee9bed90fc20206e5f9b2369f99904d8be0f898a18f7c2a60a785797c8c0f2904a3dd7bec7461ce8a0e1b44ce3196a36a7c8a0c9031c9127be40c3077a079000c0c200080c5335ccd622f8ce190ec20e81c5fc31988cb20839fc190dcfc63f2804590ccff63fe80458d6c20a03682358b3c65674c5fff05a883a7ff55df0a795dd758cda28b358e375898e13c1cdb63c1544f513a35978fcc9278f62eb235a2e987bc65e87b642f24692f983ec65283e6373288a3718aeca3e8ae62ab295a2a9810c21e8104eeb1118ee986ec53286e642b1289eb58ebcc8a3575f0b12682b60aca3ad779ccae3299eba7a48d7d1f9c86a77947bf20486d61ef412b25f812a1f9471332c9f09027c09e1c486f1909c2060909e867bf64231d4a2f9907d08a36a90818ffc6921a589ca26e89228ff641b37086896d2db4a90684ea13f9b01906dc6673484f26c7641771984c67345b4b7249b4a1389cd1904c9ca26e8ad28f98ac9903c0ee2b3640b3ce9e5e35064073cea4037979e2d8ffc7361ce80f62b263fb18686858fdcc9a36e9be98f3c8468f363f31a489de26e892a22a8ec60778c718fbc22a2405cff03ea3dd73edcfa2ed9cfd67ec50269584be))) (q (q (ReplayFast.packedGroup 6 0x8c4c2e28c48a7d94bc3168d9a52da07c9821ab879d303e7ca3034c4b3129f2d470cd96470681b3659195a05cca224d9e023428a0a9b9681303e9d4da03c2020729e8d9a3e68e36a8db2567680b0e683960ac82ee803680721688a621767f712f9c55930e7f693068030a982a217e67ff08182799fee7f64e464c393093959fde7f650c8c4e50667f73118c4a50764c33109389672c98e6725e6f0829d35571c9ae97451af9309ff1291d1ae29190ed544cc42311938945ad512571951631395b1291cc4245a40c732280c5290c64e79b470f2908a461c386ce2498ad5782cace2b28ca27824ec32438ec19fcc35e0d19a919fbc4fe6b267eb13484c9705dc1613184f26b35c176bc84da70567e71899d2576ac84e2ad9daa0f547eb1fa81819f8ce8679c9f8a2318d599f7cda2322a75d9f6cca215d667b0838575461c60e99e5123184a36d19fc61219f50ef46190ee7b991219f5de8a7ee806607d616b3288626083857624d9ed67808a0a85a67d326b8a4a31f8d0d6e2c6361a157b35eca4e26e2675b2d687528b2a2fd810de1625ea0417fbdfee27a67139d6a71179acca279a67cf02c83199f2cefa347a3a59f1e74e3ad40db08280da75367c32ca89e99efca0634149ab3468d92356468f1a389a99eec62a0eb67b73268d819ecc4422929d959ddca0e1b3668b9a28db29dd67af2928d160c780ae24067931caa7919ead4f236a94ed9e9c02200481059e8cdaa36793190f4cd9e36a91c503fc02200480fd0f0c3c60f083fa0f498cd071c1aa071449330984919e7c0120b149a715489a59e6c97a0a267972dd9ef684567932838ad11b8c9321b880460368739875c63e87567839e092159e3c1be9bc67834d09ee651e60d3063824a09e4157082815609e407f03c893226086ae788884601f873a0739ffa1b85a5b08ea0d208c5a4769184ee1359c29691da5a12f9a45813e78281388619e2d8861c09cb19e1c6de1d045231489d259e0c92e218677f2828cea31c677b009803205f677736795a1531c1d688954bb52e8db236a94bd52ed4ba36b94c59dcd43636594319dbcdaa9db4fcb0a6829e0e24cdf3fe8fc23f28ff21628cdd379cde6000619f246a19d868cdaa3118c8e8684cdf2468daa2678ebe3b38cde3358c4689a676f311a1a19dacdb250a67670e6838e02683218ccc65e094a02661588fe68a8289269ddae38ca332269849113ec9fa1c0800213e86a59d8c646929675b9d6827d9d7c91a29a9ede3c38cd19d6c24208e8092019a2dd9d5c06a0b2ca120b2673381e80ee77083899b4c87621a81f554acd9e36a95295f1d7ca5d88cc65f164fb261897d8b4e2d208c633781e80ee8b4ddc20e6625f14ca4f9848c086399c04e02f428f27e828e1a98e663835f0b9cca6d171ac12a8485c33897a2d2086828922bc92a22b42f71899c3212685e615b853614e82fa0bd81d231a8c5a0ea89e970cc6267c25c270cea335132c4ca6ba9c321389c25132c4ca6c984be71a44cb12e84ca6c26753719855270b674f3a19e729c7674b00883199d1c936342674331fa3be31c673f023841a0b8673b026837a04267376bf83426a359eb67a84de6c267330f883da0f799659b4e7320faa6d19ccd8e60f99b1d9cbca5e839672b21a887231f67270819f619c8ccb2361671f1f287c6231a0119c6ca062b467172dfa6459c4c2060a15b8718782d66e1670f3498d759c2c7021a95f3b7ce824a90967073268db682467032c283ad844caf68446147851853d9bfd04a8f7c20e328a3dd953deba95366fb5648d9656566f75568d9655761bf028a1bd3c8cc5e2498f213ccc6423cc66f32428865993c256993652b213a52981bccaa81b635b24ca359847c64a84746ab01886a97c2c29a7c25c7f3689c7d83bccb283b5e679829e65940cc9a36ea5019bbcc1e1e48c119bac51e9b9cc3231f601b235a0199b8d19636891899b7cc0a2ff87b12a6ca9a1b78735572d5ca4c666db196a0c99b5ca2631f66c79b1a2e19b4c3ee63666cf3278d119b2cc4e96e66c79008eb99b0c04200781f151bcb4a51b66bf284a6bb01c82cd9adc2f20e566b32a68d119abcaf62cc66ab16a857d9a9ca1631f66a334a8d2e8199d5a3278d0d9a7c69a1a487ad9a6cd1a352669721d887212c66930e881359a3d5a636b95999a2d5aa36895998c7e31e56b8dae568631f368a31d9a1cd964aa668356a8d96569637346c8dae46f551f8dc952a36b951d8dccda23659519574d5ca4c38dae4c655cb3688d964c255535548dae57255535718da2574554b552a372554554b208954999fc8320654f3336f8f3199ecb1a3525f977a0892e7e566772499ead99ce226065666f492858a49b666b23e857d999c81e82d647320ea471948c932948657f349a57d1dfcb221df61478518535998cb461ef66539949179997ca6a2f8665b1eb87b21d5885d995c81246064ff301a4fd994c822462664f12aa43d992cb7637464670a9a465991c16a20c87561fd614b1d5a149) (ReplayFast.packedGroup 6 0x3348c3e31099fa3f848c707f8cbe3748dc618c8f863fa88162758db2246899e3af8ece27289ba3d388c62e788ca08391223a29f226ae9fc29498446944a4c24048b326fe48cb3fa8db22468cbe007804200e89ba00ba4367d58fb203ba4da184a2d22998cdd231c632007804200e802e95aa0ca90d88da23f9f5681c8fb1201ca6629b9cfe3ec470b3ce9e5e46141ff3e68f4a20181fea4a9fa289841ff3e6870a3d288063e08f8607f8d8a354a8c6a4841ff20287523dc902e324a4ae3248b4a3dc88c63df89161b5880a26781fa3ad8ebe24f8e8690888ca04f81fe9c982861958f613dfd03a7fd8f96a358f7d40ecf62410a3e640e502f2319e567e8902d3dcc61a2319fa27cf8f61231c80a2d69d6234688c692ca012186861e428892e9129f3e3dc48c720288be231899e8169f893e0cf8642a9e567e89052898903e42c8b5a1878c9242b8d663d08f463a4811226788ba1f28f8204fa72542bcd9642b50ab3e18816426a8d642a48071c28f9a2018f863f68fea3f49e4a400909e3fe48073d2870a3e68f8673888068b290022d68fba4eb8fd19f8cdc28fec6261a14fab08a8191201e2caa358fda3f590022018e863ad8faa8b85ce3a358f862d18fda3f588063a18eb6738a2e18b2cc9a36da70d758c7528b2a7e23568eb622f899d3d2cf563d39ee63d2509f1d48d1a758470b3e6870a3d3870a00e802e4278f4939dcc9239d63cf3268db68da53af370a8d13e8cb4a3248d5939dcb4a4eb470b3e8a9328fe8f863d786921a689368f3a3ba7eea43a3f5894a02d8fb224588128b887a23af884a39d8fea29c87098fee92ea4c8fa23e1801e010803a00b900290d8c923f48ffa346a93a3fa8dc2a358fd624588128fe81f9a4ecb4a26a8f460449ede3d7a3ce3f56937260a3bda4bcfa2a4b69333e89ce3738a92f7928fd1738d0023eacd963fe4fa33e189d62729fa28988baa738a9227b98fa23658fa9738de56738904e7b98f71738dfa2738a92b4249ee63ea69271848675738dce240da1777b98f61738cc921878b5a8049ce28f39ee64195ce33de8f7e18ba1762119ce1898cc9aa47a2627ac69234228d96424691f3268db680a4f9b3fc90827b98f99427e7267fd817d405c4b217e50134048a6a29d9015404d09e29b90117c8c93290e9f21a46e2768168805872c1629ff5feb260a3f16aec86e1a5892a6724f1f3519e5e3c759eb1999e16087a799140c90a7fa44d7135850213184da67a43c387283c1642d90a6ae83ba63767ef132a9169fb9c15a45c4ca13a9c15a42c01e010803a00b8fd690c8812a426913007804200e802e90d690f7d19e8da42cd9607e6177200881685d8f95a35c84e85d507331999f93e1cf8641c4fdf24a88a93e1cfde7b98f8567ec92aa3544d714099fa13084d66c267570e1a755912cca2264821e912690703981a1642c3de0ec9909a40caf68c24b535618b5253d68ff9a08daa56b68fb28589e9a3dc07214982bd7d7dd4e24c9f5d9baca269ba68f301c82c57d3d8d60ec99017c5c1de7c54ddb7d38dd9865e1960eba8ef27484b1a3ac06a04261730e2a1720e668e7081a87585ee2e21b5a1799f1c8162d2a7c5a38caba30868df187a4b1823cca282368db32a84ae15d616b370a1692e3cb8e3c468d707788b112ae7d612aa7d9a14c1dea145ff7081a2cd7e7c1767e746c71b19ff608c672f899a1b576dddb69cb424709185f9a34c62a1a1452330c85216e2c20e0909b8a5f768cf0828241a32cc9e2a38d116d9c52a8a95a976a59b660ca9af96a5c3520ce9a95841cc228418c1da31c62e1a1628303c9f060368232080a2819c2c0569c260ef18ea4be2daa0eda30cd8a87b68bf362a5c9a2ec92634468b7307a8b32128b3da2bc35a6da490f2438865a2ae7f260e64a718ca4a5849cc9a9eda12635e68a7116a3651b1c0761b162f3260a2f1a28c3168d78312272800e75568672008c1d3b5ca062f98b3110bc0861c080be87c89a1061c42e02381860508dfa3854a7b27e86fa2ee86a63b58a79540e866540689f24a8ec5269c1aa26942e70228a360d382e5a26c98289b406f01ba0e9a25c13a46968931dc9199a23c13a439688b2748c7da21e4c62cf51ab04e91a9a20ced6268687f2748b3d224ddc214aa87a31fa742224a265a1ec52a86d687703b8e99a1ccb3a22c6387083a385a1bcd8a1a1686b370868589bc07a89b4e8f7f789013a2ccb215f47c31b587521f04e4b03b8191158ce8a3a38a8639285622195ef32d69ef19f1e7c680f68673659505a18cc8a80461d3183a1d1804e2e22d68eb63a19e724ebe0121ef52834eb9281a17cc9a809685b0589f667528191a15cc9a80a6853319a675a13c6560a1684b2b0a82da11c9367ce684303a823d54cc06a08c53af4eb9ee654c60d30819e868349efda0fc3ee61f683b24b8d119d6c80a9d668370809e8da0cc976256a5b5a0bc92e1d1625f289a25da0ac9021c68241a09c2a60a7856d9c2c9fa9c268230948d2619785f1)) (q (ReplayFast.packedGroup 6 0x5cd97165c29c272faa14d5cdc8e623a9735105c416709543f0ee81f22c082a223988ea68a9dc616e854250f97373ba85ae15d543f5cd838e43283de8ed943e591841a5a2543f5a2887221b88e623a8516285969a15e9ff22d9855250f5dc70f783e65aa573721c886e84657332ba9ff1017c05e016965d5cbc36e5a8572b147850e5e5572328c836e3329dc55c7ca561168321583cb122ba960d5b8c37a5f756930ce855228e82dd599c33a15482dd583c87221b829e295831a27a82b61508a165b255e35bc971214a968910dc87221a8a0a8d241f310d969207ca38e10d96925c881f25b89736578972a5cb886a23988ce5c78d0e0db8cca5839732149966621f90ee52c80ee4be560f10d96925838a1e916573310d969207c971b01a82cd5b8c87221a8a2614a8c7d578c86a10d969276081f228a972e01a972223988ea2339fbe0b1a87a143837a03d9736343971e5c6857a5b89177332855245d41f307c971d13ec77a13e41f3583a4ae10d96927ef95e292ba44a5cb84365a4972207c966623388ea08f836a238972a1d084fa1c0877a493973213da2625cd64af912972e10d96925c881f259988ce23a823e21a88e2239852a5cd8d0e33292fa21f972a8189d821d1960e1e4a45b0fb9731912d5e210d96925c881f259988ce23a823e0da886a583a44a0df920e916852a5cd887e2ce9729916c4363cd969107cc86a21d88ea233807214981f1912d6e2022804e0da972202e8de2912a45a5c684c2269645b21c887623988ea9aa84b1912c36a5c884365a484b614389a65c6643776ba3195c8d7220f9960d908c8ea233824107cc24207c4a8328da73d27fc9fe0cd8a362a063f32818c022b3631b107a319840ca3e84063eb28387395fad7ea9a0428f1c0828d840c87221b8a0684063e702180bd209c06609044370f7960d0b6c08e10d82d917ac6a617a88258f4c6fe1dc913e2af91998f2c3b665963c70fa83be6419dc262963c3970a3c20ee9bbd6afe3c60f783ee0ee9abd8f1d8ce63983b264558cf0ef83e263363b70f783ee5b2635713ca7f5898ca169ca617726b89b22e657eb32fa1755f1d7c65fa8cce5dc6177367a8fd35cc8f635c87ed705c6fea24417b0498179132e17670584c985de7ea9fb60f7176a3d177accaa77a5f4f7d383de0ee9ab140dc25283d472f246872e8014fbb40da1763ee613b349a55d0a3c0560a344fb01584f9838cdb29d7606f013a355816c846a414e8b0838e893b5caea3b56007363a00580dc06a9ce5fc330aa77d7e5e3ea07f476704c87657e2c1329c04f232608f217d5e3b607f5f238f281fd7bac44276589c28c25d6b84d9f95748c90a84e430fa09830d73fc9128384b872e1a63573ac25a75a5ce3363a4b9369cda69164ba718b8ba5720cd9678b458332d858170fc98296d5bfb14980720795b6b3278a4a6fa5a9b26b89c63278a9ea2e8c7d69bc30615f58c334aa06d62bc45e73a58ab16f8af961ac982990583f6c083ee6355837708855e71c514b45298360db836a60f583745298360dc9b69452c33a0cf834261a50cb432832a0cea735432d0ca0d4a8ad432da8e0db9a9942cc99225f88ea09f50af26ca88942ad8a20fb99f5428c2a2004803a0499d55426dc3e69b84c2720509762b98c213198a941dcca237150534528d9645150434f5903f4f28c424f4503b18b8166884502f24da055404c90a796500307d80460828f093fec61200789d6277803a26e862685f849a8fc85e631b853a0b1a4560eb4fb3184a4d9201c6321a1467f36a8d9e43241ff19f88067b981fd3e5c9427bb4f873b1853222a4f83146851e22d41ff18b81fe32f9eca2378f8218b9e5607fa9262778cbe26e8c6e007804212ca6c20b384d63da4f83a498f7f1a4801e01081e694988b13d8c612338c62e19d480719f81fe2648cbe33888063de820624a9e56945480707f8f7e2778cbe26e8c6e3388dca20190764228c423d890367fd8f793dfcce24244f633e189d627284022d68baa7484ce3094880607f8cbe1a4869600e802e1979ee20a088de23f813e80a9eb23388dd22d18bfa05f8bf22fa873696881fe2468f62426a6193dcc65e094a03633848c72319eb13d8cf86426a1e61f286d6425480707f8cbe36288068f18cdf80a88c723f9ee1201c1fe3678daaa3090c919fc1fe19f8daa3fe467f3fe8f862018f5e3d88cde4008042007802e00e88c690d81fe246899e3af8ece9758fc23f48dbe18c867d3d8c8123d3a3e63f54cdf07f8042007802e00e88c690d8c8e3d788062468f863fe8d1a3378fba187a90a8f98f4d337c8c607f8042007802e00ea4363f48ffa24688ca3f0893f1629ee9232c62aa4948c73f481fe201a48e4008d9e3d7891a3fe8d1a8db86123f09eea79685923f88f4e9618fb1201cf5e2318f863fa881607f8db224688064008ffa1cba01d201cfea201891a007804200e802e786a436323899e3af8ece23248c72318f5d201ca6a2018fd5232cffa2468cbe1a48cde) (ReplayFast.packedGroup 6 0x5fc12605f54af263898a2e854a32609f25525c92624054932609fa5522c92e1ce548707f8b9e8878b95512c37e62b54472879dc1485cc6a7aa520f242a42d40ac4420644ee33478d227a8a2293b7e41670b4ed331191f13abe3ea2b54e0f0a782a211a4dff3478d227a4a229355e086289a7652b8db0e1309aed0bec2fa15f4a93070929d28bc012800486f36e86851b4e5da3048a0e2828ec5150c9f22b88a7e3ab8b5d124c08e28d841a8c4435b2899eb9071c92a77f405f01c82c9016ca1e88b400b1738675001c006017835a00283ba07c83de8ed96d22bd805a28182da12496b60718a962cc44930b68a4a5a2886a8bb95da0a2e31a0228e1637a80b9071c2da2818af61a7902a2cc8966238894e3008a921fb96ba1e894922049485016c3ba07c80068ed8af600283de5b4965e0d682a2259887221b88e2239894e5b08bbe01681c612489ea08f8a621e89eea0a2964610a944a2129135124c3de00183ba07c800a0d6a3b601681c65ad96d25b08bbe597886a28596d621f94ae2ca813a525428b07196b65b496c22ef8af60a8896a259887221b886a23888e67ba843e1ff964636196b20a289ea28596d621f94ae52894b61ee8d565ae8c065b6428b23a9eea25b843e0a296462bd89ae4cd87ba5ae823e2cc8c0621290525b6423f2bd8b3d071caf65b482a225b896621c886e23888e623a8a1a27a8a627ba87fe591842a071843e0a293361ee96ba1e48b3d071deea591886a3b894461b487ba1e496b9016c3de00183ba07ca3b6771800a16e8af60a8887221b805aa3e8541016d6d20e3a902591842a5a888e20bca03218485ae16e96b25a6854e536400700283ba07c88e223988ce071800608f805a0f994665e3978235e8bbe29882f2a40837a594a44210a90d248e92360658c06a32405b08f8006071835a00283ba07c88e223983e65198b3a59b978e5e08a1e35e977e0168bbe0b18a6201a9eea57b842e594423f00181c60d6800a0ee81f225b896a21a88e223988ce08f83e65198b3a59b97822878d7a5df82c6298806a3b895ee9e1843e1c085ee522887e5ca423f0ad8cbe21c886a31b800607183e65e097563329795001c1c600283ba07c896e23888e623a88ce14a83ee0018a2e35e8dfe298a9020de823e18485ae1244a2f28b97c137fc96e23888e623a88ce2878d7a0b18a6201a8ee27ba823e10f8612124c28a47640070fb88ce071852a2398d0e0d6886a23a80062ce94b206a8a1e0b1806a08f921506ad67e5f6887e5ee40070fb852a0ee81f216e81c60d6800a12d8dfe5f0967e5f497465f6976a06a8c2627d97223b48ede76b8e3237a8492001854a5c28eee0de965a81b95f937fc2b623381c614a88e634383ba07c800a23888ea2bd8d7a298a9020de823e8538b3e85b90f528bd7da3329769071c35a0ee81f212d8a2e53785ba14aa38e0fb88ce23a823e383886a59f95fa5ee97465f6976a016887e071920e37f837e2699709578c41e5a454df28b94670f994dd28bca120ee81f2259894e2bd8d7a28b8a963008b3a1e88b3d28bc3ba1aae14e07c435b0d6833a0fb976a0d6833e0ca833a0c996a28ad95e50d6c35a0c983ba07c966228b82aa0f983ee2ce96f2578970a5bf85ba2bd8a1e5b986aa5ba4a2f0d6968a0d496e90d6c3ba07c8a2e0d68a4a8ed82db0a8887221b82d940ac76a1dc877a5ae96ca3008af6763435b28b835a5cb96c10d6c3520d6976128bc3260ee81f228b8d7a0f9902a5b8809a10f831e51994df0fb9785519c8e623a943f16e857540ac3ba07c8a2e35e902a0fb95f940ac3ba07c8a2e35e836a38dc3ee5da4e0f259886a253a062760871e1ea4d7b0a8887221b8af628789e928bca4a28b836a0dc976128bca4a28b95f60db95e528bc326166c9ae8e242db2bd9f510b4c4465f741170d08a81002c11600283de5a841170ee81f20a88b0228b800a12d966a5d881165d683e65d585ba14a9a2a5cd973a5dc964e5ba81aa15783422a09d7a12441170ee81f200285ae0f99755002c3ba07c8b020a888e623a943e0aa83e60fb9a2a28b82d211383ae16b85ce008811659b978659497825cf960e016836e0a581aa5bc857a106808e2a0855240a80090b4d43e25b896a0b4852a7a542d30ee81f20a88b0250f8a2e68a83ee0f984b623988ce5378d7a343833a16682da0b44a2f21c886e28f8a1227a42db16682a228b94665e1965a59f97da16e82da5d18e0e06a8e3612454670a8a1025198cca70997c5519c2a28409c265f24a2f5eb97aa332a1025e9459b154855a5de85ba5d042d323988ea0b4857e0ce84b621c886e519859a0ad8e4e27a9dae28b84169cf965535ec8e623a83ba07c943e0f983ee53782d215f88ce3628d0a35e97965de867a331855a54d4d7b25a88e63628d7a2338d0a18497e9537da2a0aa82a221c886e23988ea233a11a16e97165cd857636295e25b996fa5c28d0a331854e8408a1e5c08bd64a0964a1088b66537611b14f96f21268ee95c5c5ba)))) (q (q (q (ReplayFast.packedGroup 6 0x1828c463c760db03c9f5d811c6369f65e17264a3de8eea84556ec95625c87a137fc0f290346671998dfe78555b756e8da236595b512ac20e12a5ec76d390c94cec63a21b4ce33689e3d32ac75e096814e9a442bb33882ba4ce8ca9558cb269f0533b7fd93c932accaa79593c932accaa53993ca4ce9e2a565533b43b958e367952e323a72605995768049f7a5534cab53993ca32a90ed3f8d3622d3941532ae8e611d94710c0ca122898d0d0aecce24b39ee67b1820e189a826811933a3f8956212686129119e9a0c0857616083a20e98caa27a804607582ba14d55637b9941a4e29f52507a4c218290ee97b93de558a5ee4f7a48e9c594229b1940581bc7fe07f533b4b38ce28119ec67b993624489ee65079f5250690ee7b995124e2a5ee4f7933a508a48e558d4167b78eba797a5b94ced38a1829512246a5f6720933a3c6a43a79c88d6558a005811dec6800c6267b5c20e79a84a97b1dee67b1a0025088632a499ee650793aa5068c8e2469ed64e29512162860a15ca4a62c6941580ec7562e4a0469b660037b59ee680093a980cc84294f60037b9941a246941e24fa0024d8862aa499389800d0ee7b9941e346941a2468c9218781fa200847697393397b1dee679294223559ed67b993aa50794161c2936234690ee4618f1a3cb9e720448fa27b794067b193dd1c2cd1a1c29e3d7e9c6129064d573708936a329ee64eb90ee4d8a41a11d933a2ae80ee355a2d17b5dee67b59f535078daa5065ed77b99e4a5089ee6365941d570cb5a80155bf205a74d558cb462d38b5a505a6325014ce33388f8b79591e9338cce23e252fb3268d854adc8fe2378aba343525b23e82853e3e05a7d94ce34a7861233891e93e2c1ee4b395624a7925a4bf927e3e293027928c764be8c461629a5609799513e2cc923e38f8a47a825218b90ee7d9a1e240e923281692e280492b5558cd8a55893f2337a6f94fcd5624fc8d8a87b9301558d3f255855b356f8dae36a95b156fd5b636c95bd56ed5ba36b95c1558d1fa4769e4a92991f236a8db256d53f336592fd4b3d5624fc9ee64b354df3498252264865e80a94de615564b03c96497afe5c63d15e971d9a0f5779c1da8205dcb899a03975ec76625f5d4f432914a01aa4cd739e6864ab5c9b365948171cc16620f819971ac95a17d5c5f323a19d70adc2a0f683de65b5c2b6c983e663a5b0f6bb9ae20f8a3556bbc4be131a295579d5e670a9aee13c9c5d5c0d7026285ae363483ee6b855e75799b0e1369c99713e28e8a25c37690973a13096c170bdf4e12f84c65d05c270d08a831069d9e2a05be70228a3687d4cc327d8cc21245bdf23588da2985bd76f6842a670442f015842d647c69a6474edb3b684856f1ccce6ee5bc30ee83e66f45b730df9b716eddbb66f883e66485bb70ee83b665c5b73292a5e16d3dbb66d3a37a0d4832a6dc5bb76c3836a0ce98328de9aa96e8db4e6c3836a60c5b4f0d5835261b5b2b92683b694e5ac71a5869a1fb81fd6b0dac20f983ea6535ac365183ee7195ab31279dc92dfc6961a681fe20f87ee68a8b7e7e287f16abc1260665a473048eea0e3591f1a598de07f58ef64783da0f998ed647d9720f79b295c9d72665b83ba6f757270f983b6647562758997260f99611589c3ba0ed962567fd9fe69183ba8f25a4767f9bd60f9991567fc3ea0fb83be641572f67fa1a55b0d6c20ec972d682c41a6d659ff01a8191637c83e1fc582f08081f5601c22e9b4a3ed5fdc02600381f55f4c0726af57cb6b283e270857c70afa8f682057c3368a2755eec06a8e3a1b634157af01a837a0af57ab5ea9a0e6f084de6e857ab5ea9a221309bb55eac4f61319a095e9c4c65de57830fb98a55ded91e0fb9c015dcc3ba0ef98bd5dbe1a68f0576b9cb8ec55d8dc3671c84c6739575b0ec83be6d357470ec83de648573b7af97395d0d8ea0ee9ac15cedab20ef9b015cbd6c20ef99f50fdc3f65cb96052b8da462b899fd5cdc3e264e84be653572f0f8974a12f976d0fde3960fd83ee5b343f712f83f65d2572b0049aad5a6c4c65a6572363b83ba6b157170fb9b015c0c3ba67856ff2849dc15bed6fa6cb83b26f956fb0efa2055badbc60ee99555b9c37e3cd56d301a82bd5b2c9367b556c368783e267856b75ad83e20fb97f55add82e0f798055acd97a0f898dd380e2920f883de6684caf323a0e12b2de4a18c8aca3808cae83256a32848ac92e2cb8a32ba6d95a2ca4a5f796893a2c63a3a25693326a8395a2c20e7ee9d4e2b5566b0778231347cd1e30a8d85598ca5e5f755cb36b95c930dcd1a901a3ad17cc5e630d85f1533cdae533565f8d4931d0c0c49a0c0856d596c9822498ec5595c1c22195653260a0d9593cd26779564b24c9fa9591c0ee9cc838a2848395583cdbe3068c222daa79157ec00e0aca1712f8dc4e08c48c326a88c22f855f734985f957bddb615e55e712f84c66d555db0eb9f8a9894ab32ac9d2d537c8e671a54b78198d0540dc65e40d54b3147a4a1) (ReplayFast.packedGroup 6 0x71bc36a71b5f732929f71360c7de82c466b19a8b7a360674f9e29cc99cfd11644a8a6a449673b1a291d99cdc9b62748b318c8e3224f067334ca858e4e7622b4a78c424a9475b1d6a7ba88a672f0588ef19c8c13a659670399193c19b1c98288e66c32279da19aad43685694319a4e5da84a5aab0cf9aa95c5c3de5c566875b482be01c823152ad4aa798668326da87d99edf8a83d665f0808f09993c2ae1648509990c92a7efa72ea275a6f32d9a6d98cc61e81a65ff20c875697f9f25989e6264c28b224b466272c68b1e4b6618b313a18a4c4661f474a15a47d661b3289d25085e23e88e82169f641c724a81c67aa661316c85be15d65f38a08739977c0f2064557b55e8b4e2d294e155ed57a2d694e9971c756a0765c3370a08d8d2c86a8d2550f2d38b5a54365b71878c35312c58a3125f970f79af10beccb60be4e1b5f781952d7c1fe059991e7e54ae72b9808a28e84320b8c2e23868b5d962e2c6977658326088ad95bdeae761655f346918556fcb4a56f47171c58ac5951cdd233791d994fcbfa06541e307889829845f2f06f9f2d94ec912310958d949c61a7cf479f558879d78cc65278c4c4b0708c49758c80a7584c0f36d8c0d92be4ae9fe5c7b3189c79633c3ee633472f36a872d269c4c226953f334993f148ccdba48c634334aa3415cccbea5cc64b7147a4b58fbc92a8fb65172da8b622dd81fe27a65133f2a809933c932a0a57b7271a7d11c3c9ae1c357b35ed97b176ac32676a600f982a00d39dcda239d62831a4a281303dac630364c3245a919269c3462694893289889192ec29ea284187047818592cca16a2160ef36fa0ed92bccbe93041c730c81c52d9dd5a2d9a581926c25a1d79ed9922c2067c5646b19a8b8186bc16286ba859916c1e261a611f0baa11e752a2660e2644b073a64d2d0c84a2d0643f2628cb698747db1f689011b8c75e78886ae21081ce1b8642f7ae8d8582ec20682e4ee31a5869a81b4b833b88b817a4c6ae1ec4d0336d8c9a3408c527a4a2c990addd68c45d8b03d9d898d4e08a7505f8f3268db67e3507324d8c66077a85241c82327e6a351905cc02068640f07f883e6b14d032498c5e2a98d016adcc666ad5f772ad9f75901defe98863ef07698698fac9829cb63cb71ea3ad6addf466ad63af90a93634d8a6d98e9de9e82163871118ba974ee77a74e5ab731981de41ca8527819ab634163572dda3a58d4dab6343634b297a31321a8f222609fef7569fed881c84288162d31ae88b18a5c162750629394a9df18a3c0f6a12628b8f7a3ba3c2622f073a43d889c7f207f583760d9b6d1adc6b622c62072ada58986bc29e0a884652a6c8462a6616b2298acd84adda22cc60e707fa225805c93295b5f7703c884ea0b52b703b92b63a6543f16b943d38adec238a5f5b287a7655fbc9a2000e1f200055ef059a725092c206264893690995ee09297ed7d4cca299e5f37070925d7bec20a03282411acc7b21ea86b28055ea3328a385798c902297a7cd05dc1763f85e17070926957bc20624d8ca27859e8a9f59f7a21d81b657b5de33429de234455b70b59b9d56cde56476558f7dd8865562cca2083a81615d55132afa579537c50e6af54232dd9f352aac9ae2aaa7651c4c1d6a10421f0878711507e79e0eb541b0709221501d4067ac4d833608d7e23fa799505e02a501c65e23f82854fcc65e09485f94f7c9fa12453ab0098202839538b263a3de8ee8f0529eca3229e53632e481fe7a853037aea07509ec96e09e52ff5a285794aec8124ae51eb0599f5904ac98604a509f2e4a6d9093c24e05c8045366cd9a09f9589366c27e366958d3f8c206a134d9b09f8fe25658d9a0ae891a89d8eb679c909e53993ca3389e5654b509f0fc9ff62304fe30fc827e78a93c9355c65e88448c309f93c90fcd29e09fc3f209f88c285a8d55230d0ee09f9ee623093aa506891a7d4941e0fca2064b3a1fa4f7881a8b68eb63af9e723b3a5d64e2861292986769229421230c27e0fca2064b3a48e43b9ee6507942234686267d4941a97b912219d93de54485fe2069e628b644ab24c80f27be43f343b91ea09f9ee688192ce23083f2505941e4e293aa2c5860a12a9e4a508909e3468c925018d4a3c68f2e79c811226a9ede3f8927e4f744ab4e2941e506a4c22468c8e97c43f388192ce09f88c247a9ee6189a5ee12a92f6349a7222d1941650793de5068b162079ede0fca65d230d1ea7b98612448a3e2505941e4ea93622c5881e4bf94224278d1a3f88c92187940671f88c24f78a6659252ff184863219d52f7371a3f94b8c0de969527f03ca1ad48ccc9a84a427f4fc827d47ad5b279295b53e2cc92a37485b91a885909fe2064b3898647a8f8a4bf927e09f92324bd427f43b862e09489924b3a21209f903a23a92e24279302349812a23152335379302324a22e48ca8de4b8903a43b622f094a1e243b54df36f94dd88ac97225d85ed887c13a95162071da82b987dc62ea1a61ef3418c9631f611b)) (q (ReplayFast.packedGroup 6 0x2ea9e055a9e092739547b0a38ad22fd8a562de9e1a0c54bf70a38ad20b48c2267f947a20f9a090b4c2d20a3837e7c242d32b48bf60a398ae67f82d28aa81966824ad30a38c1230699fe7c2837e28496a6682884e759828e7c2837e2928a126a48ad1759c37e2928a122b4a37a9d5a0367a285325b25a930a39f0a670dce624d8a120df82c600380727dba3815a9e7b23b88a4a0a79eba593a54210fa391222de1a222556b8ab9961559ca4a34e80b278255138aa9e1d524de0204353df295a74a85451bf26b89b267083192f7e30e34447cf7809b6a0c8476f67a91d9124dbd69f29a090a3e3e60a39b7e0fb98f1113dd9e8c643c79ee86810a3c68a0a3432b9148d750a3c32a0a39f0a9a383c60e19a9a8c78c9a6fa92a10f1c28e9a39f0a67f83c60ca844e9e19a9a9bd8b0228f8aae12490c221c89de9f6a31e5a9a1269fa87ce83d898620c83c9113c28e9a39f0a67f83c60ca876e0e5907e2a78aae2b0918a8c7a1264c0844e7598832524476f0a3a68e0ca8bde0e5956641f9f0a0f18a9e2ab8ac2761876e214a31e8379301124cc9a8c743cb36b91910a3c32a0c98bae67f9f0a0f2951246f8cbe2aea8e2304884a761828e06384920fb9cc267493de72b428f68a828d46fc3ca7c28bae0ca832646f8386308884a06384926b083ee04e956a73051bf0ca9e6e0e5428f6a491be0fb813a73099d272b841a0a35a9365899665ff9a926565e6f0ca83ca2eb83260688bf679b83ee7e19cce76b841e88c5e6f9f39d9e79b5f8779b91be0fba31a7335e6f5ffa31a65a43cb7c299fe0f1832a79b8c223048b026f5a08628983ca20b81fe27cdec282490dd0f2df0a6f5a0862898c1267f8b020f183ca3d59ec10f2de820f244936589966626a2ae27c849155accce55a43cb0f29a0979bde6e0ca42e302282e179bcaba6f55e07505911174dde0623f9be9718c702a20a7096bcca3e1f79d650cac32a8f940970259d3561ec28e72c4efb01aa4a10cac32a3be987a6a6947652e94be8fd921161ed87a906832a68b920a78a93296a4c9f21c080566f954cb8d88daa5324efb0ca8efa1a2a3053bec32a61e9af26a4868a68b8efa7c25af361e832a0f19af2903a7ca6dec68a68b5af30ca9a91451d14236a91456a4c68a44e587b0ca868a28e435333a8cfa7e19e6d0d0c3420cf98790cac32a0d49b7a0db9b610d4e3a20caa38e0d4432b6a4832a0d0833a718a38e6bc5a930cfa79d0d4da920d49b619fbc08a39943470d19c651fcdf8a2e89e1e68a87f1864c2c20af89b28646723249892e7605dbf2559dbd8e1c232476609b256a0998dccb229c8556f55b8daa55a54cf263806a8e19e6d52fd4ce52f63078c19475573d4763689481554d552573466b19a9111782c0ae78254cf36894cd8c1cdae51f62ab786a2a9043cd1224b810d39aca1239a5867326a70d608d30a36a9305554cdb2554573f154973d294cdb28dc47f329487f10ccc332a2a9b610ccd8220cca7f26bc5823608832e6195cab68ba7b628e5c9b1d5a3056c6e01aa12435b0a683590d9e7ee0d99c620cb9b1961cdc9a72a870661c5c9b1be86fe61e5a2f726947d67bc3766b384c267b437712f84ee68b43670d0a7ed0d7c35e6c698220dd9af10d7c3660d7836261e43677188366619655b0c5831226b800e0b1443365a98f210c99051dbc76e72ea55a659435b326a076341a01a29883598e6c3120c580228e6549721a94959fbdb7a6a483626d8655b1dc9cad1dbe55a1dd876e65667eb2c08a3e284a7ea2e7549352487b10f1c29a0a883c59facb9207f82a2113a1257a5c0220048109524dd865249d813bec29a7c88b76326898e2a98ab63be964e21c99fe9f69d8296889867a567db3149e25855ca3e2938d112f7d18a2f38bde6a6a15672e66f72f38bde72e639f1a2a31d6a6cbce2f59cc1456da9a34151574568d9645563873269e8180ad0fe36590f91a8e6f61a8a6f93a3c9923a35a0ba069191670c0220eb59bf7868ee9060e02a060440768299c210199bd682c40e682580b602840e6125b270e38a569d959b76a499b66c68cc26c9547b2c08a568e151bb01aa39d088c22215e4a3b51f8daa51e42e328e82e146dd1ba36591b59f4c8e625a8d75454d15236a9155530cd9e50e54bf53094bd9f3d96a10798f192fc66292f55730019621470d56e365957146fe83e5ff43d30f491c246f6203880931179bc106043893679b67c30dc833e6de63a38e8983a9e7c33a61963a30cf836a6d855cf8e88daa36795cd46cd1b636a91b159bd7965df887e59b5bd74648daa46356f75bd94f1675d9d661e836a71859d70dc836e61954c336594c1104dbd6104840e675606f1a5a06d467c702467679b10f86799e4c2a275667872f38bc273342d328f83820b4677f7868b999decc027a9675f11694852eaca562c087de2229e1a2ea63e765c83ee73561f32f68a8182cd88672ca78a46751a72fba049467c05627ea3e687ca329466d19a207919d466d1a62089199) (ReplayFast.packedGroup 6 0x3b689fa2688a7e1c08a3262047631d8995924ed9460ee9bb91d8c3ba6f243330d0828e2f989f20e680ee0cc8b7a6c999ea9ce440f673840e6f443330a383422fb8be60608a562ba991e0a78e8e2b6868a5faa3a68218baa7b0a01a3449bea24ea10630c8c526378762237839a25d83328884e8f0a383422fb8182111893a87149f30d0828e0608bee24ec37a06743430d0863b8e7868a52644a7004803231981e9101cbaa4c043438e781820a38aea0d089f29a34367295829e2e4a75d0d0ca562ba867a116863a2e7971e026a67e2cb9d8e7d6433307b81b90b8c8d623da2e5060c2e20a396922f981820d9838e10141830a38a1e060806a0b1828e0b896922fb83320a68a1e2da9f56060806a1298aea1a282ce8e99bd5060d6920a382e22f983420608392101c332129913a7929145060c28e0b896922fb83322de829a2ba9f562879ef61298b76060828e28782e25a48be60d084a60cc8b7a2ba893a44d941e101493b0b8828e3a39691129d83a0cc82e25a48b762de96aa02484a624ea1c5129c28e28784a68e298393a3cbe60e544a70cc82e25a48b762de828e2f996aa129839287180ce24ec1263378189129d6aa1a296920cc828e0b88bee7d58b6a2ba829a2879ef67aea51621c983a03d80ee0389da6869a3a6476814a8888e8e129a59e24e583b5a4828e0b88bee06856ab5a4828e0b88bee06656a78128a1e87143cb0f291895a4c68a9a3828e0b88aea27c568b3a691d957ae05644454879199e9d46dcaea0a68a1e52143330cca39d0d6c35a46d55cf72d98761c09ca50ccc68a0cc556f0ee995d516dbd20ee9961515d45636594590ccc3320a382e22ba9a2a55ba1c60a68a1e01aa1a65faa92238a8936739556f0b8828e2f983420e59a2d0ccc28e0cc8a1e0a682e22fb8cc22ba97ea7b0956e5bd84065a9941d55bd7ea0a38332287829a0b88bee3308aea2dc956e01aa1a68e982c555bc2e20a383322ba8a1e2cfa16e682547b3659085330c6961a6a2250ccc28e0b88be60e382e20a38be60d99a2d0b8c68a0b8828e330a14e0b8828e3308a1e51e8331330ccc20cc949b619a68d330c3320b8828e33081265334cc3330828e0b883320a88af63b8838e0caca060ca547b51ea2ca907547b2bd82a251e4cc30a382e20cc8af60a894ce00e8126526956e28ea7ca330a8b555bc366559cc0206654cf84f8ef1526c3328b29bd50ccc68a0cca31d330c3ce2b78a1670a8cc20f799b527ccbaa2cc43330cc828e0b88af65268a1e307a8b227c549f8b391d927cc68a52782e20a3949a2878af60a897eaa4889f1527c2e20a3949a2878af6507a1320cc949a0a38a1e0b1806a0d09139040c022040549b0cc838e5264cc363c8cc2626549b0cc83666de47d32ea8b3d0f1c7d21d943330b8828e0cc949a853828e8e38af63009ac652797ea0f4a16e04983c5527ca062bd82a22ae8a8e7b0a1aa27a9e9e8d0549b0a382e22bd8a062cf43331a2833146cd49e36594990ccc3328c750bf7fd91110ccd7ea0cc828e0b882a242f94ce0a395ea2bd82a22818c026b19ec22a382da2ad8b3e46c89366ab82a27bf8ef299193a9533cc026b1849146cc19a47681269cb43331a2833135cd6aa0f796210cccd720cc838a5734d7335c83320a38c020688aba41450bf2ae9a2d35cc38a0cc94c92fdd0ba36590bd0d6cda22fd42e31a282e20a3a1c6287835a8c7898e9f4a076255897a84a4bdf01a8bdd0d6e1c635c82e20a691b2533a40e9f28359533e07625c8c9a9f4806a53383869c1835a5a4a02e81b51b38718d720b8828e46c9566063a38e30755678ad806a024944a341a1ba8279ce5512caba2ad810535ccd720b8900f619a31d35cc2e28718d720d0839640351b3101846e5bd500f68b900e0d64d730b8828e8718a1e0a68aba3008a8e6b193028e89a2d2b7cbc22f59cc50d0c3422b74ae794d89c27a94a5329491b10b8c68a0b8a68d2b7e7c260e443362c995a21f996d0b8c68a2eb828e8718a1e5fa8d5235c83265129566903956e307818e2128ae62cf84320ee8ade0b8556f0c98d522eb8a1e0a683860ca8ade10c8ae60ee82e36d69bda0b898492b9d96a63c99062b997fd559d7ea0a3a1c6287829a90784329eaa46a444547b7bda70d35ce1c60a39bd628e8a1e0b1806a9058c1e7e4884a04e956d10cc4320ee94791b9c7ee35c86e6845547b6d6841e6f6544b101846e9ea432b7bd832939acaba0e34bf736b91c52eaca169ef428f0a3a3e5222ca12559a3910b4cc2a91b428f1a28bf60b4828e0a7888a9e19a9a9bd9f0a0df944a284a68e39a883a8c781fe849845aa29968a1db488b51e82d20a38baa619888a50593cd51ec2d28c74bf70a399fe7c2947a6a4868a2fd5d9f8aaa4956a4e7866a6837e8aa547b0b4828e67f8c229e1868a4624c2329584467874bf70b491892eac2d29a34ad31898ee90b4c68a0a38ad20b48c2251e8bf62de9a9267f8baa7c29d670de81916a4cad22fd8b7a0b48c220a399fe))) (q (q (ReplayFast.packedGroup 6 0x871405b02b868a1039cca0169cbe2f68196462405b02b840e732988667680860c9828e0169cda2ef842a82c848628687923898df20f29be20478141016c05a1018341016c0ae1039cca62199da0c9828e6e0805a1068a8287c8bbe72f9cda043a049104c0ae63b440f0a383422bd9ea5101d9be30843cb75f828d0d0c0ae6ed4333621997263ba1222cea789040c41e04042eb02b9a2a6ed41831149bb5043c76a1e49879040cbc611340af06080ae0a3810204382ea0cc859a76542eb06080ae110a1c6040828e8ad810f06080ae04080a60438d3a76589ca26ba35e1a2829e0ba83ca19999d60d08a390f2c18202b8102029810e34e868a2aa42eb040818202b80a60438d3a1a299d68c1410f043868a06080ae04098ae92f844287197ea1159caa67099d5043c0ae060844287181020a38a1e029a38297889ca0a784562e0868a2b6810306080ae0a383ca04080ae06083320a3410304384ae10181820df828e287810e04080ae029868a5fa82ea307884a2cf89c22bba5420c84407104810f0a3818202b810e0f2c37a0cce902871410f0438aba0cc818202b80a604087ce1a290dd0d9d87257343330a3818202b810e2aea9022ea868a04080a60a782ea307a40e212884e1b287620cc8b3e24989c282383210cccbaa2cf89c210186a247042eb06080ae0a3a0f2068410f04081820a383ca04080ae1a2810e943a39e7eea042476410f1a281820a3837e8e7810e2eaa5d1043c28e2ea81820a79dda2b7907e101410302b818211082ea02b81821178456040810e9a3829e0a383320e68a063009ac62e097e90cce68e060829e0a38a1e5faa41e593410f06080ae11784569ed81020439a09040c18204080ad043c18202b84420ba816a07f84560a7828e0438b82287a4f1043c18202b84420ba810e04097e90bac37a871410f06080ae115845e9ed8102058810e0e68d068c7a1ba82791d9043c2ea1109b728714103115868102bc0ae0d98182040979a043833278697e90ccc18202b836604097de296809a34e979a0cc9491043c18202b836604097de295979a0cca6360f497de296809a34e87ce043410302b83660608492040868a5fa9e1a0e0837a9d98a5a9c3410302b81820dea1c60a381820cc836602b840e1248ee202683821f3829e2bd8e8e0408ef1124c33212484af1a29bd5124c28e1038bee330818202b83820d9837a6c98a560cc829e821a08e8419e1a12ba4ca1899a09103c40e104c68a9a3440f0a381820d980ae0f2c3ca1a2900d0f2c37a0e08aea295a77e6c940af0cc836610380ae0f483ca0609bd64549d9e10442db26b8e1902bc40e18e81820a383320d983ca8b28ee20a7905245584122bd893a57c835e2928a0634ea39257782da77a80ae7988cfa630440f0f283660cc81820a7828e295a3660c6802e103a2ba0f48a524519bd60d78a1e83b440f06083660f2a3660cc828e1038be678084921db86d1124df1e27c440f0d983ca0608a560c6802e8d9828e2ba829e2e78b9a1248baa2e143cb0cc840e0f29bd692583d10f2c40e0cc87d21a2a2ca0f247d31038ee20d98332060829e0a3835a4558aba1048c1e6828af62ea867a7b08d127e28b3e23388d21e5a0f5103c3660cc81820a7828e2ba8a561a283ca6f5914e2eb8be62fb8cc28e986d266fa1c62879fbe2cf876a10346d30cc9a09103d80a10383261cf90a66049c6236a91a10d9c3661a2a68e84f97e919ac8da1b443670d981821f4866a2f789a20269e0224da8ca0c749a306083320d987d219a89a229f9ce53a3cbaa7b09e812f7c1820cc83661f4866a29f89a28c74a7f29f809a9ed8c9a10f8bde8714a7f02684465c19e0246ea1c5268c18219a809a1f48366859831e2968bde268466b18e8a7e0cc866a6824a7f1f4863a94083660cc89f367590511f4c3321f4868a27ca7b668249f30a381820a783320bc87d23b8868a10fa1c6287930268247d318e868a0cc8b7a682463b1a284930cc83c90d9c3320d9828e2f98ee2060829e1a284910d9c68a0d9a68e3b881820a38a0629283320a793029b843671a281820a38a062ba83650d0de02476433318e83420cc81820a38a7e27c8c1e21287d23a3a1c6786a3993a3ca1e9568b3e2bba54129fc63a0d08ee20cc81820a7828e1f4a54a29f964e10fa1c60b1800e01a831e85b8e1b2708b3d29fc9ae287831e871802253347d31a2863a0d083320a38a7e307884a2b6a1c62bd87d25fa4adb0a38a1e0b1806a2aad9d668b4a7f18e95660a349f32928c0238649a39e6a1c518ec34218e493b2bd8a1e50743430cc81820a38a560d08bee06597de111a2b687143430608332116828e2baa1c6287834224e89a20d9c3668c749a32958b9e5f7a67d24ed6a6116ca5611195110d0c1820cc828e2ba8682295a8a61169dd10ccc3320d081820a3868a24e837a0e0a1c63078af62128b3e2ea97ea84f9e1a2aa493b0a383420cc8bae0c9819685b8c02213839a7618a1e08f8412516876224e8cce) (ReplayFast.packedGroup 6 0x2a39561198e4aa8b892de81692c50a1c66218482864f5466308786120a195ae184828656786120a1821e8c787ce464a48a9c995ee04f8661143d08a421850d1f3c6120a192a9198d5929f19581143e846464428718482861439e564f3428f7a18b5e7bf428714382860a38662143428f24d821e7a2828e14b96ca19c8dcd0a1c50e0a186621849ed208387ce795911240f9f069f793bd1f3de564f4466318495b10a1c21e18482864f6459b08792ad143c612143821e8c7859a4f3821e143a31e198859a4e78d1a324a55e4448f1a3cb9e720448fa23388d5a7b793c64d58b464ef816a75046634f6859b0a1859a41e907e19892a2166c7ce296904a4138599296e55e3c69e72203e52681a47cf49b8d1a324a55e3c68f2e79c81123e88ce23569ede4a6922a2d192928a590dd0a1c2865684663a119189166e84645b456b4a5880e4a4450f184850e08795524f693d24f3939e2468d1a17f8b1a9a68f1a3cb911279c8112693a01e338a2762d193c69c09355143c612087955216682861438d1a49b9536322891a15a916d166d59a56892a2322891a346918a15adf3e57b9f7a186954a07e450f087955217f82863468b1a9a68f1a3cb9e720448fa2338a06a186850e246899e89d9f3e16690dd143d2a655f817653b42874ab9ff611e94f5087c6120a1821e15a89369c18c9a36da7467a0852e791850e6969f223f38f05143c01a0078f050a1c21e1f3820e32c828614389364449e8a0a3a43a14486624bf87ce08789360838cb2343852e7a347cf0a187ce2964a7f11e84825104a5b4f384824ca4a53242a3451f3c21e1f38f5203b8fc91f3c286444856a326821e24d9c7a14580eea1da07a082852685c45173269362315a3ad143c2861f393d10a1c21e081856a24d8c9a1979eb20a19a2a4fc85161438d0e3b59abd087c6120874a3b7c382b9268c86a2499e6124ec95a237a1ad087c21e476459b4a58822205859a4a4480f26790de205859b7519299087c59a087920aa4784824a8421f184821e476452b319892675c421f087861215a8c9a3dd880e3158c6214a89a1203d1da20392a224e89f311e9229268d3624768c9aa159eb233c9b2524ec65a3498c9a094a2cea0088de8f2480f36da0851f3ccbe15ac56a18487ce78a92a91f3c56a1dfc6124f5466718491d915ac6121df856a78a93d115ac77e78a856a184877e9119f4217f8daa24687ce7c88fce4e787d221288822038f022a19e5e3538b1219993ca24aa45a2609f162d09e7d199cdaa199488330fa582410480f3239f32334932a29980ee81e85260e647d34f086ca206a1fa4ef46cb2c8813a2678eba39f9e5e82da1d1199c9123109f82220456b1df9e2a184856a4f3847a4d5456b2468612374a68e1df85fe15a865a07f93ce3f393c62c68b82205899e3ae8e7e79786ca35393c219990411f3c612444466707786651dfc612166cd261df859a7c887ce476865e0948f72a009c3233788c68849f662fc8bfa68aa25a4fc920a14390c91f3c61208791d9166c77e18491123558cde2319a2a2fa85991dfc612951476f30f8c42960827d078cc3e31081e209f4763248a2d11b4c16649691e91b2c13a20387521df466b36f8b7a3cc86428608b8225586691afd75a70146b70ee9c051a8c9221ad466726086bd18ecc8e312459b53793f115dcda6377a1e515ac65a893411f364811d159d9a60ee9c0d124d396124939912bcd8e30d4493363a539118dfda81a9535117cb1a2c893f5116d76e7d3428f328828d113cb1a93a428f78e820e0a3442777c8ac22bfa3d9104d2661629289103e66e4a9440755e8b510f2c1261109c090e4de529a6434321aa6910ccda2a88442eb6928b9d0a3c51215d41831729d79047cb169a64087464808643b410f4ab92aa4a780873469fda794a531016c05a02b868a621810e0219b8262b9cda0479cca0dc8bbe51d411f02b810e01680866e098ae73680a61a298868e08d3a92f9c6e51d913a520816a51b4087043805a02b868a621833e51d80867328bda2ef9cbe73687de0608ba23379329021c68a02b805a621833e04380860ba9cbd021c28e02b913a0219cda107932a0589441043c05a02b868a621810e0479cca0dc94762ef9cda1169bb5047c0ae6219c6e02b811e72f805a1a2828e51d8bc63b59cd9047c05a0a38a060438a4a2b380ae6219c6e01680ae1a2828e44e8412211982a6ed410f02b9886676805a6e0833e1039cca0458e1637a8331016c05a04380ae72f9cca2f6868a0689189016c05a0a383420dfa902047434302b810e72f805a0c998866e082eb04082ea736410f01680ae1a2828e043a0f273683427328bbe46293ce4a88162059820655e9ee2568434302b805a0a3810e83c9cda1a297a25e78a0629283421109db20e48426728856a159864e5a287150e4de564d54343043837e047c0ae6ca410f01680ae621828e6e0840e73283926ed812660a8ef21da87921009879021caea28f87de2e78d8211891b6)) (q (ReplayFast.packedGroup 6 0x24e4613246893d17cc27e483904a595456b7e8810e3d9926a3da92227959246324862e40e9f664958f8a8049252816924d052c14a454814a4a891464ab810e492922a15a8ce249b9e3e3ce8f4679781127b792aa1829e2e0478c3e8b5456b05295b1086c82229aa19d052c10e086825218b9e5640e9fa2336828204f814a17c85fe2e8856a4c392824c2923619992e63659ced15ac47a4148879086cdc6362810e795856a09f8926094862e40e9fa27b28cda0a0821a04f814a17c85fe1f481fe264861227c930e3e492364b99f668888f8a85c92d2260a26527cc47a21ed23e490922e2c6a69a56f8f19184c5fe21aa4e21848482486921e47f8b1a0e447d34a0847a489456b0438dc67958d8a2b7862e40e9fa27b2a21223e813e15a90ea3d8887a27c930e1f492352b7c90a0438dc67958d8a18b8ade7e89eca88488fa04f856a21e90ea3d889f24c3a15a4c249f324291567b7a03e27c88028a351572428eb63ae9e722a18866313923e78f93193d8d25e3d8926943ade167cd81c23d8c4e2495487b3719e56094862e7e88cda884814a17c9eca2379ece21e81ee92e86123d881c243a45f386585f143ad0ea8a98cf2432847a47f50eb3438f3613585ba12ca7365b04f632e89202488926a5439b8527cd24e4b1a15a4b0456b15a9281155d47a423450f7b7850d043c10e0678331149cb5e3d5410f0438f62739410f3d891523d892ae48a852649b861e27c92a64aa810e18384ae4378c3e155452719390e9043d2aa18392ae4a9810e455852527ccf624548a423d8922a4ab926e4aa861e1838d1a81a8f3a3d19e5e8749e2e4a58c3e0448f6227c90de2b7929a8b8929211da29248249f33d8915227c43331978331455c61a43a51474a88da24ab4ce34a8922a49b92ae4a78ce23248b4e187890a45149f33d889f24a843930e48ce1454dfa243751473d19e76044882214351372ce854543ac2520678eda7ca849a857493b489927a49d8b5a758463f18fa1de24ea1e1429c60e02b507b0bc844690b43332318332a0844072eb8405414cbae572488b0df88891d6c75e1d6504f2a79159412c87a86246e31a686e130dc3ee30d454328c8541376c19e37644e3368a7c5114c4526bc4377138837540fc3724674d93364a55d2a6c92e2a6500f067a4b1400c4464f74f73325a7d93b6c19e7a64e1b06797e537cc19e83e4deb0679d9114fc19e14f4547067854514ec19e14e45370678535185c19e1854ddf067a261369c19e9194d330678d31360c19e9444d3b40081e534bc03692646b39a786b10a1c28693546e38fb86e133ec20e8a2424b8f78249334c8764ea434f0d39be5318c0666014c4b06797c5091cd2e0914c378f198cd150cbb21504bef32797b52f7c19e85142f706782f52e1c3267534b8387097412d4e3428198d0d220d0fa43f90da346a55e3c69e723e8a1d643a47d34b98f8a4b4477f20292e51d8cac26c646674c3861e48d46132e8930e48d92124b98b5a6e140af36280ad15ad28e9f19279143e27615a421f53a94f6539a7c6538419f087850e067861256b450f143819e1df450f19982068b3819e1849192143819e18495a6322821e5fa94f21999f7a57b955a8049581143c6660678612143466706786124aa452f5589abd0a3c2069c4419f087828e06786124f645130839e69067c28e18485129118d1a365828608785fe444819e37293d2322891a14b9c823c78f1a3cb8a6679c8112801899e2d1a86514bd3d22468fd23f38c3e220903e4f081de22b86ca2028952200881a4f193be91ca20a1d88045067c28e18491121448d960a185fe06793561998c3e14b9c827a28f1a4e79e7298c46674d592b611d9329067d0724f2890a3f48fce1f4a4462128caa7bf8232531819d166c81a1b24513199828f1668612144821e4658612424908e911820609481568729e860a38a539698045166c6121668513144a48a18490de29486121448d9617f95b27e8855649b92a648a8c3e96d4a5314490722944aff16e9abd294c6124378612290851231985573468d967e8922a49b861e81a8f3a3d19e5e044a1d28b592968b688122b79299144c51217f855618490de021cd967cf861a02145571448d1a36585fe18485567de9e567cf95ee294861a1188f3a3d19e5e044899e28ea5322b6d556204957d155cd9617f95b27e8852788a92a648aa5b649b45130a185121558d9624d820634685fe7a3a0567cf9f62075852e149861a16b80925128d0e3218d5e3ce9e5e633a699155c51218490dd144cd960878ada08189367de9e8e815a80e14485261849f3e57b9ff616b828e7139f4e9bf903241b9062155a0112b6c2861848d1a36595b24a7926e2428c927e8922a187a06a07e8f3a2009e5e87492962b7929a8048ada4a44adf05991ea23e9f612b6dfa217f8ab624b9d6a23f88f6327a52a7d88736765920a2ce90c92aac0e257e432f61098320cb986d021c0864634a837b1a3766e84a5b5d197211f3c84a3068c1e) (ReplayFast.packedGroup 6 0x24d856a081852605b95ae465950653da8e6092a7267cf95ee82e948209e953a04f861a561959616182d607090123138942158a2fa55780f276a416f15a85260878176034824e101825257b919245390ee346a2f245f816e45b8c921879fd63ce9e5e8744173206a2d905bc93608189927ca8ca2193a44a05c816e15f804626881daa10440715a80d224295ee457a15a464424f15a8526087817609380d224d856a08189927cf9e56186839221aa0ba464914e460916e346a75a324917e804917a04386d10e4d4e654b82ba3e29575093c56a034824e46494f2a39847651f424f034890a15aa15a45794d2a398476514421f034856a1df817668291924658a4245b880e3d5821e41c90ed087cf460448f3a2a1a44624d8206242a03e2009e8e7d8a05606f81d609380929bc88861ae944a30f869e1cd88f67ec41770349ff615aa31e05d85260879192465915e462914e346860a40490ee795916e187a06a32483923ce9c7e2c59e5e45e917e89c8d45087c25205d856a373a31e0348936081a8e6092a7267cf95ee055827a04f861a2e8857608795a253d948210195b5087cba203482067a1856a373a31e55e8c923599b9e3d08e9208788ba242899674387ca834a58a55d421f324856a55e80d20819e868c79e7655280f2962821e0b59472514a15a51f457715a85764a04177034856a1df8dce6ada31e43b9192465918a242879e4538fe205d813e13891811e7ca4245b8c929118d1a3d5820618781fa7a39f6220581d609391811dfc9367ce9ff62d7474f7de918d1b8c84226086ae1b887a11b4c84226086ae22986e2314879d1aee65645e465f0a9829a14e4577517847e536424b0819e862648cfa8ee824915cd28236b8db2550456b7b980d1143c2626d84453003802634e427b264a35e09ea4e1099c26209998c5043cc9e7eb40d3034810e43742eb0ba952236c95190bacdae36a9515052c8da3299dfd04ae0862aea76628982ce5ee800e0c8a3d5043c62e04a814a04382ea349886e3cc9821043c14a04a8d8a18b80d204382ea349886e7f1a1da35f98223298b7674e84b28cc93f10bac12a034a029052c12a18b80d236b8db2052886e4c4414b36890fd04ac12a034814a9d890f1086c86a528414b2eb9e5618b810e04a886e03490fa43590f6436860a2468c8e311863a162a0e209fa76e15c90e2200a2862c49e9104ac0d243f9e5604a814a03490fa03490f618490d9052c14a03490f9052c12a03490fe346901209f892679590da182810e336814a43c821a18793ae434421b346a06a3ce9e5e78ba1d230fa6c6439414b03490da43f82520528882434414b3248d1a1879e3e0e49c7e3ce8b164389e5e439a27278b412b034810e43540d3034812a3628cdd04ac12a08680d20528166505a64a501414b034865e04a814a795926e08692a618e929e323891a3de8f76043840e4a682ea4a892aa1828c469db85722029f662c492961b0a5a10bac12a4a6814a795926e08692a6323810e10388169db92a9086c0d20868166355421b0348c9a04a8f763de821a0ba92a27ac8b4619782524a68d2626491527b8a2127d9922a04f84524a5a4c24a4847e03986ba8838ac248244532d1929a4a8881621a89821b08afa25f8b9e1d38a9a1f192923a18eb67b742eb2499f8d086c14a04a80d22a4929e242a91e4aa92a23139fca143414b04a810e492412b034a762034864621b812a6088dae36c931104ade56052810e034864621b821234989920ba82522319ee240e9fa2884a8022d188de23a88fa07f856a04fa27a04a85761b4821a1ae80e6883873a28f84522e7a8ee4fc46d34c1930a918a1a1086c6d21df858a323a76e08692c11dfd2be93092d51b4d2ee4ba92b23118cad15dd2824a2928649e927618285750bade56052810e034864621b821234989921b482522319ee27e89c3223788ea0ba827e07b8c761df81c24129a5621e9a661569a010bac9822be82ea88e493b24e88164ae493b4b988224ac487b4a0881649e477f09f85f22a2a03d15ac56a207877d15ad2d220592c9052c10e034814a9d8925d052c10e034864621b9262246926636b903a7e8a212495922204f88162678eb63ae8e867979c1a2509185034c56a739887a15a9e5605292ae49b92aa18492a60349c724a640d315a887a4aa92ae34690124a79e5649b8f7a3dd814a264892624e92922138ab603492963e29d6248a8ba62d181628b3847230588fa0e9a5522cf40d388188a61ab80d20398c522a6a42924ec56a4ab9e5649b8c92804915248a487b043856a49247d318080ad15ac56a362a8c5199d52a54946639e8a20115adfa215a814a71c8b5e795862e199931a4a38fa64bc9f6687d9316246a5d63c38661199deca2378cda18b810e71ca1f686686661f4861e21e8b5a3e2a0123598f3a2a19e5e17c893a3e792da3e392c124ec60a78b8c3e311a23a26092d521ed2ee18492e91f4d23e1849239199cf6e489928a49e9f668048d1a49ca05a))))) (q (q (ReplayFast.packedGroup 4 0x15a80d2021906e418908620486d67cfa7267fd8d1a186813e7bc9031055d5ee3d4808715a80d20218156424a0ba46541570349ff6021856a05b8dca5fa80d2149815682e918e464914e246821e4608176457893e795916d05dc56a45380d224a886a081899206781de959913a05d916e93882d66e08262681417724a886a0819f2a193a43e05d421f346856a46380d22d6872e758881645f86e2462415715a8526034808605b97ea094a0ba4639192453917a2468c8a346a01246081568bc917e206a52607e41777659f69055d18a9948b4e1cb40870349ff615a816e5fa80d2081852602195aa46595960949e86795815654e863a541a4467bf8a51021c56a034821e021856a034824e05d9f7a464417715a80d20928f3a2a19e5e05d424f15a9e560e44177346856a05d80d1087c56a034821e021d5ee464856a03495ee46390ee15a80d20219f3e098861a793421f15a821e56994f2556a862560421f15a80d2346824a3d1821e044954e28ea2d9092df3e795861a118421f3ce8f462a19e5e044a03e7bb8ad905ddeee1d3416f15a816e087950205d95ae182861602b417715a816e365919205b856a034a8e67fd9a2e11d96f505bc0d27fd821e05d80d2) (ReplayFast.packedGroup 1 0x819ee2055856a4238085055c156354856a1558085055c15635480d2081856a0219f063d4416f27289d62e69ac5055cd52034856a0558d52)) (ReplayFast.packedGroup 0 0x17702190cd055c08647940d324a8e621c49c49021c0d2)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,48471494665),(1,28367464461),(2,25953396395),(22,17624447651900),(23,16035841395349),(27,16313948932745),(31,7508385767961233),(33,159),(37,8670640303837831),(39,15833180768905),(43,49349180),(48,14661586334353),(49,6777926182828798005),(52,1007656661589826486215818),(54,52769415),(63,11565311006345),(64,7638744059401),(67,4493728103583552150),(68,220001),(69,39487557135),(71,13378805574179388),(74,2365677321927311580329),(82,4602414347490519188),(85,54079566),(91,17487013971630),(92,47278234185),(93,77968),(94,6133853018201734),(95,7259960828305030),(96,2051559162755627177626),(97,7015168495119),(103,96949),(106,4403831274281687125),(110,12252775786643),(113,4475326053665813140),(116,3843905110712587398),(120,3699754734366028405),(123,28501422229),(124,55399466),(126,2310319824105939006),(127,105667),(132,49888915),(133,1178123727793693478709400),(134,17208511928986),(136,2272450765371596149892),(140,40183944),(143,31869474987),(145,4241209726852490394),(153,34398601277),(159,55673428),(160,25543128206),(161,17074693172917),(162,7633240855044),(163,7613181493591705),(164,63036108),(174,55617612),(175,24203315844),(176,30648914085),(177,30645766788),(178,16035841395332),(179,30648912516),(180,17075646326949),(182,62246604),(183,10351222040580135),(184,17625668504263),(185,20217633197577),(186,17074689737268),(189,3843905938173285026),(190,15899748553366),(192,17144227410085),(195,1144975072032787807147140),(196,12530342776454),(197,15829952975015),(198,15828877659782),(199,15829951401606),(200,15829952974470),(202,620176450224264432103019170),(203,4617537912475505160),(204,66943135),(208,4331809623769197210),(209,4258020139957767689),(211,2021313873752887812),(212,603204191008669731530019460),(214,34154291329),(215,8175715633625129),(217,4186672297880359484),(221,6626913898752549),(235,31452649098),(240,31724754084),(241,14389804357263),(242,14179207298191),(243,31187880040),(244,34156388481),(245,15965241806889),(252,55652436),(253,16247773808693),(258,8601367571130415),(259,8738942892453945),(260,6415945659642425),(261,20217232912935),(265,2301058370657415670408),(267,2165675695628361225),(268,4402422312391178252),(269,34558300883),(270,20218434833935),(275,16239841043000),(276,3501137650407249031),(278,24203823160),(279,16520096316013),(291,21043474884659),(292,2345984656550090795028),(293,21043474884114),(297,8777769255250571),(298,3826349694823768708),(299,4477021460659260),(300,16654588274322),(306,16792832002101),(307,6626916070092853),(309,16791486146613),(312,8742562471438),(318,3842321374255625),(320,8811684600393),(323,12941556468757),(324,17136699140761),(325,8989156681539234),(328,32931145365),(330,17142344150709),(331,2236405609478796953762),(333,24340154516),(334,32796664996),(335,32796664980),(336,2274043979364588584),(337,32796657812),(345,17624174493806),(346,98975),(347,25549431974),(348,17074690261558),(352,15898807721622),(358,8812893346377),(377,25550742698),(378,1034821963283160926724),(380,11979757445263413),(388,8744182509109),(389,98493),(398,8812355677749),(399,7507628783386257),(407,64055971),(408,34156392577),(409,17488080339508),(410,4602165716928781986),(415,34142487161),(419,539329297475363698656260),(424,16798344123028),(425,11406618723912196),(426,16524539415082),(428,2236315538518929937058),(429,9023439901874189),(431,9023439911321708),(433,14595962014361),(434,8812893347917),(435,15696547383940),(441,620176422372982130066685602),(443,8671741968469127),(444,15833181032070),(450,4512343807782447),(451,1135521170724745883233412),(453,600791126498393804704948886),(457,16524806543015),(463,15970888681608),(466,28628561032),(470,7226772285383851),(472,9024338374513288),(473,27702433451),(475,3699754737050382965),(489,3252760170092556233236),(492,31730014916),(495,22967089927241),(496,11761562876156489),(499,1211226807232061782967441),(500,49349173),(501,2273262788112292355734),(502,2272956331818946997391),(505,16933634019990),(506,8422763500478607),(507,16383207118022),(508,8953355317632171),(509,16383207117966),(510,16589228957329),(511,16383071587470),(513,67239617),(521,14863981685381),(525,8494304916230792),(534,4331843912636899470),(537,23380214458900),(545,23376455567380),(546,4331668884927631013),(548,16868810259109),(553,32805067465),(554,15147331848340),(555,16797136153241),(556,16796599290004),(557,16797136160916),(560,55655508),(562,50686639),(579,23380213666324),(583,13238136257932841),(590,16520375775313),(591,4477021453315637),(617,13690644608068105),(618,13449174319686254),(639,12674084645129765),(651,24199113355),(657,17070931648629),(662,34404386944),(663,8142874722520726),(670,2165640512876349956),(671,25815502961),(672,4619790953544220713),(673,213845),(678,8776810416670865),(682,6416017343718021),(684,8706303695344281),(690,8988538889667240),(692,16449909118631),(693,17074703667368),(696,9019453372170293),(697,17074704732872),(703,31725020836),(705,33734350474),(718,51728549),(720,8495681051632267),(724,1178142607516856808198818),(727,17480965242513),(729,2236405611060827610786),(731,16592452820682),(735,32397678225),(736,32793774196),(737,16317701770281),(738,66965167),(739,308840574130819530966811100314),(744,17487022103726),(746,34425133797),(759,8742382893098132),(760,3500750622851933322),(763,8776811895941287),(765,17487010529904),(771,4602449121967710370),(776,17487022085799),(781,30646262292),(782,17212950832818),(786,13010573013649),(792,4439366594592057993),(797,33350330548),(800,16383207119558),(810,27560583819),(816,54625934),(820,2273100658525167760019),(821,13238136269230136),(822,50675347),(832,4602449397242234018),(833,34425137384),(837,26757124263),(839,17556413734078),(843,2162420405603340223627),(844,58556597),(846,1792582477008647558276),(860,28369307708),(861,17626477227246),(862,16317441463973),(864,1182734944520764905563272),(865,17557085609150),(868,51036093041),(870,33349019732),(873,47531668),(885,4511953607518947994),(886,16798201504936),(887,32945579709),(889,40955301897),(890,17693852422845),(892,34273585818),(894,207631),(895,4331669437093847689),(896,34421688448),(897,221981),(898,10384342939601924),(899,31993716387),(902,29980454581),(903,217901),(906,1211226788970686950501026),(908,199475),(909,31730724877),(910,204595),(911,213813),(912,215861),(913,222005),(914,22722978446),(916,203577),(918,204607),(919,64828040),(921,9293627405898246),(922,17143540567204),(923,207685),(924,208709),(925,6893260553460683319),(927,213837),(928,219981),(929,211791),(930,17549418646681),(931,2365677322415332754594),(933,195425),(934,33460399240),(935,8744182524472),(936,215893),(937,219989),(939,1173364702467462453088392),(940,208745),(944,1182847721010468524564),(945,16797136956100),(946,27019522696),(947,215929),(948,8736602389277237),(949,62773993),(950,25549433514),(951,4403829691307292725),(952,62490254),(953,58531918),(954,32125834919),(955,24472538767),(956,31855302282),(957,6415121025102389),(958,16860475116169),(959,8495403609958545),(961,4602449116047688857),(962,3843903803834835594),(964,603204246493442935081223322),(965,32399250065),(967,605618033333973108699196),(968,33480354509),(973,31320002725),(978,99984),(988,34425136853),(991,8740596324591768),(992,7755225462302373),(993,7755433906367141),(997,6857442933015358027),(998,65111672),(1000,6886012574027259447),(1002,10534385951374),(1004,33349010101),(1006,51207214),(1010,44385928),(1015,15146924716692),(1022,8739150528080537),(1024,32122949799),(1027,17075375806653),(1028,8812902263349),(1029,2310209191214834070674),(1034,12048903512712),(1035,33461973640),(1037,34274895007),(1038,27833745041),(1039,7641972874761),(1040,17070934801525),(1043,17625666906281),(1052,33476143769),(1053,17695061696695),(1054,617715976588561605152034466),(1061,8597238734661644),(1062,4402843837669613621),(1063,34290114223),(1064,25546276491),(1065,49349245),(1066,16239847032852),(1067,32945055924),(1068,8811238468959898),(1071,25815757456),(1072,4367733418487251569),(1074,31182112809),(1083,55648340),(1096,50687669),(1101,16794040750228),(1106,31182098473),(1114,8742245453851248),(1117,2290679960272577521191),(1121,26130613859441),(1126,16520107335761),(1129,16455824417484),(1130,17069848457229),(1131,17075376610004),(1132,8950871866251304),(1135,15760158970023),(1153,4473915582632194615),(1157,8072368540183188),(1164,17556941144751),(1183,14251955401361),(1184,32260022326),(1203,28507678796),(1208,24333591173),(1213,17488096101047),(1214,17557086395582),(1216,2365785690349556040866),(1230,34290893495),(1240,8988952414477986),(1250,8989158426897049),(1259,33483489967),(1286,6345164588342293),(1288,17555867406990),(1295,16930406487702),(1297,31859231381),(1299,8459597142613544),(1301,8949222598797352),(1305,31730792461),(1313,2301041413786298313364),(1314,8775229331048584),(1317,8777843493670038),(1319,25815756950),(1322,1163698192303228418337833),(1323,32275021486),(1324,16860340898436),(1325,2365677428312044556962),(1326,17074686591528),(1327,17487003451944),(1328,17475987372153),(1330,17488077193768),(1346,14042962123316),(1351,17487006597684),(1356,22186109061),(1361,14045667189329),(1362,16520375795793),(1364,34156437633),(1368,4367980190407951522),(1370,9023167438026764),(1371,14318905096235),(1372,14525090048060),(1378,4620461521156008089),(1379,1182883855357919393812),(1390,33743280836),(1392,13449174320455215),(1393,63036135),(1396,34154295425),(1398,4511848055746157739),(1400,20218439296551),(1401,9023990740877365),(1402,14869216960648),(1405,17549014684826),(1411,1206495199184772254748809),(1417,58554538),(1425,13010707493521),(1426,15970754441873),(1427,4620674625356528802),(1428,16246438725771),(1430,17143954774724),(1431,4582072756907572776),(1432,2051487102957728377993),(1433,10351222444547111),(1434,28635902600),(1435,4402950633113561660),(1443,29974153257),(1446,3807312189445138980),(1448,8742248285556901),(1451,58554532),(1452,16243340901388),(1453,31718445064),(1457,31197055017),(1458,17625670315673),(1460,24203315849),(1464,15828877396617),(1465,31320002213),(1466,34404368440),(1467,31197056041),(1470,16243342526526),(1471,31322360469),(1472,11704361568276),(1477,31718404109),(1478,30648912521),(1479,16449638321798),(1481,32798495860),(1482,28501420683),(1483,16310718505614),(1484,34558303981),(1485,16241701177868),(1486,31720032312),(1487,3807664987588292135),(1496,4403829828746247221),(1497,16314620021413),(1498,7755433906366629),(1500,31714203156),(1502,16799272331306),(1504,11702203864084),(1508,16385215355917),(1510,12530342776457),(1513,4403828438101943850),(1514,8597241712372266),(1515,24203053705),(1516,1210921497125842099141670),(1518,17625653529225),(1520,24206331129933),(1522,16241730285618),(1523,16312470165130),(1524,31720024709),(1527,15828877659785),(1530,34156413057),(1531,4229835343810569),(1533,28501420679),(1536,27952979976),(1545,7327705995700744),(1546,16524537583269),(1547,7471476963617412),(1549,4258095333309968439),(1551,31718404132),(1555,8777707393747080),(1557,34426707134),(1562,14872049166469),(1564,4186249528665739836),(1571,32274502821),(1578,4313724856513952435),(1579,32122162831),(1584,64087735),(1592,16248989606456),(1595,34409105536),(1602,25546016830),(1647,17626474305191),(1650,8986886527348377),(1659,3392981027888591413),(1660,7330603511881781),(1662,16796192172697),(1663,61962410),(1674,62740111),(1677,16860746704530),(1680,16241731913778),(1681,2365533030954811871908),(1682,33350340276),(1691,15899748556438),(1701,14315974336553),(1706,4617537911378954249),(1707,27962188427),(1708,17205419928211),(1710,17552106155673),(1711,61953188),(1712,61962296),(1713,62496963),(1720,16241730282532),(1723,8601226612861491),(1731,8601228519961141),(1746,8601229862164533),(1747,9023235363504169),(1753,32932974757),(1754,17625666899609),(1762,2365334166203839631001),(1768,17614233468969),(1773,34409108608),(1776,15968196153357),(1777,3392697144118114346),(1781,33336402049),(1783,16386434642598),(1786,17625670865049),(1787,16244147783693),(1790,13010166950546),(1797,3681984076846471689),(1799,9023997992301106),(1801,15059930639),(1802,32798492788),(1803,16790412356147),(1805,8315766739904565),(1807,14664816235153),(1811,23935404082),(1815,4511928663699511),(1816,2165675696575500297),(1818,17209580676266),(1823,4476814898795070),(1824,26130479638588),(1827,8390129521842232),(1830,14321488055943),(1848,4477021460682814),(1850,8987161403160715),(1854,4295746327935242320),(1855,2310108442731260436),(1864,7735931637065640021),(1865,16654588274325),(1866,31588436629),(1867,8706509853774489),(1868,49888918),(1869,9024341583145096),(1871,32931145381),(1872,16383071298190),(1874,15147331818117),(1876,13833189533832),(1877,6838846670838916),(1878,17279518606498),(1879,2125489690048142591130),(1880,4512343404355149),(1881,11636049257102),(1883,4476030912020434056),(1884,17143959761079),(1885,4348943173466542737),(1888,28506688165),(1889,27432946341),(1890,8775229330510481),(1894,16930540704391),(1896,8354875116201114),(1899,199463),(1901,2272956331818542517910),(1902,4638477367076555926),(1903,33750622413),(1904,30651271829),(1905,28369307661),(1906,8177921656443525),(1907,2310120247737570400922),(1909,13353362459780),(1910,32275028708),(1911,16862759955090),(1912,2365677498542818693288),(1913,28628558469),(1915,8178677569393288),(1916,17144231334569),(1917,17143951617705),(1918,8670640303840903),(1920,17625667169945),(1923,32945591500),(1924,8742248823245992),(1926,67239607),(1928,28642218644),(1929,17625670871253),(1930,66928281),(1931,13378874565257276),(1932,34273584281),(1933,13081309175465),(1934,29039080084),(1935,13449243306257967),(1936,17626477220583),(1938,66974401),(1939,4477021452532756),(1941,93855),(1942,4512205959637557),(1943,213885),(1944,2272956331814239162006),(1945,8812748686321823),(1948,211839),(1949,2310319548154290238),(1950,26749511816),(1954,33468265108),(1955,33460399252),(1957,13766483842697),(1959,4494221511301360290),(1960,17135757513369),(1961,32274502889),(1962,16797136956052),(1963,16796599294612),(1965,34289608370),(1967,51438984777),(1968,8777913827689634),(1969,9019728522706985),(1970,50675350),(1972,28636441241),(1973,17139653766809),(1974,1107159247668909791855770),(1975,47278252617),(1977,50675353),(1978,22995357327),(1981,8989020060222626),(1982,29031211655),(1983,3500503712831706249),(1984,4511928665010229),(1985,27017948305),(1986,61962404),(1988,29712021682),(1989,28635902614),(1990,28636426900),(1992,34288797329),(1993,8811239547181722),(1995,2688657308465015352),(2000,34273585817),(2001,34425137303),(2002,45665790517),(2003,44648504),(2004,17136699139225),(2007,15970888659592),(2008,41757838),(2009,6838846670840452),(2010,25549433510),(2011,14868009003144),(2012,8460287827070629),(2013,8777497073758865),(2014,27019522705),(2015,27971127405),(2018,53304491),(2021,12941289091085),(2022,64828052),(2023,54353567),(2024,45956753),(2025,33483489973),(2026,8177645567419016),(2029,28628559496),(2030,33468265096),(2031,51734693),(2032,33216123572),(2035,8606197260308),(2036,22962928651278),(2038,26267918594622),(2039,6836922120737924),(2040,8807521751572),(2041,17138985554577),(2042,17071072446105),(2043,586208347920316431466054810),(2044,32946379498),(2046,15146256009355),(2047,14252096446097),(2048,17139654553241),(2049,26267918594670),(2050,3898618669983928453),(2051,2309344500498018405508),(2052,4512342859354671),(2053,16589229740697),(2056,13449243309436014),(2057,34426711230),(2058,34131222657),(2060,8495820638098089),(2061,13766353039497),(2062,17551303466638),(2063,47278238288),(2065,8774196117724822),(2067,2300951269983241969800),(2068,6781620610626283608),(2070,27567399557),(2071,32935873173),(2072,28507736741),(2074,13449243309407287),(2076,14866129955985),(2078,22722979985),(2079,17556950077656),(2080,20574184069),(2081,17625670345385),(2082,3735817411837107844),(2084,9024343485272729),(2085,13378874294460988),(2086,31730014875),(2087,9024342795301524),(2088,17213353486002),(2089,27017947281),(2090,17133872687239),(2091,27022144148),(2094,7507624618439313),(2095,29039080072),(2096,31998188233),(2097,8706511870202504),(2098,34290130110),(2099,6777925769841634869),(2101,17281938999476),(2102,15970888659601),(2103,32132375176),(2104,8330924843593),(2105,3717134510257938052),(2106,16313948932740),(2109,7826077127376555),(2111,15967526408840),(2112,16455825729186),(2114,15967526408868),(2115,17143949520565),(2116,31855302287),(2118,1182847721355413073973),(2119,595832419968894086435652746),(2120,9293627406424585),(2121,2365785690005681306786),(2122,4331810036355540122),(2123,17555867409094),(2125,17144230548161),(2126,9024753373896354),(2128,34288796335),(2130,16593392081550),(2131,32274470565),(2132,32122949258),(2133,17625669029592),(2134,4512343801244213),(2136,3500820990655270020),(2138,2254834446429674904232),(2139,16588946611336),(2140,6415535634976902),(2141,17487022115502),(2142,4511169527976462),(2143,29712805557),(2145,27025822361),(2147,2310249386641485844),(2148,12392904609957),(2151,4511930549051448),(2153,31856872068),(2154,31856873637),(2156,15696548432533),(2157,32930613892),(2158,64309909),(2159,6414433838246543),(2161,49370276),(2163,16588423123601),(2164,26130613859405),(2170,8460701361315983),(2171,4620463931986651316),(2174,32399241873),(2175,605618015211954652606517),(2176,17488072999544),(2179,15969947823752),(2180,49888910),(2181,17205822579871),(2182,34290131649),(2183,22830053890634),(2187,14661179749011),(2189,29712021674),(2190,4403268670215762066),(2191,4403268670215775896),(2192,16796194539668),(2193,17075377134260),(2194,17075375794355),(2196,9023791707545257),(2197,8495405234754184),(2199,32927468181),(2202,8738255423467060),(2203,16797136145029),(2205,24206465347661),(2207,4620674419198098594),(2208,7085618310226570),(2214,16799272355956),(2215,23905461291),(2216,14043238657037),(2217,32930615461),(2220,31853726340),(2223,28494080647),(2224,28494080651),(2225,14657823253125),(2226,34290918126),(2231,3500503850672786564),(2232,47278235209),(2234,16038668087956),(2235,31328406153),(2236,4348978564537336986),(2237,8315765930383413),(2238,22962927866382),(2239,6886012574018337839),(2240,14389802781321),(2242,31451860623),(2243,8775843361131652),(2244,1178105461404713112650906),(2245,9059870506851502),(2246,39489129993),(2247,34154315905),(2248,7473132550044741),(2249,7261128526208650),(2250,12674015933009960),(2251,7259959083209865),(2253,8178467776836241),(2254,16447352950406),(2255,50690177),(2258,308833240240205019025142002838),(2259,50690111),(2260,2198898610675049374340),(2261,17557086397135),(2262,27017947271),(2266,34426711215),(2267,50690231),(2268,16243062250044),(2269,15829951401609),(2271,16378768200327),(2272,16036109831814),(2273,25811298440),(2274,30645766793),(2275,61164169),(2277,31733870605),(2278,12530343563431),(2282,14179607584389),(2284,17549418652825),(2285,31730780173),(2287,17140733544596),(2288,61953080),(2291,34290918063),(2292,1140243048065592723511817),(2293,17143540567176),(2294,15969947824776),(2295,33468270233),(2296,50690223),(2298,8635043210946725),(2299,28642194053),(2300,8354738748100776),(2302,67207863),(2303,4476029744871474833),(2304,14680696332544060),(2305,1792492405290978055300),(2306,13484427412301932),(2307,32408962705),(2308,16239847024652),(2310,33483489980),(2311,33337213057),(2312,55390856),(2313,3897947000169374865),(2314,603189996239213113677253764),(2316,5569182390880380),(2317,52239814153),(2318,14868013200017),(2319,8142461599575702),(2320,28360124552),(2321,47526547),(2322,28636426899),(2323,4403828446706324010),(2324,4602519490029769378),(2325,24609382057),(2327,29173309097),(2331,17075377105061),(2332,27835835019),(2333,16315023723157),(2334,2310320030264369214),(2335,9059458320006815),(2336,34288796348),(2337,34426711233),(2339,34288796343),(2340,8671741968487078),(2341,34426707137),(2343,5552520258781467156),(2345,66970305),(2346,24206458789453),(2347,17070931655797),(2349,33350313637),(2353,33350342324),(2354,29175148210),(2355,4439755275991593622),(2356,4582073167068590649),(2357,17074693175479),(2358,33349010108),(2359,12598390104711),(2361,31703724069),(2362,31718430776),(2363,8527906587371154),(2365,31856872085),(2366,4511425154742588570),(2367,8989227832695505),(2369,6132957785691273),(2370,8175923277681316),(2371,6415535634980488),(2373,8988677405264034),(2374,3736100264967216262),(2375,16799283116148),(2376,8176613286291592),(2379,4602480794114019495),(2383,9058977136843912),(2387,2356327461936969899682),(2389,4512205160878652),(2390,12530342776485),(2392,6867997762395597353),(2393,13835337804948),(2394,66968759),(2395,4403127724828609172),(2396,34288803511),(2397,9059940174256830),(2398,9023792384938641),(2399,34288791215),(2401,14661854769809),(2403,6777925769837701673),(2404,28636426773),(2405,17548074373782),(2406,16247378778769),(2408,16593123117201),(2410,24337789573),(2411,32400286344),(2412,51170566729),(2414,13378874294460981),(2415,7755227079218309),(2416,8777499085729449),(2417,8318177033165513),(2418,34426684087),(2419,27961668241),(2421,6777926045390630453),(2422,16317309628629),(2423,27017945742),(2424,15829951401615),(2425,2199312553989791895719),(2426,4295532332011312296),(2427,27025814161),(2428,1021953249555268367619208),(2429,4477021453314601),(2430,13484427412304469),(2431,1182624552886484941218436),(2432,298876484633130354230061245060),(2433,27955367951),(2434,49903779),(2435,24203315861),(2436,16930406479510),(2437,14867740567176),(2438,8777914888840853),(2439,3248161325070463061),(2440,3500961728144150660),(2441,32265810029),(2442,16589229743761),(2443,8988604112669841),(2446,529875341137587553456132),(2447,15973968859812),(2448,15146920528537),(2450,9059940442152640),(2451,5552700029469479444),(2454,4331774299940685968),(2455,3843903803834049162),(2456,22984404014153),(2457,11689679224085004),(2458,16931750506150),(2460,1921962345393937518724),(2461,17143954774676),(2462,7826077124484267),(2464,63822540),(2465,24203315865),(2466,17488096100481),(2467,33349009537),(2469,28367743155),(2470,13378874565253180),(2471,31733160643),(2472,2319560567163282084514),(2473,16868814727348),(2474,2347209636134476884533),(2475,32274499755),(2476,9024343482675401),(2477,15973968859784),(2478,30648912533),(2479,31320001173),(2480,2264003845087975519381),(2482,13378874293660213),(2483,17625667194584),(2484,28367202948),(2485,16868808157349),(2486,34290130095),(2487,17693313178308),(2489,16866929109171),(2490,32939009701),(2491,9023792653376197),(2492,45664479764),(2494,17483251647060),(2497,17556950045337),(2499,34426711278),(2501,16589230792337),(2502,8742042127143080),(2503,3529349439522477219342),(2504,33477200549),(2506,32943220404),(2508,6767928975880761),(2509,63824109),(2511,8742243837485161),(2512,4422057950488651924),(2513,17625670871193),(2515,2365369490963500667452),(2516,4258024956768579111),(2517,31320001161),(2521,8178604277584548),(2522,16513914697849),(2524,17488074572408),(2525,16040144767620),(2526,31871062737),(2528,33330098216),(2531,45673146453),(2532,17279518606507),(2533,1211282129203047132136610),(2537,13766481745545),(2539,2273154701721228365991),(2540,16034633436815),(2542,16106311734922),(2549,8775501788295826),(2552,33483489975),(2553,8527906587371157),(2555,9293627412716041),(2559,21381067406),(2561,8601508107361424),(2563,33467740819),(2564,27022144150),(2568,34274890911),(2569,49901219),(2572,14664815949457),(2573,33460398227),(2583,34426712766),(2586,33483489982),(2587,50691201),(2588,8599858829150868),(2589,17133872688273),(2590,32932973188),(2595,27420336141),(2597,16520092639245),(2598,16796194523781),(2599,16797136160921),(2607,34276208257),(2610,17625669553880),(2611,29031207047),(2612,67207855),(2614,32664809110),(2616,9024342812893353),(2618,7048441475699334),(2620,30645766805),(2621,25411275413),(2624,31854513807),(2627,17625670300308),(2628,26220248118),(2629,8597929985077813),(2631,34290918047),(2633,50691253),(2637,17139791923348)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28497,get4 s28497 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28497 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3be90c9043c92e04346d3327892e9ac456324d85623418d0a9d58e5d1aec0e606481a220ea3a90d5c62e433432f0cb83566aa43d730083d51a7def6809464f246a5f515dced247d4557083898e32c9e623a242f741c81de369892a126a17e3fe9f6e14d92160bda38914ac60e825450f151850e14f4527146a56e22c450f146a871138c626126856e386819e982886a319852a1cb888a14e4493206a19d118c11205c4407478817247743934df93ee97d932d09eda6e9534217249821507ec20e811416f1899589031c27a031816e09f8a462428086442912a07e912e7d2863a856860a3a8910e44c8f269238d4e2c6912509ede4a031816e09f8086442913244b826f2428d9685640c709b827a0318086929864d09bde4a09e827e09b81c20318d8a05b80860e4943a313860a9bc8eaa39184064ee91fa24da8d2a32812a4d2858692744070319e4a021839250e816e08785750e4c27a0318d8a05b808636583921018936a34a8ca4db812a1e9439305b808608791f509ec0c6021827a79285561e78daa509427b03180861b8426f031816e02193963658daa4e69e4a4e4424b5479e4a0ba40c705b827e242808609284e231da4ae03184621a7827a070a15a1829e5a21989463aa8a863a88e063c08eba3c9826e2678d4e2008b121dda1fa97381a2124863a0e4a58e4c9449350d93fa583a5a109ec086031869e118937609ea4a64e6427b0219392354827a3a7861a16386764c885fe81e81be12440c72428086923852607088661438a8697b8f023ae899e200a6aa03193ee963a5ce4d240c724281c22198a863ae899e3c080868568c8a03193ea73f859229986fa1c1934603b839a7ef9889149c90a021939247493964e6a5ee3468c8a4df860e1248f1e06f8a7681e9321138c27e14981c205b824a138890a021a4ae2198a863a88f023c9869e1aea0ce96e92811aee5ba509469f1ae9431149c16e09284e2021938e021a26a4e4827e118a4ae1aea0e20e480f21838b1a35385263cb4463021846247c44e3138a5ee092816e09f890a021a4ae1a781c22198a863a88eba3c9899e20086d685686d295a8e8a06681a203b98ad1b5d42a7b793e91a7c0864e393964df860e95544e309284e117cc08647444e305b808692b91d247d91ee17c8ea23c9a5b9092c16e09f890a0219e4a0928dc21b5850e9068936a34a8ca04a83163129ec64c8934a8569345092de4a05b827e24280861b5850e092942e3ff939a50e81c21828c4e2198a863a88eba3c9899e89d9ede1d38d4e20094024fba2827df424b24d8086092939650a93b6070869e4db8086138940e05a927e4fa9fe24ff883206644e302184e2205813e80f8eb63a19e7239da5de4fa469f324890a2d3861e78f9e763ce880220588222a1940e4fa888603c86da1a79489092c90a021a15a346938e4dd824a4d38d923c68f2e79c81123e89ede4e1927e4df424b3248b4e187824a79d46d7792816e09f821e14346d350b939a9b29439143c90a021a61e47e41fb44a8daa44b416f1c2819e920827e05b81fa067808644a91321b5912d07ec70a05b819e8cf819e920819e8f8819e09f808607e86d2448867618687c650e850e03ba07a06f9fce20081a1143c0864ee8c8e4dc934a16382d686381be08c979a14347c72428086322827a4db87ca06880ee1f147cb200883e79d8b5a50347c74db87a711d93451b4c1fa09f8086a49861a10191fa09ecc421b441fb067827e242808650d94324da8d1a09e92e2911912219d93b21868c9207e88023fb8ff206880f24f9a012502a08a066479f36b85551dfc19e6ac470b3ec816f7e99e4a021816e1c2912636891311c2c16e021912e792808644c912605d877e1c288ca441470b021870a443477f18985111cbc62a7929f6a9158eda0c18c228439eea0e98ee27a7416f792808605b86e3093942a3689439093cdae365942d05bde4a067827e242808644886e28f8824e4ed8ff650a943a32489367bea80e4b8936e2d3861e79d8802205882205b80464faa472503424f24da80e067a3e27928086093872e50b847a4dc474f7b7899e4fb881691c94111cbdefa24280863468c921cb93661878d5e07e8f3a3d188022a19e5e04492e20218fea3f98046346860e8749c829a693f630f8b121d787a61ec81be81e91351cbdefa4b8890a1c28c9234680863ed8fba011a92618681fa71f88164d6a4724d7424f02192824ee93523468b4e1cb824e358472f3ce9e5e36446e3101912209f890a792808647b91fa4758d1a1b8871323291cd1b8cc920218b4e1879e7671f881647781567f9847e47246d7310867618686d3793826212b46bb4e5863a4ed464f9dc8daa53045770218d9647e45638978efa08c45579da9431149cea69e38231118d1d218e91d5101c08647d43934df863a4e8427b02191f1093c61aa49424b2008fbe71f88164df938603c82231b6a47297c421f24d9efa90e820e8f7a7d63289e8a00c801601081b681182222fb8319) (ReplayFast.packedGroup 6 0x868f99168c21a3e685a227589de27989ca26e90c242e8d8a08689de27989ba19fa41d168cdaa08689d627789e627289ba16890c242d45a31a88d8a08689de27989ba36585a243145b703185b51a8c21a420467f19f85a3945a495086c21a3d281fe007869a2758042279803a26e85b61f18b3616883ae7ff888240e8cc220087e21a8821a27589de27989ca26e90c22fd47e3007804200e802e3f58fda24586ca90c46a316d87c608689d626e8b3607f803a48c86a11f1c5b63d281fe20c9ac608689d627289e6007804233088827928b9916dc0863f4421b1a581fe3d287fa7c88b5e3f48dc29068b7e1a185b616c87c608680c51f1c9d626e8b3e16846a30eb85a1193c62e88d45a300789ba67f9abe06782cd15fe69e1e8882e2cc45570838e8a41d857d152c92a03e839a7efa6428839d2e948873e81c87e6227a80514ae64a372449312484f9149c5ce0f0450715f85aa15e44fb73e8bc62f49d11124cbbe2f69d05117c28243344070ed98a621f990d093c24e79591f6101845e96180c5117c0c6101a3fa1178dc21898676448a68697b824e79584924e5934650c93ea0ab859229d973a2ff9afd117c24e795942a1209345101c24e0bdc08644b424f1019e560bd8daa365824e9f89435093c2f61019e560934407a2f82f50c6d5c62818dfd0bec88211c42f7031912203ade5603a42870499f8a2c1897d07ecc0606840eb0bd860e03a8286189a48e07e82fa7ef90ce47491f247ea1ce15d91de2469e2e3c68f2e79c8112801899e101a2e22d18802260815613888d632042fb183a82643391d247c91fa93785763d7891a3468c8a78ba11a3c68f2e2999e72044a10a0e691ce03880f65709dd6101a2f205542f7189828608382faa36892a90e860ea0980ea92381fa861872e08e81da21a912a3d39132246910a4459dd63468c8a311a11a7208a663c68f2e79c81123568172267a2e22d1911a2008ee630589822ca9fed0a1c0ea92381fa11781fa03a82860bd86261a1a48e19da826083892a912a0be124a6860c69abd124c92a82f820ea09886a2df85ba50f8f0a15b88ee0e896610c6c92a7bea2c67c1886a0b68c064038bea2ff806e066a40ea27a08a220894a1bc831a2408b86321932e4d29336804931d0bdc6261a1a48e1178982212a82621a820e24aa2c69129efa9a19feaa3680462d08caa06695628918bea0498cb615f94aa4c8931e4d08c46102428703aa48e07e82f503ade5603a81fa0a14463147852509ecb3a3e140eb118862603a81fa1a18676371898e32c8d2695a84922378922917a4ca0bea61209e91ee474857696e8e961014493189a82603a81fa12491ee47491f215da5ba2468f2e044a2762679ede4788816477882247944e37ef9769124c2922608f7e9cd95c6891a5da88fa23a27a9d5a0958af617e446307e80ea47b91d247c8576472a56296e445f47491fa47c864e472427b21a89827c998aa2e7425b260a5d904ddd0a73c9d0213e998903ac27a8618626083827a24aa43aa09a44a21a845e2638cb26728e8a965a56a76d9d9a1fa87e203a825a04d943e19d445f07e92f509ec1fa09e92f50bdd12a44c9102246a5f6442427b189a826083a8da0bd892a21a898e32c85566aea3b23a2827a95a8b924009db611788a61a882929839abd117e4b6085e2466af41fb9f89e5608581fa47b847a4734217138933a1898ca2083857e07e892621a821650b938e181849230f8d0e5b98a4a14193e214a8eba797a69a1178462268452b1898ca2083857e2498d0e292817244993f690e89a1141c20e3289df252a933d124c6267d4848a24985060ab933e118e43a44942174ce860e2c682167b78eba11e9e5e9a69371085c47a441a5ee4d641fb138933a1898926328886a085820e07e9ea269b848a124942e4e3933e18182ae1418c3e3438f36268829211793f65b3a69a9338f2e11893e1141c60678b8f26390a59214144931388216189820e69b9ea22498ca22c684923438f36268852a120932114ac29210086263288cbe1529b4a50f96fa5ce86223958e5212085a1124c60e07e848a7a8892630f852a3cb8f260448e427b78492442a5ee4df4493083823a06f85060ab910297b932d085c4e247b8626a09933a08584924744217189933a085898247e8d923cb81121019df612091c9124cc3e96e8f1a3cb8f5e47e90ce79c81127b791de12491e62058b4a1f1899d268cf2285a4493262816a7ff9d4225489762e34393246861a021860a31184ae0e493ba4d2940229d85863238491251dec65e69ba1231c982a2748bf31498c11abc6ae2119d89221c6ae2a6488305aa0e521ee35207f883a6b144e720ea3fd12eca9e9ad4377133837613984ba679470b1c2913121bdb6a0c5482320aa5c5203c56a44c47cb249a5c11f1c8be26a47a703ea81260b82311e7ca9e9b3477787b8d111d3cc42738472f035a8cd1c2d106187910d03ac86a6ae892a01199ca03a81da79e47070708c4e24346d7341914a)) (q (ReplayFast.packedGroup 6 0x1e941e7392a30a59141a7708a3c201c9d2a0798a2e0698cda0eb90ce10089ca60d9b6e1258a3638e8e120b7425f0929c920679fbe71d9a5221f827e22c88de24a892674c8575092e1ba653825e694413719c818206781467ef82920f1841612284c2131976209282ea73da8f674a96fe0c9999e0ee977a188874a5eba30a8f698923929c1621881351d2c56e591a2a1188d99e0ee977a745807274a848a09281e628b8cda0eb90ce10089ca6e58a361889665105c3c619c8182051829206789a674a96fe01c874a0798a2e06d8cda5d89c4264e90ce0ee9bb20eb84022729b5e28d855a10586233848e5a18849cb5eb90291d2c14677089b601c96fe0679d2aa3d86727b989ca74981b6083855607d97ae1d249cb0a49c4264e83ba6ec89ca68aa30a71496462efa895272d93a392813a44649a726984f60ba85ba0e749a771585ba1f7dc020ee999d0f1c18205182920f184c21f788bb0939d3d1f7c25e64e43c7007814686ea87a0059b66067829e0048be201a8326289a72a19c9fbe0a49682605977269a98be687a88e17285c606481a268a83c669e897e26187de3148d1e37147df0678dea91b9a7232f87022ef97ed119dc961f784666a047df067a1ba7709d1e26d84c671686b70939d25119c4c271685ba1ad99a10ffc4c264e439f5dc9a1d0bada7e68f84c6694424b724854e71541830928181061c19e0ba418306784e6542814617f818230fa1baa1e806a11e8232435926649492220648d4e05a813e3c68f2e4958e860449fd222ea275060c292051819e1398182277819e54299929d596fe08c8821060c19e13984820a481465429fbe2998bda2ef81828f0839e6679986666991633283fe627818663e97ae064a04e459418728d81850ffc3fe87a439f0a4814606784e6269950a0608bbe2f68a6611e86727ef83ba272a44e6fd9bfe0e783ff1f7818e214984e8f692610e7c01e0a781925eb806a1199d564d3418306784e62ef829205189a60aa89e20e78672067950a17f999a0ff9a2a3888e1e17182823a08f2a4e081824e549e306784e6277c47a272813a06794d67e89381275ce4a1109645272c19e04e9161269c19e54299a20ee87e670140bb067a7565b996fe6259b9a6a085ba0229c5a02e89a637841839998d49051c1460928182051819e139950a0a48e026af867216e824e26a89ba15389bf6cb83de5ac49bb021937526adae20f7993920bc19e4c8482306785f1092c19e09247fb04e94f9060c14606784e60a481811fac19e5474183067950a93a41470a487fa0519ee61fa82923809abe19c85ba1af9ae2060824e19f87e315383ee5ac467f4a08b1e2c6953d060dae26cb854e639813a09393a5051c7ea0a4819e2088e0219c87e216e85ca17186be19f83f66b884c26bba6266cb99f6639854e07b889e25f81827e287b61009f9e433816a66e811a05186223968df5208c2921fed73a1af983d1facd8a1f887e716b86851f8c2926af47c78fea8d207f46bf16e869115ce5ca792857113bd75e13b96751a8c3de904469b8e5961d1a5d6ba5af897d1a4c3de5cd467f8ed9601168db0e5f2971665484da635455f6b69b361319af9154c19e5119532869437770b9c4d0c3dbee643429f021801a3f3403f313850100dc37667b401b0a7801e276803e16d8552006803626f89e219c830e0a8829a0a98dbe36e8b3231c973a69096fa8a6854e13190450a7c01e276803e16d8552006803626f89e219c830e0a8829a0a9829e5ce9a425be854e157429f00789da00f85b6154801a00d89be27886720c3829a0a78b322ff8dc20e38b864069022401901e1849009157c0863f14553168855e19f829a0a7838e27889da0a8801a26f82a66af9c4e1168b3212f85521318aba31c9aa5157c69618a867e1a482ae0a8829a0a782a66429c4e1579a860ee98c91a5c69211d80863ed46930218fad19fc69219f8626416467f19f86920a6829e1a5900a7b18d9618c905d1a5c6261a4467f1a486260a6829e0e389da26f86962ae8b3219f46930a6829e1a4a826416869a39a869741689e226f8c721a590551a6c2a20a6900a11d90263838b7a4178d9629646970a8829a3118daa70483b26d5469327689be2cca82619fc2a20a6905a19f92822c686bd19fd28236b905916dc2a20a6a1c5168c0863ef457f22887a1139c0864e3445300782a285843130219379086e1aa67f403b0a781fe0c4402b00a80ca00e823107fe07a03b803a00ba1720c889ae9ae4043021939500ec01e008845100bc3969af8389007cf4a00b869607f869a98b87fa2d7801e3f4402f15f801e19f85a208689d627289ba2cb8f4a00b8ac6419908a41a907e29a8b163749d1900bc5b608684e607f401f007804200e802e1a8808690c457f16d81fe1a4869a27589ba15f46a316d81fe1a4869a27589ba1a8857f260857d1a8c086183824e00789d626e8b3e1a882ce067a3723f646a3021860e19f891a1689f0a067a9123f68fc2323858a87f467f) (ReplayFast.packedGroup 6 0x21a829e158a39a110831e5b183a229782027bf81910f5c32686a83d5165c68a13b8675158c32600aa381152c20222044f337083267e9856224d9efaa32831e4328ab62a0854a1bc883e13c454b370868618c9ee60c98936a329fa61588a8215280423659399152c3263709fa615889367bea8ca0c7a41a0ab90ca5a385aa16b854a6a29a8e13184c20da9aa6677981a7f08c61152c33a7d344f32669a9513bc6728719f0a2bd8c066aba7b9139d20a161926d125c186185448f74995e511ad8563268dd1119c4665a696d5119c4be13c974d102c19e377a6c29a942735dd96de12f9751061c19e9cd84660619ea637a8af609c840a511824e0b7440b09c81867a98af6119a73637a867204d824e3b5819e0b79fbe869855211a81e6005827e12c82ee5ea840a506849509cc1867a98af62bc8aee1198672571a73604d824e12384e61d28271123cdea0679446749848d139c4669cd818637a8136139857237144e711981867a986723b58aee0678d867e691d1123c6727d3990a7138b821538c261238e323938596167832632f9e11122c3ba581447324d8d0d0bbd7aa1888495061e73604d819e0619fbe51182ed061c19e11981863718d26263a73689184e619c81367d3990a09382de26e854e71385be9a59d2637582ef07980c5061c01e139846619c95c69cd8136067829e36e818603189823c88b327568aea2bc8272007819e2608926138990a7d3829e09389ba1fa8826153839a772a766713a37e90a9d2623c823a47442df7d38b820dd84f613c9d260b78489061c01e1f7846636e84e619c8186571a73604d819e0a78086031824e21a89823c889262cc9d5a1388aea2bc990a1fa88260e6a7660e3847215282ee77290ce90a9dd670fa5fe0be818e17e893a06d84ee1a5454b031819e021a336152880e44b9116218e5b2364482797a965d1fac326432a5e60c547df007846619c95c69cd8136067829e1f78b327568af20318982249827213891ee449a3ee8cd9efa4cf824e0c7968e90a47df1f78135139c1362bd8b3213987df3c880c51a7c69e65484da649469f12f84f264f44e704d8af62cc846619c8dc61a7a0ca23684e51a7c5ba1198af62cc8a1a7fc85c6853867204d9a2a0a0869e9328eea432838e03188c6472469f2bd8b3204d84e709680c5119c1869cd813606784668919ff29a989262bda3ea2964467119818604d819e2968af617185ca16e9ea657984e61a7874b26080c51a7c69e1d283de58f999625f8bda1e1998d1d2d6da6d1897e2f687866ce469f5b783de5904467061a73604d819e7efa14e51181e609f84660ee99aa660887e63144677049a2621f9bf1105c1f20ee963d079c982a4da24622d4187119a736067a6a636281862ea81e62cc8af62bc95c60078926067813626084e2362829e1a185b20d6a31270f841623b9de109ce21242c827274c467f7139f4e12f84c25c0462313d84de8a744970ee9095119cd8a0618baa2cc8af607987ea9cd819e18884969868465188c18604d857399d80c511ad6e611a44975118375122dd2612c9a0e688801613ca1a66784467789a74607b4187125818611982ae12295523628af67a9a49666f8621119c48a554818611984962bd9ea6362a49615c99be16186230e394b9125c48a554819e9cda2460618d8a921a4967868d2618c88da23f8aea2cc8a1a1259d2622c80c5125c19e17e84d625682563b181f620981ed122d5523628a1e2cc8aea9254467067a7368919b0a5548d8a04d9f4e2bd9ea62cc9afe2868bd645a89823b188da921441718ca1c619c8a5a554a1c6105893603b9646392a43a115a50d105e1c619c95d2296430f19c8a5a6af830e18c866219c819e2ae904e189a7650c3c0ee9738c020e6430358483de5a542df0ee98a1079c01e5718b322768aea4c041370b78136060819e0519fbe0a484160c39dc274a96fe01c89b6989824e7b9867e749846619c8302079848a03ea3d9122d19a21883ee65d994a15399310c0e3c2162848a24d830223f8ab2a1d919a21883be5e99ba9122c01e0a78dc644a95f600a9dd5119c01e7b9819e0a794b61a185ae18a863207f955244a858a5ba430f119827e10582de04d818206781467ef82929899ee608c80fa81e919a218830e16e909a313912d119c2de04d819e0519fbe22c892a989430f0ef977a0c3887e5e04417051819e04da68698943c70ef839e1308c350e7c3ee63f42df007814686ea87a0049b66067829e0058be298981370078146067829e04d8d8a0b79b66289a1baa1e80120058be257482eb007829e18ca85e931869d0b7c2de06082920ba85aa09742eba1b81350b7c01e04d8d8a051819e0a79dc2a3d9d2a26d94b65548632a1b424b092a3c1069e3c206984c20e7425f0ba825e70884de724425f0ba84f61309c55092c1a613187dd069d93a0ee9bb104dc1820518292067846619c81360929c92097a8f674a96fe01c8326721a3c265385ba7088c2606981e6a2598e2218854a))) (q (q (ReplayFast.packedGroup 6 0x787cd19ac01e19a432b00783291d7c01e3a346e700786e51c4c01e521470f007a27d1b8c01e9e44697007a5fd199c01e38a4643007a42918dc01e34b4623007a11d167c01e340459b0078b65165c01e8c445730079561159c01e7b045630078be1155c01e593454b007a12514bc01e82245270078d8113cc01e7f744ef007a13912bc01e803446f007a795116c01e99c44570079ed90f5c01e9144343007a2dd0c7c01e77543170079f650bec01e75542730078f05096c01e7a7423b0079efd074c01e074421f0078f1107fc01e7bd41e30079d59055c01e27a40470078045010c08600e801a010824e06091d247d860e031819e055a34e12b41570068f5a3678c8a30f81e222991de21891ee06c8156804871106cc01e212898221aa601060c91a47d893e47540eb00691f5010c01a15a91f900ec01a00bc086478401b006a5ce007801a00b862a1a180ee00a803a3f2a07a2fe8c0a0e6807203181ce0be83a234e403b232802f006802e19d80ee3f2862607f80c2031402f00680ee3f2819e09381fd00ac01e00680ee3f2a07a00a8e9a080802e03181da988402f007801a03b8e9a08089361cb9fba3978fca81e81fe2aaa17206782b67758046146a1ba9a88b520ea85f500ac01a03b8fca936819e1f1801a936819e00a9646061802e06080ee3978fca81e8672371a0ca01081fe3ba8caa00e404319c801a067802a06180ee3978fca81e820e961943e5ca803900bc24e00784b600680ee3f281fe00ba07a18a868601081a23019abe01ca6227ed80c5010c01a275a3e100bc4b6006802a03ba07a3f2802e04d818618a8caa1a189d600ec03a08081b206da87657d8dc500ec01e5f4804500bc01a03ba07a12d802e19d8456392401b007803a01080ea031801a24a823a0a39346087804200e94be006807e4d2932e218933d08ec0c6007803a01080ea18a94be21a892a7be801a7799dd608e8292096898209c944e84a423b08e80420c58672380427300789828fb892a7be862a0109dd609c81860d094ae5e4963509cc62a0108316966867216b8ba215940eb18c804203a821f04d867503ac80636e898e010a4da349819e31281860a7802a031801e21aa3ee2609dd66af897e0c7875e1678191010e4a60318042006c2a60a6801a0778535010c01e00e8272532804296b80ca212819a8fb821e08ea0ba0c7a1c69e0882e7d3819e03a858a4c9431f0078126997845109cc01e24a80427e98dc2906a8caa1a8f729a185ae14b421f00e80864d14043031821e19d8626010421f087823a09c85ae6af4273007803a87e821e08e82720a7a0ba4d1a86a0c7a7810e4c5ae16a9c35010c01e087823a09c829e82e803a929a1fa4c89346906867601083929e04273067a926077852614d423b24aa6864b881de1438c6a0b1421f87e892a00e821e82082327e6823a7c6a0ea080820622ca4a6285a38a09c90729e0831e4d142739a084b28918dc23448c0209c8ae24c84273515899a67c421f9a081de0939d26007892a077829e073a42698381da9a082da7be803a9299dd60f5821e11b867209c889e29682de515427321aa5da2cf9da24c8827246c813a116960612f9c4d11bc01e17d9d5e255a5d9087c5ae08743d7007892a7be81de0a781da775a4a687ea0ea073a6820b68676a1a86864038cba3018beaa2781a225289522558c6217e86f211487f50c7d3324cb891a36a85990c5c0c693690729a19f09087c6761a284ee8699d2a9a199fe0f58e49010c7d2429804100ec32600e821e9a192e20b18a1e28483160c743d7049a7b90c7dac20db833a63d83ee6e4431b35aa1750c5c21e0c9803a19d8316189a5590c5c03a8f8421f00e9f0a00e83d60c995c6087831a43283165f79fba935431b0a495c60c68a062b38846068421f0f58292571803a19d868a0c986361908dc624d9efa0c790ca7a9831a2818ed62b389da2bd824211ba05a152403b00e86720c98c4a0f5a3fa7b9862a18c86e2251414710f91bd00ec01e0c98c4a08796c643283d61a1819e0a7814600a84f224d8556345831e00e8c9e2fb8caa8fb9496080a405155c01e24d819e0a7820ea368ca2800a6128d244f3371824e349a52e2e2831d087c3d61a1832631281460878dc62b58aca24c9f0621180f223e8ead087c32631283d6051868633c85721a18cf20c98c4a087819e0f58146061802a8e0968e031886a59689a28fb81ce1c39abe1148fa9087c6860c98c4a0f58146067a5ee1558ad62928cf2268821d0f5c24e0f5a9260c9819e1a284ee4b882c62898b3a67e80c50f5e4a60078596158829e13ca1fa0f5884a96b819a03280de188803a053a4060808f0a03146236af86222719a4a4328bfe29682de19946236af832618843d716585626afa1fa13c83260b683d68dd86239c690c90f5c32606481a297883d5165c3269a1456315883269a18595158c01e0a7832616ba6861a180c615890ca302819a0688126167e65e7bf456300783269a1802a031892a) (ReplayFast.packedGroup 6 0x74d8c122a2850d060c3c6003819e7ef9b66a1ea1ba289a4b631d82d2692a4c618583fe0be900e8fb986a8868182189a4c9060c9da067818215a43ff185806a0058012276819e0a681a60eba7ba78d84120ff856e15881839348086060456f15aa3ee77991a915ac56a18543ff0ff98bd104c66a1f384110f1c61615b8a2600389da22e83c515be87a01a819e7ef9b6686e856e18f83961858aba04da936031463f86e89daa1e801216e8b128549b660df8a8a15b861600a8dc2304456fa1e8012067a4c60eb85ba6d9800e16b9e36005a1ba0a6861615b856215ac56a47c456f276858a1588086475445f02193d1104c1367889d6d0bad9220ef99a1091c04247c400f0ba8412067a3c216e86461a68616117867200389d293182469b58dc22608135117c2ea18587e68f0400f185819e0baa3c2a1e80126d9806a11783967f0a7ba16e83ae78d869a191856e005800e289868633c9a4a31d817618f81a20898c0a1c5445f18582ea8f0a87a004a7ba15b841201aa30a064845d1a7cb0a7e281fe8da46935faa31e2ae83968548c11191ce36586456fa1e806a86e82310bac5520ba455b86e819e7ef82faa1e806a003855a6d942eb86e819e7ef82faa1e806a0039b6615682e90bec19e0be82929cda9369a9455b06784d615689821e58c761858aba8f58c1e1a186265c7455b067900e185a6820b6a3d69a993ae1f28321135c4d6119900d135c19e2608c76119cdc218542eb1049b66a1e806a0679fbe86e8a262248a362748c2e9a0a736185a5ae0ba86729b7839617ea30a11742eb067841286e8616a1e806a224a7369a0a5ae30b89c62899fbe28d9b660ba845217e862a18996ea04a83d1114c7e61854413a1e8016004819e7ef9b6686e895a25d897a10485c62248c2a9a0a7361e8a4fe301884a0a696ea158a029104c5c68f0438328f86910bec19e9319ff10a3c886229a832165422f3288471020c082185a91505fda2a06640830208a9aa4583766b885aea1a8495020c0822a69aea05f801aa4584d604086725798cc618b9129040c22e00684b60a7828e0408c4644b417f2a6808213580666ba84b60a7817e0e091f20be82120248452713438312d8c461648412332921a15b83826b7417f2a69aeaa4586725798cc647c86468804103006822e0a39129020ca9a1568082157981e0da83766b88196a409a2a6a281026b9408328e8a9a156855e607836a6ba84d6119a9161a783766b885c6020817e6b5a476226883905fc7728f4839a44f4083171804e2eb876a1728dd66b58a021bf86a617a8e6e39c87b638b8dee1218e668488402020817e66c4a3b2a6a9161259ae1156ca9a1568a3a6079ae20da82923018c020e68d06707914128ee9161198a9a0dd9ae217185ca28e455b156819129dc01a185455b2a6981e0da8376119a9161a79b0ea4085c66a2838a17285ae28e9ad215b855a04e94611a7c69e29d4a9b0f7869d2a4de1a4e7452368d8522a0d4a8b2a28bb62f29a7671184c27224a8b7238a8a1309a722ef9a792a2dc422ef9c512a0e5761554a7763484c663a4a6f8c39d7117ac77217a4a6b07fa70d297d3d636593d9294cdb6155432b2f98bfe0ca4a47206880a4ac4a4372683211f5c98a1f54a3b1e59dcd28dcc329d049f32de89e9216c19221649eb07fa6d9279c0864f048a731488a5278d3c620593cd20edda22868b3d073c1ce011422303c893620e822111ac46a83249db02189d9277dfbe1eb49db06789de2769109277c19e4de49db067801a47449d70a68a2633c825a5c68395272c24657649bf2c083ad26eca1e77649a72f39a7913ec3e658f44931248bca13e49a33058c1a2ae8dc9251cdca5fa9bb524fc0ae5e7493b27e86fa28ca63923bc9fa1c0834d151c0864f541b3260883e1d5a5be06c450f47b856a4a844632498c66143853e1518ac2118402b232808600a91ed232c0864f3431718b831522dc8b21af48835ac83ee26f482f02193ce00ac02a44948271598d0d208cf86138480f47c8a6e47b47fb29296a11f8dc663329cc11afc27e10cc6be0f983ea65f999e21f98bd101d72610184320ee9a1221f9bc9101c3e610147df440801a47247d386e8a268e28231161c58647546bf10c83ee6979cae21f9cd11a8c0ae735421b8648219038dabe038801a09385ba16b819e1a886be0f8819e1a889aa1f7a4e615387d11f7c3de65e47d306792451a8d83e6b884c21a898e66cb854e1fe46a31f894fe2c894f91a4cb0205540e3006819e04d9abe16b86a2038824e16ea86a1f4869260f8ef648192851f4c01a20840e31f781361f98c0a1f485ba16b819e0a7801a06880e20e0831615b91f247487f706091f91f7c1361f787eb0669a2a30547df04d839a16b868636287d2006819e0a780e20c591f200e880247d891a1b247d33708aba8fe9a451a8c19e0068dbe925a1422d883ae28b86a242a44bb12e819620c8b95034c49a14f401f00780d11f3c01e41e463f007863d0a3c01e0a347c7)) (q (ReplayFast.packedGroup 6 0x20c08235c40630188c062ff8bea0ee83e607e9bd21549bd9122c65e13a84f662c43030c083b212243db0ee83e66f2430f64483b665842970a583b66588bbe65a42976468bbe64440830f6960101bc06e0f99f9501bd9460f698d500ec29201ba6822bd8b3e2eb8a1e286830e36f8bea3708c0628589ee281808270a83ce00e83120a585ce14e42970a4806e2bd8b3e2eb8a1e286830e36f8bea3018a1627b8a06020867500ec9ee12d803a17885ce7998576006857d00ec03a13f84da0f7992900ec03a6b383e6634403b0a584d23099b226c59b1200e98d9020c9da16e8a9a15780821279b0a63a9b426cc9b520db8062154c77215a40836b2969e020449f0a584c630998d66bd9afe6c1803b01887721be8a3229e85ea1a38c4600e8b56471430f01b87e601b8af62cf8a16287868263b9c2a18b80ae34d80eb03a912d0bbc0ae73742db189a50a9d941fb55b9bcd04adf5e03ea38901bc12a871a6820b6812a0a4829a2878b3e07881fa44882ee906867618b830e006912e44a806e08c966a86e827e102cc425c9406f28782c60a680d603e806e0129d3e146840667e827d0c3c12a9a0829228782ee0b1867618b861a2cf81fa12d856e3018d8a9069122920829a0b681e24338f16068819a00e9d86033804a74f849e146840614b827e29188b2241899e3ad9e7247c91fa7f691f50bbc29204aa6822878b3e07e829a0b681e201a807208c830e147a2161a28c060bb430f01c806a08c812a0a4868a2098c0619382ef06890cd07ec31274aa1a6906801691b972619da4ee0bb412b07e89da067829215484d60c386860b6a682189862a16a85b20b7867e783a246102812a21b968e1f7455307e89da06782929a0862e79586860b78dc2891430f7d389da13590ce1a1862618a85860c387dd07ec19e0a4a1a6154806a22190ce068972e07e883e1a1862a8ea4887067a1a60058a1e9a08b3e2bb862e0949e564054827871a26e01e8072203c40609f47cf03580491f2c24243347b718c85e51e1ccb699a8a611dfc5aa1a1471702191111a6c9c226b8699091c24643347130778fdd17ee1c6135dabe276818637084d617e801a15d8b8117ec4d66af818637089da2e0857f44b8c4644a44d76af81863708c0619c89da0678a168928c76135900e83585fa25d857e19f470f1da86e700682451acc80e472417b23688f61cb817a1ff46a76648cca667469f7e283fe277469b249856113cdd3242884f11a4c472371434b2c6912d0cdc34a6c083366db436320b90f10d2c34a0d89a9e2ec9aa119aca1ea3c465f64083b6651463f19783e618f465f6ed956a0ee9bc66f4463f18f83b6640463f0ed99123339921188c936a3245f333291290ffcef2004a1a50c4c3120ff801a17c456f27686890ffc086442414b3299d2605242e38d5897236d8b7620fa62e30382e20ff456b2ee8939158c4ba209455b365a479152c0c64f5414b3268149149c05623b427b09e84e10e0c2a20e044bb197829d119c2a630c815510be45e18844131df85250ffc6e61c343c706787110bec95671a42d30a889c22748af61ac41c32cea2b21ec41a75c2971234f96f1060d3d22309f024de40bb0228e0a8c6404b0c785f5003e1ba289819ea1e806a0f1a72a10482d29b58c2e070800e60595d61198569003e1ba6d9819e7ef83c606082d29baa6d607082fa274800e0c9a87a01a804a00489da289829a10b9ff206985ae0eb9a6278d854e4a0855a33c854a02e83fe1a4835a68a84ba04d455b0e5a1522a2442f070819e0b4a6d6274a6ea0608cbe0f19b660c9a87a01a9fbe276a1ba2eb8aba0e5855a1daa6820699a6a69ca30a10b99ad156c1826d98aba2eb81c232f83c60c9819e7efa1ba1569a6a7189a71156c1826d98aba2eb81c206782d29b58c2e1048a269ca8cbe0c99fbe86e855a718967262d83ba1199a15156c1c206782d29b58c2e1048a269caa1ba158967a11942fb32f832668f9a320bea6822eb8aba1da9c6268e41c30b489da18581c209f42d3060819e7efa1baa4d861604d81820679fbe86ea3be156861624983c6a1e806a0049b662768aba0e5a5c23709d3e0b481a5119c5c6156897d104c18232f800e6d98326a1e806a01280120679fbe276a1ba289895228d88928ef84120bea6822ae876a1e1839611984c215b982661698525fe8a7a0ee9862854984515bc4c22eb876a18f83ba15ba90285b81c243b463f64d9c6264b456f6eb9c626e944676d9a87a01a818286e819e7ef84120be8aba0e58952224a6821e1876a2eb8cbe0c980121198c1e854856215a9c6268583ba62d456b60383ba5fc456368683ba62e4467060819e7ef841286e84660be4413254889227489c6289a1ba0679fbe28d81820f1800ea1e806a0049b6627681a616b9f8a78d84122758cf28548eee15884c269a9a726059a7a40f99ad158dc426179c3a714903e67144137e289da0a6869e15884c21049c59158da82104e8d21a443ff6a08bc226942d30dfa152) (ReplayFast.packedGroup 6 0xf8c4ce040c9da0408afe0f84103276800e04044cf1858dbe133801a7b981a9133c176021861636f8dc21c38039131e89a031443726287d910bcdd620e403f50e93ee00f94010efc9da0679e8a148a2f50b9c3be5ea41db0228e0a0b941cf07681cd0f7c086230438b2ffa14d038c0e2185422f0df87f9040c10216e822d038c4c603885ba2bf96fe04040e319c84ce33c84c610d8dea2718c2e0678c767f0800e2769abe0fd83e2227889612380e222089da0f79ae260f854e0e240e312383a2171819e0a7806602584f201181ae88b8902433871a03886961bc438b6af83a2067829e5ad836a02187de10b838a3bb819244344cf13189da12796fe08bc25e0fb822e42544c72ff8185130c5924ca44bf0219329127c5a227642eb38082ea0fb83e6735800e74789da0ee9c0616e9c5a1319c950bac2ea66883ea65c89da00399aa16e99421319955126d0424f093be14093c90f8c3de8bd983e6b883ee130a4110f7c3de0f8994e12f89a90e7c982138424b8f0824a0ef97a60e7422f08b993e130995108bc4f61379925040c00e276810212697720ef822e667449b0038102276977a629822f13da3c1040c9da0ee83ee12d9c021269a1e9ae89b68f084c66ec9d2606d85aa5bf807212d9bfa07d822e24a8616040a0bd126c4f66ef43b328581fe7fc865a2a041f307c83b20ee9601123c5ae16e85c6272441724d879d0f0caf687142a30a682a20f0440f520945251f947251a8d1a3138ec10fec37a8dd43f3a3281550edc03614d83110e9c2a20e989e90e0c60e56942f724d86650b4c53a0c441ab06a913100dc03613341fb9d58d11020ddc602041ab05d82f606a824e1c541ab021871606a910e02189da184912906ac086443808606a81fa00e81364468dc22c8813a66841fb06a89da346901243b8086067898299081fa34a8f72314a0a216e84d507ec19e06a89da346901243b89829908f2232480860a78d5207e8f1a3cb9e72044a06a808870a2d182d24498fa27b7911e83091150b4cdc2188859907ecd1a276819e17f918678b802a30f8dc2123a67506acd960bd41a721a887690881e9001c1a62ce8005069c006069819e7ef41a70e0800621aa062259894e06a81a60e587221ea41a706a81a62b08abe13f41ab06983820018a2a0a6887223888e623384ea127a14e35e8a622faa156945893e5fa84f9069c38221a8006818829a21c88e22399fbe06781a613a81aa127a14e15ca1362988bde2fa85ce19e41ab0019fbe067826a069c0060e0807a21a887606983f20e541a70019fbe06781fa23988ea0e0851a15ea1ba0b48abe127a51e06981aa2c68d3e5cf928106ac0067ef819e06a43830b4886a001a06223888ce0df837a1d187927ef819e09a946686e841658c42d30b4819e0fe42d30ed82d2001886a8bb8a2a21ca1ba2ce849e2af84ea0e085520fa81a90b4c8e2233840e1d183b6001886a8188a2a0a6896621c88e62538c6e3448b3a0de84ea0b487aa0559732298440f0ed83fa14c800621aa0621e482690fedfbe001426b51983fa09a43b7103849a0ed449f0018b3a13a8aa235e449b001849a7ef440f0eda696146800623a8b3a959886a03192a90edc2be0019fbe14f8b3a01e886a818887623888ce1e483b607c8d7a2a887460fcc0fa07a41fb5d583e658641ab5199631001c00607e819e06a866a0afd4660fe962106ac8e623381fa001853206a8d0e23887361d0819e0ed81f2146849e0ad80f60de84da51983f235e41ab001807221a887623a8a120b1a81207a400707e81aa147819e25b896a17d82be07e800606a8a2612788e223988ce09a83ea58c8d7a8e3a38a1cd837a0fcd1a629842bf07e800612788e223387421ce82be09a83f20fec3ea58c43f330098290afc96a25b81fa06a851e06785f506ac1fa067849e23888ce06a87421ce83fa0af80060fc8c0260a84e90fcc86a09f9632134959109ac19e55c41ab07e81aa067826a103806a287886a23a83f295982c5103c00610341ab07e819e12781a9134c86a1348d3e59b92cd134c4161de97be34f977d105d62234f96390fec1fa0af840e00181f90afc00658e41ab21a826a06a827e0af92cd06ad66e06a83fa103d5fe21f96290afc86a04e9592183962107ec86a07e840e01aa1b60afa1a603e84d22768415134c64613483ee57f84f658e426b5a1963a09a9795103c8ce238874207e849e10388ce238874228481fa127887221a88ea3cd83b62af8ac207c9d5231e982a105c4320fc440f23988ea3cd96e62af8ac275481361058646141840d105c1360a6896a239a10260a8dd235da68a10544d3191967e13d97d9127c56a127884225988e225388ce1eba1a686a806a1d08ac21578186134456b1278842259894e06787ae157c3b61aa455391097865e38bb614344ff9a38dd25f883ea5e744eb0ed81f1136c8e623a857a58e961a585960a45d962d0edc3ba0ed9621134e14e9a38dd2105449f23888ce1cea38e1cd41fb01ca6d1)))) (q (q (q (ReplayFast.packedGroup 6 0x68800a6b0801a02c8846212883247b818a8ea82c60b3832675b84b60978cbe02885a647d8e4e2c69dae5c3974a57897d5093c17608c824e284a6ba59a80c5093c0b200f86760e5914a18b910102cc03e19d81120938192044803e19d862e17390ce08ca1ba02c8a125b9837e37640b300f8676044829610f862e433a42299e874a02c4297234899223c87c9097c1a609a40b3044803e19d824e064800a2b480b21248c160d840b3044803e19d824e064843e7e28ad209782969ee89c20c880b21ff885603681750a5c022004832294689ae21582ce05d82328f6966a86c425f00fa36d093c6263bb4213223898504ae1ba0b3831226d86069f98edd044c03e00299fd010c0422c880e9040dcc22ef9ccd02adc660db9cc1002c112040803e19d80aa5f3a2c218b800a433824e0ed40ab04a803e19d8112040803a1da800a02a821236f8dc202186e5084cb12002803e8718a1e09f803a3628b322bc821236e808647d825e30f82fa47e9d223468f2e350425f00fa1c602191f62878b322bb827e16d800a5c98c4e474853e8af8072012421391f91f102ac03e02a90cd04ac03e00280aa04481024338cbe09f803a1da803e01091f646b8409044c11200e8982040803e04a8af60848b325719ff27a9a5da3c89c2a0f388de7b285761ac91d20b6a925084c12a044a14d04ac11200e803e8718a1e04aa1a60e7a89a249a4c62cc412b00e803e8718a1e5898112260886a04085b609790ce04a81a2066806a024831e84a412b00e803e871810209789821e48f86249803e00e876a00287b60914113040803e16d803a1da800a36f8dc2301811202a8245044c03a260876a1d687a21b0824618b84f1040c10200e898200f812a990a1c60848295040c03e04a82e68718af60409ff23708c75040c03a00f812a0b9a1c62bd82fe1e68102044893634386767e6972a5f342ff00f812a0b9a1c60bf821304b82110bfc12a0a582e7869a4f654c429700f803a002a1c602096ae1d6897e176867504ac356a49861a0068b120a58dbe04a862e03a912a0b9827e1d391310b9d7ce04b803a21a89827c5871217688f2375412b00e82962ca8bea3018bfe00f85b6002a1c604a82e601aa38a035837a0bf898207788ae7c58c5a7e688fa29885710bfc03e8718c0616d800a00e9d8256e80490b9c03a2caa1c604a8232397966a075866a86e9d820e595ba16d803a30e85720bf80490a5c356002803a00f82e607581de46b853a8538a1e0b1988e5c98aee0e282960c38ae63b2838e1db80e90c3dbc20c3438f0068eca44a4297002835600683620b981de46b853a85389ba00f8a660a5438b00f85b61f342970a583ba2ef83e66f642e700f85b6002853608c806a8538a1e0b1988e03582e50d5c03e16d800a37095c60d5853614f9e8e08c83c601aa14e08282e50d5cdc200f835686e83c27fc43570758936370803e16d800a14ea14e28782c6623872e0b9caee012425f00f800a02ac62e179404336f8041028c0ce06480a602a80a276e8395093e14e30181a2066806a049a1a65f3a92506acdc236f876a1b99129018cdbe1da804243340172ff8bea1bb8571002c06206a800a00e879a00f8016623a14e2bb962613a85d210b401709781aa00e824e005851a0028b3a0188bfe2fa87921e682a615c82e67ab88ae6f7837a06883550b9c1aa2ce851a760a0ae3c58355002c1aa00e80160b9851a093803e09f800a10142e72608f81097c4a2005406300f8675005c1aa00e824e00f9fbe93da1aa0c980169cd8312002803e5c9848a01883d9005c03a06a824e869a89a005a4f67ef803e12c880e869806a86a838a83f83fd093e1ba30c851e9b59fbe07942135f3867506ac03e19d862e00285f9044c03e0f39c2a006867601b862e17c41039b79ea5038c2e6097403f021803e185810206f80e2276819e17f84d617281aa07b886a044898e36e8dbe04d8186260848e03a857647c84ce1348b1a3c98e4299387de0e3a10a3ba9c8e16291d5044c102185819e06a81ee00f84d616e8d8a08481360618dc600a849e4338c3e27680ea96e8f2e12081121f79ede1ab91dd084c61609381aa2768dc21fd91f106ac6160f88616006803e13585ba2768dba36f9e3220b818603a912a113858a443403f185810219c819e9ae89b606a86b600f41ab0849ee66fe403f0408616a3d8072511800e0679fbe038803e06a8dba36f84da00688c620b854a1e9a4ae2c6a73e74544db00f819e04081ee0e7890651181aa7ef87b22008d8a47d899e3ae9e5e134c61636f8dba2768d8a15da5ba13341ab0409446185800e0679fbe031965a371a5a206a403f0388616003810251189da092813636f803e3059a2a06681a900fc61604d8dbe3708102a3d8072276819e17f8d8a20084d200f91f615d85fe47e9c823cb8112267891a47c403f06f829e136827e92b854a1e9890a563803d136c1ce24a872d134c19e28b83e300681a9040c3e204044cf20b91ed040c6160618101) (ReplayFast.packedGroup 6 0x8c022341407301da775008c00e0088aa62ae99fe7c282c63cd8072173853d008c00e19d8021031c2c63cd807203440232a98aba00f82c63cd802201c853d00fc00e7c240230038aa612e8a522a38aba0b18f362ce807234c846200e85e209a843217784a20558b0a25f803e302802100fcb3a1ec898500ec00e67f40239be82e9003c02200f800e067a1a618584c600e403f008800e03689da18580c6038803e1df40c7185803e008800e77089b606780da276824a9f98685008c0c600880da06780ea08580da6af861603a80da276819e0b78626033861503ac61626d80c600880ea00689d2049812903ac10600f880655440c718580da6af818600e8b2a2c9830207c89da03a867e17085be0478dd689080c503ac6160369abe061803a2ca81262c9810606781ee03a866104ac1060f480ea0314113833939d041c616044803a0414127067829e00f86321554113036803e296811200384c5047c19e89280ea9b94113067a1a6041c03e0ba40ff1089355036c0da18540eb067829e00f8f7224983f1036c5ae033c03e1a140b30478e965f040a3021937a13093d1024c8da8314063285a6ad010c3960bc839a0ad81e2104403368aa53d009c60e51f402300f893600880263289e0208385061858a4a6e24027010819e1488a7618580c6018819e0108022185a2a600c893600f8026a32829e3148c5e078809208c886a22789da6af83f6123409315c803900cc032018c0264eb90bd00cc03e008819e0108efa27680327a38206444868616b867d00cc93600f8026a3280225f7819e00c8ab61b591027b9861500cc19e019a6d208a893600f8026a3280225f780423be81060249f6200c83521b5910100cd68e4404027009803279289360088e5e09088f27ee803e6faa4229eb819e010a2a640b803e0d6832e440403324d95ea009c616792802204d81867b9819e0108efa00a806200c802603697f6777889e9964033067804204d802206180320199ee63be89360a7803e04186d207390ae05ba37602887b2288872a1dd40a300a818604d873220a8b9627687de44b82ae2c683366cf403300c972a7779651018c0420d283bd010c616276819e008803e3418f3601087e60dd404300fa7463259f465b2819e7499e8d008c03e008a90e1858042008800e00f89da12583921a14043008803e82740230088c960678ca27498c9a00f8416010806233a861600f819e1a1862a5eea765018c0ee00f89da8218d060e1835a57940433978023008803e6fa8aae24d819e1cb9fba185a6ba1a1862a85c402300fa092125893606781fa1149abd002c03e19d803e0029f0a02880228e28a2626c96d22cea38e01081129ee8146049812e03fa7a69ff99fa001806202c96ee44040b326ca7ba04ca0f5018c03e7c28b3a44089861ec8842120882d010c03e19d802200f800a0a881127c280a201a83161f7a38a26c801a9ee81267a5819a213848247b402300f867618a80a202c806a00f86761868112002804230fa1b686e862e17686321758626018826a00880ce1fc8dc244a80ea36291327f69ce23ce83ea90040cf00f867618b8112176863217586260088bfa0d8847a441402304489be00c802268a8b027e2801a06682268c58bfa26288322e6897e0848a4e1f54063044803e19d80a202c804201aa1b686e85d618b851e7e2800a0a880620498092941a32e011818e06e88fa1fb406300f80a202ca38e0de800a01883ee0fa996263c989a2f29c25018c0620f981026df9cc270999d1018d89e63e999a6648bbe709404300f800a04480a219d80b26b09f8a8e3862e17685d618980ce37080ea05e8c162008062010801a03e912a04a9d8209f86be069c1be7f3412b01a886a25f89828c0892a67e88b20c4812a1628b224e9404302880b28e380ce002803e19d862e18c8dc26b090ce09191f2010813a1a9406302880b28e380ce00281127e2803e19d862e17685d6189817a30588d225280c62089eaa138a30206a81de018417b37080a202c806a00f8676044800a68a8bfa06690ce44a80fa05e88d225287aa7618822031417b43380ea6b0817a21a892a25f898276188b267e812a0c48b22162917105ec27e7608c421eca51e93e40cf00f867618c811217380a202c806a8e380ce2c089be0c68b9a29380320b3853e37184721a681e9033c0ce02880b28e3803e19d863200a800a124811218b9f8a43380fa217817a1a440cf00f867600a811218b85ce00280a202ca38e00680ce9eea4da00f80ea2c6810218191d20ad853e15889268b040cf03385ce00f806a0a889b20ea82ce14f81d203140b300f80b1028c03e02880b30029f09028c03e19d80b209381a218b81a60288c0a93640a300f80b20938676044819218b81269ee89b2069844a02886ba2b082c5069c39645287dd028c0a2761824e0688dc2214803e19d8192189862e006800a33b8cfe33c88b601c81a686f8435028c03e19d81120938192049a7ba27089b218b85ce1129a2a)) (q (ReplayFast.packedGroup 6 0x39961046c00e6dd41170039959043c00e72c410b0039bc9041c00e7314103003996903ac00e72740c700385ed02fc00e5ff40bb003989902dc00e61240af003997102ac00e72f409b0039cc9025c00e621408f00382bd022c00e0fb996101ac00e8714057003a821014e44608e404f00398ed002c282444400300386a200280021c5403368a8039006c00e02b40030039f0a00380026df8056003805200681028e3804d006c00e00c99d20149cce10e9dae389842a12140030038002023809601a808a5239f72730809a61fa0360069475026c00e1c08b3a72b408b00c9d6501ac08e025808a0df8069022c00e00c805275099fe6749cce00094a61ee9cba211808a1d98859025c00e0149cce00097865e28bc20409cd608b837e2849f7224b8cf233b80c69eb408f003805273380020c980962f1810272e9f721cc808d025c00e0c980020259f7202a4097003808a023c0ba61f408b00080f2143406b00386f6014810200c99d2733842a03d987e3798485014c00e00f80526df800267f8a5611187265b8a0dd014c00e01a805202f987d01cca0a119406b0039cc2003803267481163858dfa106808e659811a050405302d804f064803300399fe68a800e014818e61f996601399fe7c280025e1978a7338032040807201a9b7d01cc442222406b0cf8289014c00e01480960029cba0a880022328bc62f69cce7308a3e283806a2b3954a054815e059810a81e81ce01c406b0038069014c00e014806b72e80322f69cc22f19cce025800a0008dd20038ac262b9c666df833a12f40530039cba00c809600287b25514033025800200288c9000c06a0008196000806a014803262b809a3054003003808a72b806a61f810e1a89cc22fe870227e9cce0dc80028ca40bb0da9c65022c00e022409b00399fe9ec819501ac00e014809a00c80ba213810e1a89f0a002806aa3a81061f49cd229b87e211740bb00380ba30580bf8e39f0902ec00e014809a00ca33a11199fd022c0322ce9f09014c00e6df808a0039cc2014987e02e99d206387ea67f40bb2eb9c25022c00e7c2800e6df80528e3987d015c33a71940530038346003803203a805202286f60159cae7619f09015c00e2eb85261bf9cc20439cb9014c00e015805272b8b3a6c7408b003808a00c8bae02f8dee3ac80ba730852627f834e0769cae6c789f601e9cd252ca75102ec00e1a8800e2fc80ba733403300f800e0478032730411f003811e61f99fe659832603a8abe0df9d866df9cae0439cba06586fe68aa7ee733a436378410f0038c0a1a84033003811e61f99fe03a8a660e58126674819621386a27618032043412768a8eee3059e5620f83c9047c00e67f8bae0de83866df9cc270999d268a818e305410f72b903e73340eb0039f0a03a8b3a96840eb003810e1a8884a5e1978a67fa5a2826803285b807a28a8c1680ca77626082860e980ea268410f021810e03b8109043c06a21281c1042c0ea476410701a83fa0de89ae0b140eb002809700386a1024c00e0cc406f8548a5618d40170058027002800e1a24017003a1ba8718af62858b3e7fc80825ab85b604198ee3018bfe02486f681795ba0258896227810a57687a20ec89763728ce63148c66165806e009831298f801675280e9025c00e02486f6817a1ba8718af67fc810663b8bea2ff8c062858b3e5ab811e0eb83a63728ce633d8026019810e025a71607ba6a607d89c63344027003806e00983cd047c00e86ea1c62bd9ff204198ee3018bfe02486f6817806e0f3972a02580270e683660db8025042c8a22279ff9024c00e86ea1c62bd9ff204198ee2fa8bfe3018a162cf80825ab85b6024a05e56e810a22795da1e89ffa0e989763728ce63148c66165806e0c4a63e00581ce13983061928785042c00e024a1ba8718af67fc810663b8bfe0f3806e04780960e6836e51a4097003a1ba04198ee024a1c62bd9ff22fa8bfe3018a1602096ae16d806604380968448199025c3a20e98dca3398cf6096809698f80469118109047c00e86e810663b806e024a1c62bd9ff22ff83ce2fa8a162cf96ae06f8b1207b8c768b2a6a65ca97f633989c60eb811e0438c629c586f1047c39a0db840d024c092003a1ba8718af67fc810663b8bfe3018a162cf80825ab85b6228889e56e873e57683b2043828e37240930248715043c00e86ea1c6444825216d806613c90de195a1129ff4093003a1ba8718af67fc810663b8bea28580825ab85b6024806603ca2c207a81ee0eb81ae0e98dca0438259024c00e86ea1c62bd9ff22fa8bfe3018a162cf96ae16da16e1cf8092a40a11201d878a1e6815a0d0a4921154107003a1ba8718af62858b3e7fc80ae36285b6180831201b81063bc811e5fa838229a8cce3b583cd047c2f6129410700380ae180831236285b613b80865fa91120968c562dc87c503ac9ce01181ce06b81b616084e5005c30a00540e329f94ea11d9475036c0864f38dae4f540d33708715033c00e13282d1) (ReplayFast.packedGroup 6 0x28056001c0267ef800634c8dd5015c082002c07200980221e68a1a1e4810e0a6800a015a6ee2ae8a960f586e20634057009829a257815e0159d8201b817e063406f0a6a722821a8ca087405700980f60659a2a1d8818d002c0221e68a1a1e4810e0029d820098abe0a6895e2c9875e307815e063806e0e580fa05d400b7ef80221e6879204380260a6895e25a80563198c5a15c81f62a5a25206aa11299e8009015c02622b90dd008c02600f9fbe0158842760810e212878e0018d321e0897e04c829a28a80220ba813a304812a057cd6e155413b00983d65fa41330348026044cd263724057015810e044a8e204480266f582e9044c02644480260348092372410f2ce810e1e4803d043cb3a043808304c803e0208dd5043cb3a01a808a76f40e72ae8561001c86a0019d8102bc01a06740a37afa2fd017c02602a91da444805e009911247680aa043893203ca0be4e7815e02e80a206081122138a662ad81f616380e602b816e71740af009899a20293c612a81d6099813a02b40e700991da44480f224ca0be4e7a6163f381de02ca35a79e8daa0399c5e011880a91c93c5060c02604380a2476911203c805a05cc60e02c415f009810e44491da02a80c296a9d7623084aa24289e2057410f009911247680aa047881a04381f605c80ba81e80c206f88c27f380b1043c0263f391da04380da0338a5d043c02647690728c888c21b180aa0479fe209880a2043417307d80b236a817105bcdaa02c415f009a5aa75d84aa23280da4f1a2761d481863ae405f028805d044c84e83640a30098fce44491da02a8d8a02c81c207981f6372891a04480ba05c893203c80a2985815e4f1880a1b2415f009852a98a86ba21e40a300991da44480f224c80ba07d891a3f3937a028a0a61828c4606f816e92a93c67eaa4725088a66060815e073416f3ae8ebe38f8ece1428cd60aa8a6605b417300981f647680aa047849a05c8ebe3b3891e4e79ed24de8c46963411300981f6246911247680aa07b811e1268172030892a3af937a90e8ece311811107bc02644491da03b884e2af9f5d079c0260708fce44491da03381ee04780f22ad81e63978efe10980b907bc0b202a8d8a20681ed070c02602c911247680aa36288ca3738dd22078c9a07c80ba11f81c2427935507cc0ee81e842604781ef24586c9070c02602a93c61d48c9a44491da0708e8612080ba03ba07a109811e214a6068be41c31d481c1079c02602a832603c9fba0218fce08893c6373880a2ad884e7dd980234581f1070ce7a887418739fa21d02ac026279409b03c811d017c026017831202c860a006829e021809a4f6803607d891a31181c29319a4a02aa4aa05c93c6047846e282964902ac0263118ebe3b3a0ce2a4409b0098086182801a09b8d1a4f2892a0268186047884e02a880a26593c620da25602e8ab697d81f5061c0261828086206817202a8eb620f8e861f093c5026c01a03c811e05c8eba79780ae0fb8d49017c31202c860a017809902cc026151409b00988ca016808603c93da4f5811e24580b1017c02603688ca0c48d26061805a03b80de03c80ba047881e29c80aa0269e428fc805d061c0261829e2a4f54157204a179039c922039a00904ac0265fa41270678c06003410f006810d047c02602193bd040c026786a57237440e30098dd201640cf09c803502ec02612f40632ff8c0201840971c0811d022c5e203381b501cc026013801a021860e4f5406304380961bf80a9017c2ca00f40370a7806236d8c9a0c4a2ca8f38b6a2d8a07e3428aba2f98072167805e07b818600d405f00f805e07e8231018e91e24d81e9015c03e00e81a28e387e9004c026036808a86e8a26004a38a018815637380568e1406303680ba01882e902ec0260228a2600482c23748dce038817a145408b01a806200f4013009a1ba004851e0ac81e6022803a7fc8dd23738d22012408f0099111012c02605e8056012a0aa476408b00981e60048d32081808a3748dce8538ce6023a67a04d89be832408b0098012079851e2568dd2373a14e33c812a37c8d6a02280260f980ba183959d02ec3ea6668bbe664408b0098dce3548dd232fa14e0c9800202283ee040854210a841e02e8eee049420700981e60048a2605e8dd21458dcd079ca2603681569ab82e9004e1ba7ef81e60048982138a6421a788de009949d004e1ba7ef81e6009a1b60048a26036a14e31f90ae31d82ea2718c960eb89d637384469b641e700ea736079a6a5036c02603641f7009845d07cc33e0dc9b8d07ac02647640233198021033c01603341e3976a6ad076cd063448c9e096400f0038365074c00e13a41c300382ed06ec00e0c341b700383b5020c00e02041af003962506ac00e18f404b0038049067c00e9d3418f0038945061c00e086417b00385b5016c00e016416f003835d059c00e61c41570039bb5051c00e40d414300384ad00dc00e00d41370039ce904cc00e5ab412b0039f11049c00e63c411f))) (q (q (ReplayFast.packedGroup 6 0x10c84a035403705a80d500bc162035402705680d5007c0ca035401b03780d5005c14e035401332c8149002c0d200581ea005800a01b80120068ca2262802608394961ba892621aa43e22f8072023805e8b18641006c016006801e02c8026002806e00481f6040891a00881ea97d808e24aa43a02e4027005801a00788c2242800a01b800e00480b2856802207a802e040401b00581ea0049f42005801a230802200988d624d81f6005800a01b800e023805e20c8c822d180b2346a5fa8014027004801601c800a01b808e017a0be78e883201981ca14b8199006ded2004400b0028016023400b021805e021800a00a8072205800e00481ea08380b2006811e8b88eba11f8a8602ea43a81ea87624a81be36680769bc401b08380f224c807e7ee823636681a607d400b0028bae021801a003803607a400b010800a047800e8b88eb679c8e862048b5a9c787be250842202840177958011002c0b2010800a0f78d1a2d6800e0219d6201c80aa01f81e9002c042002890a2ad892e3468b5a0038012796831275c8c3e0058d62186851200c40170038f3a2a19e5e219826278b400b2d6800e07d80562448c4232295c20028f3e2c48ece814a579002cd8e0024013021808e016801607d80260128c8e021800e004803201e8021005c016021804a003801200c80360088c9201ee01204780f201440170168029004c05a00a80120478092020803280580ba0038932100804a0b58086005807a5ec80561b69f76023409703b80d5004c0120108093021805a00a808e01b807200982e207d40430218021004c0820218916010861e3248d521008016016802a00c80b2156805e02388021d58b6e014801229080ee04682d602e4083021806d01ec61e008405b0218059018c60e000405b016847e02e405b02381ea03b80530048001012c086010403b021805d00dcdb63268036033a7066fa938a0a69b4e02e402f1949ed5003c00e05b81f5003c02e00380da00b80ce0a9814601c402f02180e5006c02607d40131838081003c09207a4003003800201e801200b811e02b801a0ba803a0fb8c0a025811500ec00e00682ea00a804a00380022c68092020402f03581a2035884e00a800e0008b1e035884600b9f7a0294013003800200e80d600480ae213871e00a80c268a8061004c00e00f9d8676089820019fbe00488ae00cc08607a400f003806a02b80b65d980b6047800e01681ba00c870201440b702b80d621380b5016c0ae0358c0201680b72118291016c0ae300800e01a8a1e07481ae035817a0a48ed67a9a7362b9879620c8aee768805a0128cee33f92fa018812209d9dfa4d8818902bc1a2035405302f83ba02d403304583ba042400f0038032014801203a804a0388c9a024847207a4053003829100cc05a003c0ea035800e00c884e02b811e006804e761805100cc19668a8c1d003c0ea0358c06003800600c40eb03581a22bda77902bc7923008c0621080ae04740c32ed8bca041407b0fb80bd00cc19600c8a1a08f406306480d5014c062049400f1cf800e0474027014808607a80b236aa5ee00a808601780b221281ea047a57295f865295a9f4201b8b460c48812055860a00980e9014c0b202481ea2468cbe00a8daa010805e1da884a014807a3ae8ebe0478a863b3a5d6247831202ea07a03081be01d890e0ae40532468daa267880200a81ea01c804201e811e8b8806e2dda14a0548802047876a06c82ba001860e18e831201487b2018816501ec04232380721da8cbe24c80f201f80760ae80063c5873e1ce807a7cba2e900cc032305402700980fd039c02629740d70098715034c0264d540a700993c1022c02611a408300993d501ec0269cc4077009904101cc0263f3406f00993c5015c026372404b0098dcd010c0264e7402300993d9007c0264de4017009866d002cc8a3108d1a902a021001c026001895a25b896225e817a00787922c9800a01a812e09485de576825644481ea08e845a01d81b5002c01e2c98a1a1e4817a7ef8b3a0028aba9c881da15980e62fa8c660969d821b79dee0de8a61002c02601e8b3a7ef801e2c9817a002800625e896225b895a063812e09495da095831e17581ea03580160108abe760401f009800a001a09a00f884a2109fbe28a807a1b3801e37297ea0ba401f0099072437400b05e800a2ce803e05e800a2ce80062868b260088069005c20a007400b009800a2c98b6280c800625e89762c3812e258896e256825283d825636188fe00f9fbe760801e476400b0028b2a28a803d002c006008803a002807a01a400b001897a07f800a35da51615585d27ad80220ca801601281aa07d400b001800a008c97a258896e25689f2576400b07f800625e803a01a87920ca8bea01e8d860028396024808e07a819a02981220d0a32679ea12d002c09202380ee07a4007009810e00887922868b260028bfe05e805600181127efa7220398c660969d8203480f677b405700880820228069002c022) (ReplayFast.packedGroup 3 0x1181d60068231004c00a001803600b813e02c8002003806e8b88eb63ae8e862a19e5e3e5a2f9001c0b200380860048022001886200a4007001801e02a401300180aa004802a007c042016401302c8086002800e2eb9ede3ad8eba3a19e5e4618942196a03a022a66201b40071da8039000c032021800224a88c1000c086230808601780720028002014898221a865a04d8d262e2898e8fb801e0c7814207380c67c9820291188aa07180120279495000c00a26081720008096007827a260800e00f806a01381e20e8805600181cea4d400b0218009016c19a035404b02680d5)) (q (ReplayFast.packedGroup 1 0x80b200c804a018400300481f600280060098036005802e02c8032000800e01c806e8b88eba2a187060c4a80e) (ReplayFast.packedGroup 0 0x0)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2193:=zu 41 1 [43,45,57] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2453:=zu 47 0 [43,39,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  intro h14 h16 h22 h24 h48 h70 h78 h88 h92 h93 h112 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u15 := (R u48 (R u16 (R u14 (zu 15 0 [14,13,47] (by decide)) 14) 16) 48)
  have u12 := (R u48 (R u16 (R u14 (zu 15 0 [13,11,47] (by decide)) 14) 16) 48)
  have u8 := (R u48 (R u16 (R u14 (zu 15 0 [13,7,47] (by decide)) 14) 16) 48)
  have u32 := (R u48 (R u16 (R u14 (zu 15 0 [13,31,47] (by decide)) 14) 16) 48)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u46 := (R u48 (R u45 (R u14 (zu 45 0 [44,47,13] (by decide)) 14) 45) 48)
  have u47 := (R u48 (R u45 (R u43 (zu 46 0 [47,44,42] (by decide)) 43) 45) 48)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28497 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zp true [14,62] [32] 0 1 (by decide)) u15 15),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1148,(R (zp true [14,37,62] [] 0 0 (by decide)) u15 15),Z1148,Z1148⟩,⟨Z2049,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z2049,Z2049⟩,⟨Z2878,(zp false [20,53,57] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨Z189,(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u15 15),Z189,Z189⟩,⟨Z1327,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u32 32) u126 126),Z1327,Z1327⟩,⟨(R u107 Z2241 107),(R (R (zp false [5,20,27] [] 0 0 (by decide)) u70 70) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3099,(zp false [39,51,57] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [11,19,25] [] 0 0 (by decide)) u12 12),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u22 (R u14 Z1536 14) 22),(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),(R u22 (R u14 Z1536 14) 22),(R u22 (R u14 Z1536 14) 22)⟩,⟨bk49.1.2.2.2.2.2,(zp false [9,18,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 9 3 (by decide))⟩,⟨⟨Z979,(R (zp true [11,41,62] [] 0 0 (by decide)) u12 12),Z979,Z979⟩,⟨Z1853,(zp false [18,51] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 59 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zp true [22,55] [32] 0 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1186,(R (zp true [19,22,31] [] 0 0 (by decide)) u32 32),Z1186,Z1186⟩,⟨Z2087,(zp false [3,18,63] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨Z2958,(zp false [24,51,53] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (zp true [7,19,59] [] 0 0 (by decide)) u8 8),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R Z1357 u92 92),(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,24,63] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u46 46)⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [11,22,62] [] 0 0 (by decide)) u12 12),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1607,(R (zp false [5,63] [46] 0 1 (by decide)) u70 70),Z1607,Z1607⟩,⟨bk113.2.1.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 25 2 (by decide))⟩,⟨⟨(R u24 Z996 24),(R (zp true [14,19,59] [] 0 0 (by decide)) u15 15),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1887,(zp false [24,30] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨(R (R Z2786 u86 86) u126 126),(zp false [17,51,57] [] 0 0 (by decide)),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩,(zb 62 3 (by decide))⟩⟩,⟨⟨⟨Z88,(R (zp true [31,59] [32] 0 1 (by decide)) u32 32),Z88,Z88⟩,⟨(R u24 (R u22 Z1214 22) 24),(R (zp true [19,31,62] [] 0 0 (by decide)) u32 32),(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,⟨(R Z2176 u46 46),(zp false [3,29,54] [] 0 0 (by decide)),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R Z2998 u126 126),(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z350,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u32 32),Z350,Z350⟩,⟨Z1412,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u32 32) u126 126),Z1412,Z1412⟩,⟨bk109.2.1.2.2.1,(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨(R Z774 u80 80),(R (zp true [11,26,55] [] 0 0 (by decide)) u12 12),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1675 u80 80) u88 88),(zp false [9,53] [46] 0 1 (by decide)),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨Z2651,(zp false [9,53,63] [] 0 0 (by decide)),Z2651,Z2651⟩,(zb 37 4 (by decide))⟩,⟨⟨Z1025,(R (zp true [14,25,37] [] 0 0 (by decide)) u15 15),Z1025,Z1025⟩,⟨Z1970,(zp false [29,51] [40] 1 0 (by decide)),Z1970,Z1970⟩,⟨Z2828,(zp false [18,29,63] [] 0 0 (by decide)),Z2828,Z2828⟩,(R (zp true [11,37] [32] 0 1 (by decide)) u12 12)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1310,(zp true [19,55,62] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [5,9,57] [] 0 0 (by decide)) u70 70),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3063,(zp false [29,51,53] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨(R u14 Z478 14),(R (zp true [7,59,62] [] 0 0 (by decide)) u8 8),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1499 93),(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨bk113.1.1.2.1.2.2,(zp false [6,20,29] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zu 63 1 [59,55,31] (by decide))⟩,⟨⟨(R Z931 u86 86),(R (R (zp true [11,35,61] [] 0 0 (by decide)) u12 12) u126 126),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1775,(zp false [17,51] [40] 1 0 (by decide)),Z1775,Z1775⟩,⟨Z2674,(zp false [17,20,57] [] 0 0 (by decide)),Z2674,Z2674⟩,(zb 47 3 (by decide))⟩,⟨⟨(R u22 Z1100 22),(R (R (zp true [14,31,37] [] 0 0 (by decide)) u15 15) u32 32),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z2018 u47 47),(zp false [51,53] [40] 1 0 (by decide)),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u24 Z2849 24),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R u24 Z2849 24),(R u24 Z2849 24)⟩,(R (zp true [14,25] [32] 0 1 (by decide)) u15 15)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [19,35] [32] 0 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u24 Z1152 24),(R (zp true [14,38,62] [] 0 0 (by decide)) u15 15),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u48 Z2054 48),(zp false [3,9,39] [] 0 0 (by decide)),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨(R Z2888 u88 88),(zp false [20,57,63] [] 0 0 (by decide)),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z193,(R (R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u15 15) u32 32),Z193,Z193⟩,⟨Z1339,(zp true [25,41,55] [] 0 0 (by decide)),Z1339,Z1339⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R Z3103 u92 92),(zp false [51,53,54] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [11,19,55] [] 0 0 (by decide)) u12 12),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u93 Z1546 93),(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨bk113.1.2.1.2.2.1,(zp false [9,20,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 18 3 (by decide))⟩,⟨⟨Z983,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u12 12) u126 126),Z983,Z983⟩,⟨Z1867,(zp false [18,57] [40] 1 0 (by decide)),Z1867,Z1867⟩,⟨Z2734,(zp false [17,29,33] [] 0 0 (by decide)),Z2734,Z2734⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [26,37] [32] 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1190,(R (zp true [19,25,31] [] 0 0 (by decide)) u32 32),Z1190,Z1190⟩,⟨(R Z2096 u112 112),(zp false [3,24,33] [] 0 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2975,(zp false [24,53,54] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z330,(R (zp true [7,22,59] [] 0 0 (by decide)) u8 8),Z330,Z330⟩,⟨Z1362,(R (zp true [31,35,55] [] 0 0 (by decide)) u32 32),Z1362,Z1362⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [5,27,57] [] 0 0 (by decide)) u70 70) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp true [11,25,37] [] 0 0 (by decide)) u12 12),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1611 93),(zp false [6,29] [40] 1 0 (by decide)),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk113.2.1.1.2.1,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 27 2 (by decide))⟩,⟨⟨(R u24 Z1000 24),(R (zp true [14,22,26] [] 0 0 (by decide)) u15 15),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨bk45.1.1.2.2.1,(zp false [24,63] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2797,(zp false [17,54,57] [] 0 0 (by decide)),Z2797,Z2797⟩,(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u32 32)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [31,62] [32] 0 1 (by decide)) u32 32),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1278,(zp true [19,37,38] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z2195,(zp false [3,53,57] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u32 32) u126 126),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1428,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u32 32) u126 126),Z1428,Z1428⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zu 63 0 [62,61,55] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,31,35] [] 0 0 (by decide)) u12 12) u32 32),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [17,20] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2660,(zp false [17,18,29] [] 0 0 (by decide)),Z2660,Z2660⟩,(zb 38 3 (by decide))⟩,⟨⟨(R Z1038 u88 88),(R (zp true [14,25,59] [] 0 0 (by decide)) u15 15),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1981,(zp false [29,54] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨Z2833,(zp false [18,51,53] [] 0 0 (by decide)),Z2833,Z2833⟩,(R (zp true [11,55] [16] 1 0 (by decide)) u12 12)⟩⟩,⟨⟨⟨Z174,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u12 12),Z174,Z174⟩,⟨Z1314,(R (zp true [22,25,31] [] 0 0 (by decide)) u32 32),Z1314,Z1314⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3073,(zp false [29,53,57] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨Z495,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u12 12) u15 15),Z495,Z495⟩,⟨(R u93 Z1504 93),(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk113.1.2.1.1.1,(zp false [6,29,53] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112) u126 126)⟩,⟨⟨Z936,(R (zp true [11,37,55] [] 0 0 (by decide)) u12 12),Z936,Z936⟩,⟨Z1782,(zp false [17,54] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨Z2678,(zp false [17,24,30] [] 0 0 (by decide)),Z2678,Z2678⟩,(zb 51 0 (by decide))⟩,⟨⟨(R u22 Z1104 22),(R (R (zp true [14,31,59] [] 0 0 (by decide)) u15 15) u32 32),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2026,(zp false [53,54] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨(R u24 Z2856 24),(zp false [20,29,51] [] 0 0 (by decide)),(R u24 Z2856 24),(R u24 Z2856 24)⟩,(R (R (zp true [14,31] [32] 0 1 (by decide)) u15 15) u32 32)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [19,62] [16] 1 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u24 Z1156 24),(R (zp true [14,41,62] [] 0 0 (by decide)) u15 15),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u48 Z2066 48),(zp false [3,17,29] [] 0 0 (by decide)),(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨(R Z2892 u88 88),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u15 15),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1343,(R (zp true [25,59,61] [] 0 0 (by decide)) u126 126),Z1343,Z1343⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [54,57,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [11,22,25] [] 0 0 (by decide)) u12 12),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R (R (R Z1593 u15 15) u29 29) u32 32),(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),(R (R (R Z1593 u15 15) u29 29) u32 32),(R (R (R Z1593 u15 15) u29 29) u32 32)⟩,⟨bk113.2.1.1.1.1,(zp false [9,20,57] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 21 4 (by decide))⟩,⟨⟨Z988,(R (zp true [14,19,25] [] 0 0 (by decide)) u15 15),Z988,Z988⟩,⟨Z1876,(zp false [20,29] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨(R u22 Z2754 22),(zp false [17,29,54] [] 0 0 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [31,35] [16] 1 0 (by decide)) u32 32),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1194,(zp true [19,26,37] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨(R Z2101 u112 112),(zp false [3,24,54] [] 0 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2987,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z2987,Z2987⟩⟩,⟨⟨Z334,(R (zp true [7,25,37] [] 0 0 (by decide)) u8 8),Z334,Z334⟩,⟨Z1385,(R (zp true [31,37,41] [] 0 0 (by decide)) u32 32),Z1385,Z1385⟩,⟨bk109.2.1.1.1.2,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u47 47)⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R (zp true [11,25,59] [] 0 0 (by decide)) u12 12),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1616,(zp false [9,18] [40] 1 0 (by decide)),Z1616,Z1616⟩,⟨Z2626,(zp false [9,30,53] [] 0 0 (by decide)),Z2626,Z2626⟩,(m.conC 11 (by decide))⟩,⟨⟨Z1004,(R (zp true [14,22,41] [] 0 0 (by decide)) u15 15),Z1004,Z1004⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2815,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z2815,Z2815⟩,(R (zp true [11,22] [32] 0 1 (by decide)) u12 12)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u93 Z1287 93),(zp true [19,38,41] [] 0 0 (by decide)),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2201,(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),Z2201,Z2201⟩,⟨bk107.2.2.2.1.2.1,(zp false [29,30,63] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u126 126),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R (R Z1438 u12 12) u32 32),(R (zp true [31,55,62] [] 0 0 (by decide)) u32 32),(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(R u48 (zu 63 0 [62,55,47] (by decide)) 48)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [11,31,55] [] 0 0 (by decide)) u12 12) u32 32),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1742,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1742,Z1742⟩,⟨Z2664,(zp false [17,18,54] [] 0 0 (by decide)),Z2664,Z2664⟩,(zb 41 2 (by decide))⟩,⟨⟨(R u93 Z1082 93),(R (zp true [14,26,35] [] 0 0 (by decide)) u15 15),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1991 u70 70),(zp false [29,63] [46] 0 1 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2837,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z2837,Z2837⟩,(R (R (zp true [11,61] [32] 0 1 (by decide)) u12 12) u126 126)⟩⟩,⟨⟨⟨Z179,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u12 12),Z179,Z179⟩,⟨Z1318,(R (zp true [22,31,38] [] 0 0 (by decide)) u32 32),Z1318,Z1318⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3078,(zp false [30,39,54] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨Z505,(R (R (zp true [11,14,37] [] 0 0 (by decide)) u12 12) u15 15),Z505,Z505⟩,⟨(R u93 Z1510 93),(zp false [3,20] [40] 1 0 (by decide)),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk113.1.2.1.1.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 3 0 (by decide))⟩,⟨⟨Z959,(R (zp true [11,38,41] [] 0 0 (by decide)) u12 12),Z959,Z959⟩,⟨bk107.1.1.2.2.1.1,(zp false [18,20] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,24,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 51 5 (by decide))⟩,⟨⟨(R u24 (R u22 Z1108 22) 24),(R (zp true [14,35,55] [] 0 0 (by decide)) u15 15),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨Z2034,(zp false [53,63] [40] 1 0 (by decide)),Z2034,Z2034⟩,⟨Z2861,(zp false [20,29,63] [] 0 0 (by decide)),Z2861,Z2861⟩,(R (zp true [14,41] [32] 0 1 (by decide)) u15 15)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [22,31] [16] 1 0 (by decide)) u32 32),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1161,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u15 15) u126 126),Z1161,Z1161⟩,⟨Z2079,(zp false [3,17,63] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨bk113.2.2.2.1.2.1,(zp false [24,29,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u15 15),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1353,(R (zp true [26,31,55] [] 0 0 (by decide)) u32 32),Z1353,Z1353⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [11,22,41] [] 0 0 (by decide)) u12 12),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1602 93),(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,24,33] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 24 0 (by decide))⟩,⟨⟨Z992,(R (zp true [14,19,37] [] 0 0 (by decide)) u15 15),Z992,Z992⟩,⟨Z1882,(zp false [20,53] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨(R (R Z2782 u86 86) u126 126),(zp false [17,33,57] [] 0 0 (by decide)),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,(zb 62 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [31,38] [32] 0 1 (by decide)) u32 32),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z1198 u88 88),(R (zp true [19,31,41] [] 0 0 (by decide)) u32 32),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,29,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z2994 u126 126),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z344,(R (zp true [7,26,37] [] 0 0 (by decide)) u8 8),Z344,Z344⟩,⟨(R Z1408 u92 92),(R (zp true [31,37,62] [] 0 0 (by decide)) u32 32),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨Z761,(R (zp true [11,26,35] [] 0 0 (by decide)) u12 12),Z761,Z761⟩,⟨Z1655,(zp false [9,33] [46] 0 1 (by decide)),Z1655,Z1655⟩,⟨Z2647,(zp false [9,51,53] [] 0 0 (by decide)),Z2647,Z2647⟩,(zb 33 5 (by decide))⟩,⟨⟨(R u24 Z1008 24),(R (zp true [14,22,62] [] 0 0 (by decide)) u15 15),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1956,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z1956,Z1956⟩,⟨Z2820,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),Z2820,Z2820⟩,(R (zp true [11,26] [32] 0 1 (by decide)) u12 12)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [37,62] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1304,(zp true [19,41,59] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨Z2205,(R (zp false [5,9,29] [] 0 0 (by decide)) u70 70),Z2205,Z2205⟩,⟨bk107.2.2.2.2.2.1,(zp false [29,33,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [7,55,59] [] 0 0 (by decide)) u8 8),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u93 Z1495 93),(zp true [41,55,59] [] 0 0 (by decide)),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk113.1.1.1.2.2.1,(zp false [6,17,24] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(R u48 (zu 63 0 [59,55,47] (by decide)) 48)⟩,⟨⟨Z923,(R (zp true [11,35,38] [] 0 0 (by decide)) u12 12),Z923,Z923⟩,⟨Z1769,(zp false [17,30] [40] 1 0 (by decide)),Z1769,Z1769⟩,⟨Z2670,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2670,Z2670⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u24 (R u22 Z1096 22) 24),(R (zp true [14,26,59] [] 0 0 (by decide)) u15 15),(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨(R Z1995 u70 70),(zp false [30,63] [40] 1 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2841,(zp false [20,24,53] [] 0 0 (by decide)),Z2841,Z2841⟩,(R (zp true [14,19] [32] 0 1 (by decide)) u15 15)⟩⟩,⟨⟨⟨Z185,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u8 8) u12 12),Z185,Z185⟩,⟨Z1322,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u32 32) u126 126),Z1322,Z1322⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3089,(zp false [33,39,57] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨Z509,(R (R (zp true [11,14,59] [] 0 0 (by decide)) u12 12) u15 15),Z509,Z509⟩,⟨(R u93 Z1516 93),(zp false [3,29] [46] 0 1 (by decide)),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨bk49.1.2.1.2.2.2,(zp false [9,17,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 6 0 (by decide))⟩,⟨⟨Z969,(R (zp true [11,38,62] [] 0 0 (by decide)) u12 12),Z969,Z969⟩,⟨Z1833,(zp false [18,29] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 55 0 (by decide))⟩,⟨⟨(R u22 Z1112 22),(R (zp true [14,37,41] [] 0 0 (by decide)) u15 15),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2044,(R (zp false [3,5,9] [] 0 0 (by decide)) u70 70),Z2044,Z2044⟩,⟨Z2871,(zp false [20,33,63] [] 0 0 (by decide)),Z2871,Z2871⟩,(R (zp true [14,59] [32] 0 1 (by decide)) u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zp true [19,25] [16] 1 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u24 Z1149 24),(R (zp true [14,38,41] [] 0 0 (by decide)) u15 15),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2050,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),Z2050,Z2050⟩,⟨Z2880,(zp false [20,53,63] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨Z190,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u15 15),Z190,Z190⟩,⟨Z1332,(R (zp true [25,31,62] [] 0 0 (by decide)) u32 32),Z1332,Z1332⟩,⟨Z2242,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),Z2242,Z2242⟩,⟨(R Z3100 u92 92),(zp false [39,53,54] [] 0 0 (by decide)),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [11,19,26] [] 0 0 (by decide)) u12 12),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u22 Z1537 22),(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨bk113.1.2.2.1.1,(zp false [9,18,63] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 13 5 (by decide))⟩,⟨⟨Z980,(R (zp true [11,55,59] [] 0 0 (by decide)) u12 12),Z980,Z980⟩,⟨Z1856,(zp false [18,51] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [25,26] [16] 1 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1187,(zp true [19,22,38] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z2088,(zp false [3,20,24] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨Z2959,(zp false [24,51,54] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R (R Z324 u8 8) u15 15),(R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u126 126),(R (R Z324 u8 8) u15 15),(R (R Z324 u8 8) u15 15)⟩,⟨(R Z1359 u92 92),(R (zp true [31,35,37] [] 0 0 (by decide)) u32 32),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u92 92),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u46 46)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [11,25,26] [] 0 0 (by decide)) u12 12),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1608,(zp false [6,17] [40] 1 0 (by decide)),Z1608,Z1608⟩,⟨bk113.2.1.2.1.2.1,(zp false [9,24,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 25 5 (by decide))⟩,⟨⟨Z997,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u15 15) u126 126),Z997,Z997⟩,⟨Z1888,(zp false [24,53] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨Z2787,(zp false [17,51,63] [] 0 0 (by decide)),Z2787,Z2787⟩,(zb 62 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (zp true [31,61] [16] 1 0 (by decide)) u32 32) u126 126),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u32 32),(zp true [19,35,37] [] 0 0 (by decide)),(R (R u24 (R Z1226 u8 8) 24) u32 32),(R (R u24 (R Z1226 u8 8) 24) u32 32)⟩,⟨(R Z2177 u46 46),(zp false [3,29,63] [] 0 0 (by decide)),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z2999,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z351,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u32 32),Z351,Z351⟩,⟨Z1415,(R (zp true [31,38,62] [] 0 0 (by decide)) u32 32),Z1415,Z1415⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨(R Z775 u80 80),(R (zp true [11,26,59] [] 0 0 (by decide)) u12 12),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(zp false [9,57] [40] 1 0 (by decide)),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨Z2653,(zp false [17,18,20] [] 0 0 (by decide)),Z2653,Z2653⟩,(zb 38 0 (by decide))⟩,⟨⟨Z1031,(R (zp true [14,25,38] [] 0 0 (by decide)) u15 15),Z1031,Z1031⟩,⟨Z1972,(zp false [29,53] [40] 1 0 (by decide)),Z1972,Z1972⟩,⟨Z2830,(zp false [18,30,54] [] 0 0 (by decide)),Z2830,Z2830⟩,(R (zp true [11,38] [32] 0 1 (by decide)) u12 12)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(zp true [59,62] [32] 0 1 (by decide)),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1311,(R (zp true [19,59,61] [] 0 0 (by decide)) u126 126),Z1311,Z1311⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [5,9,63] [] 0 0 (by decide)) u70 70),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3065,(zp false [29,51,54] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨(R Z483 u12 12),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u126 126),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1500 93),(R (zp true [55,59,61] [] 0 0 (by decide)) u126 126),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨bk113.1.1.2.2.1,(zp false [6,24,53] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u126 126)⟩,⟨⟨(R Z932 u86 86),(R (zp true [11,35,62] [] 0 0 (by decide)) u12 12),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1779,(zp false [17,51] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨Z2675,(zp false [17,20,63] [] 0 0 (by decide)),Z2675,Z2675⟩,(zb 47 4 (by decide))⟩,⟨⟨(R u22 Z1101 22),(R (R (zp true [14,31,38] [] 0 0 (by decide)) u15 15) u32 32),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z2020 u47 47),(zp false [51,57] [40] 1 0 (by decide)),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u24 Z2850 24),(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),(R u24 Z2850 24),(R u24 Z2850 24)⟩,(R (zp true [14,26] [16] 1 0 (by decide)) u15 15)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [19,55] [32] 0 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u24 Z1153 24),(R (zp true [14,41,55] [] 0 0 (by decide)) u15 15),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u48 Z2057 48),(zp false [3,9,53] [] 0 0 (by decide)),(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨(R Z2889 u88 88),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z194,(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u15 15),Z194,Z194⟩,⟨Z1340,(zp true [25,55,59] [] 0 0 (by decide)),Z1340,Z1340⟩,⟨(R u48 bk43.2.1.2.2.2.1 48),(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),(R u48 bk43.2.1.2.2.2.1 48),(R u48 bk43.2.1.2.2.2.1 48)⟩,⟨(R Z3104 u92 92),(zp false [51,53,57] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [11,19,59] [] 0 0 (by decide)) u12 12),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R (R (R Z1571 u78 78) u86 86) u126 126),(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126)⟩,⟨bk113.1.2.2.2.2.1,(zp false [9,20,33] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 18 4 (by decide))⟩,⟨⟨Z984,(R (zp true [11,59,62] [] 0 0 (by decide)) u12 12),Z984,Z984⟩,⟨Z1869,(zp false [18,63] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨Z2748,(zp false [17,29,39] [] 0 0 (by decide)),Z2748,Z2748⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [26,59] [16] 1 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1191,(R (zp true [19,25,61] [] 0 0 (by decide)) u126 126),Z1191,Z1191⟩,⟨(R Z2097 u112 112),(zp false [3,24,39] [] 0 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2976,(zp false [24,53,57] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨Z331,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u126 126),Z331,Z331⟩,⟨Z1364,(R (zp true [31,35,59] [] 0 0 (by decide)) u32 32),Z1364,Z1364⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u70 70) u92 92),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (zp true [11,25,38] [] 0 0 (by decide)) u12 12),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1612 93),(zp false [6,30] [40] 1 0 (by decide)),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 30 2 (by decide))⟩,⟨⟨(R u24 Z1001 24),(R (R (zp true [14,22,31] [] 0 0 (by decide)) u15 15) u32 32),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨bk109.1.1.2.1.1,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2801,(zp false [17,57,63] [] 0 0 (by decide)),Z2801,Z2801⟩,(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u32 32)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [35,37] [32] 0 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R Z1280 u29 29),(zp true [19,37,41] [] 0 0 (by decide)),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2197,(zp false [3,53,63] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u32 32),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R (R Z1434 u12 12) u32 32),(R (zp true [31,41,62] [] 0 0 (by decide)) u32 32),(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,⟨(R u48 (R u16 Z2453 16) 48),(R (zp false [5,51,63] [] 0 0 (by decide)) u70 70),(R u48 (R u16 Z2453 16) 48),(R u48 (R u16 Z2453 16) 48)⟩,(R u48 (zu 63 0 [62,61,47] (by decide)) 48)⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [11,31,37] [] 0 0 (by decide)) u12 12) u32 32),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [17,20] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2661,(zp false [17,18,39] [] 0 0 (by decide)),Z2661,Z2661⟩,(zb 38 4 (by decide))⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R (zp true [14,25,61] [] 0 0 (by decide)) u15 15) u126 126),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1983,(zp false [29,57] [40] 1 0 (by decide)),Z1983,Z1983⟩,⟨Z2834,(zp false [18,53,57] [] 0 0 (by decide)),Z2834,Z2834⟩,(R (zp true [11,55] [32] 0 1 (by decide)) u12 12)⟩⟩,⟨⟨⟨Z175,(R (R (zp true [7,11,25] [] 0 0 (by decide)) u8 8) u12 12),Z175,Z175⟩,⟨Z1315,(zp true [22,25,37] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp false [5,17,27] [] 0 0 (by decide)) u70 70) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3074,(zp false [29,53,63] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨Z499,(R (R (zp true [11,14,26] [] 0 0 (by decide)) u12 12) u15 15),Z499,Z499⟩,⟨(R u93 Z1506 93),(zp false [3,9] [46] 0 1 (by decide)),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk113.1.1.2.2.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(m.conC 3 (by decide))⟩,⟨⟨Z941,(R (zp true [11,37,59] [] 0 0 (by decide)) u12 12),Z941,Z941⟩,⟨bk43.1.1.2.1.2.2,(zp false [17,57] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2679,(zp false [17,24,33] [] 0 0 (by decide)),Z2679,Z2679⟩,(zb 51 1 (by decide))⟩,⟨⟨(R u22 Z1105 22),(R (R (R (zp true [14,31,61] [] 0 0 (by decide)) u15 15) u32 32) u126 126),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2028,(zp false [53,54] [46] 0 1 (by decide)),Z2028,Z2028⟩,⟨(R u24 Z2858 24),(zp false [20,29,53] [] 0 0 (by decide)),(R u24 Z2858 24),(R u24 Z2858 24)⟩,(R (zp true [14,35] [32] 0 1 (by decide)) u15 15)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [22,26] [16] 1 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u24 Z1157 24),(R (zp true [14,55,59] [] 0 0 (by decide)) u15 15),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R Z2072 u8 8),(zp false [3,17,39] [] 0 0 (by decide)),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨bk49.2.2.2.1.1,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u8 8) u15 15),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1350,(zp true [25,59,62] [] 0 0 (by decide)),Z1350,Z1350⟩,⟨bk107.2.1.2.2.1.1,(R (R (zp false [5,24,27] [] 0 0 (by decide)) u70 70) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R u109 (R u93 (zu 60 1 [62,44,28] (by decide)) 93) 109)⟩,⟨⟨Z559,(R (zp true [11,22,26] [] 0 0 (by decide)) u12 12),Z559,Z559⟩,⟨(R u93 Z1599 93),(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk113.1.2.2.2.2.2,(zp false [9,20,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 23 0 (by decide))⟩,⟨⟨Z989,(R (zp true [14,19,26] [] 0 0 (by decide)) u15 15),Z989,Z989⟩,⟨Z1877,(zp false [20,29] [46] 0 1 (by decide)),Z1877,Z1877⟩,⟨Z2763,(zp false [17,29,57] [] 0 0 (by decide)),Z2763,Z2763⟩,(zb 61 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [31,35] [32] 0 1 (by decide)) u32 32),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z1195 u88 88),(zp true [19,26,59] [] 0 0 (by decide)),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2988,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z2988,Z2988⟩⟩,⟨⟨Z335,(R (zp true [7,25,59] [] 0 0 (by decide)) u8 8),Z335,Z335⟩,⟨Z1403,(R (zp true [31,37,55] [] 0 0 (by decide)) u32 32),Z1403,Z1403⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u47 47)⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (R (zp true [11,25,61] [] 0 0 (by decide)) u12 12) u126 126),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1617,(zp false [9,20] [40] 1 0 (by decide)),Z1617,Z1617⟩,⟨Z2628,(zp false [9,30,57] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 33 1 (by decide))⟩,⟨⟨Z1005,(R (zp true [14,22,55] [] 0 0 (by decide)) u15 15),Z1005,Z1005⟩,⟨Z1939,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z1939,Z1939⟩,⟨Z2817,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z2817,Z2817⟩,(R (zp true [11,25] [16] 1 0 (by decide)) u12 12)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [37,38] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1290,(zp true [19,38,55] [] 0 0 (by decide)),Z1290,Z1290⟩,⟨Z2202,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),Z2202,Z2202⟩,⟨bk107.2.2.2.1.1,(zp false [29,33,39] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z406,(R (zp true [7,37,55] [] 0 0 (by decide)) u8 8),Z406,Z406⟩,⟨(R (R Z1439 u12 12) u32 32),(R (R (zp true [31,59,61] [] 0 0 (by decide)) u32 32) u126 126),(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [5,54,63] [] 0 0 (by decide)) u70 70),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zu 63 0 [61,59,55] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,31,59] [] 0 0 (by decide)) u12 12) u32 32),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1754,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1754,Z1754⟩,⟨Z2665,(zp false [17,18,57] [] 0 0 (by decide)),Z2665,Z2665⟩,(zb 41 4 (by decide))⟩,⟨⟨(R u93 Z1083 93),(R (zp true [14,26,37] [] 0 0 (by decide)) u15 15),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1992 u70 70),(zp false [30,51] [40] 1 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2838,(zp false [20,24,33] [] 0 0 (by decide)),Z2838,Z2838⟩,(R (zp true [11,62] [16] 1 0 (by decide)) u12 12)⟩⟩,⟨⟨⟨Z180,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u12 12),Z180,Z180⟩,⟨Z1319,(R (zp true [22,31,41] [] 0 0 (by decide)) u32 32),Z1319,Z1319⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3079,(zp false [30,53,57] [] 0 0 (by decide)),Z3079,Z3079⟩⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [11,14,38] [] 0 0 (by decide)) u12 12) u15 15),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1513 93),(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨bk113.1.1.1.1.1,(zp false [9,17,24] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 3 2 (by decide))⟩,⟨⟨Z960,(R (zp true [11,38,55] [] 0 0 (by decide)) u12 12),Z960,Z960⟩,⟨bk107.1.1.2.2.2.2,(zp false [18,24] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.2.1.2.1,(zp false [17,24,54] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 54 0 (by decide))⟩,⟨⟨(R u24 (R u22 Z1109 22) 24),(R (zp true [14,35,59] [] 0 0 (by decide)) u15 15),(R u24 (R u22 Z1109 22) 24),(R u24 (R u22 Z1109 22) 24)⟩,⟨Z2038,(zp false [53,63] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨Z2867,(zp false [20,30,53] [] 0 0 (by decide)),Z2867,Z2867⟩,(R (zp true [14,55] [16] 1 0 (by decide)) u15 15)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [22,31] [32] 0 1 (by decide)) u32 32),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1165,(R (zp true [14,59,62] [] 0 0 (by decide)) u15 15),Z1165,Z1165⟩,⟨Z2081,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z2081,Z2081⟩,⟨bk113.2.2.2.2.2.2,(zp false [24,30,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z244 u70 70),(R (zp true [7,19,22] [] 0 0 (by decide)) u8 8),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1354 u92 92),(R (zp true [26,31,59] [] 0 0 (by decide)) u32 32),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.2.2.1.1.1,(R (zp false [5,24,51] [] 0 0 (by decide)) u70 70),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨(R Z613 u80 80),(R (zp true [11,22,55] [] 0 0 (by decide)) u12 12),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1603,(R (zp false [5,54] [46] 0 1 (by decide)) u70 70),Z1603,Z1603⟩,⟨bk49.2.1.1.2.2.2,(zp false [9,24,39] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 24 1 (by decide))⟩,⟨⟨Z993,(R (zp true [14,19,38] [] 0 0 (by decide)) u15 15),Z993,Z993⟩,⟨Z1884,(zp false [20,57] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨(R Z2783 u86 86),(zp false [17,39,57] [] 0 0 (by decide)),(R Z2783 u86 86),(R Z2783 u86 86)⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [31,41] [32] 0 1 (by decide)) u32 32),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u24 (R u22 Z1202 22) 24),(R (zp true [19,31,55] [] 0 0 (by decide)) u32 32),(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,29,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z2995 u126 126),(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z346,(R (zp true [7,26,59] [] 0 0 (by decide)) u8 8),Z346,Z346⟩,⟨(R Z1409 u92 92),(R (zp true [31,38,41] [] 0 0 (by decide)) u32 32),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.1.2.1.1.2,(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨Z764,(R (zp true [11,26,37] [] 0 0 (by decide)) u12 12),Z764,Z764⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(zp false [9,39] [46] 0 1 (by decide)),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨Z2648,(zp false [9,51,54] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 35 2 (by decide))⟩,⟨⟨Z1009,(R (zp true [14,25,26] [] 0 0 (by decide)) u15 15),Z1009,Z1009⟩,⟨Z1959,(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),Z1959,Z1959⟩,⟨Z2821,(zp false [18,29,30] [] 0 0 (by decide)),Z2821,Z2821⟩,(R (R (zp true [11,31] [16] 1 0 (by decide)) u12 12) u32 32)⟩⟩,⟨⟨⟨Z141,(zp true [55,59] [32] 0 1 (by decide)),Z141,Z141⟩,⟨Z1307,(zp true [19,41,62] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨Z2206,(R (zp false [5,9,33] [] 0 0 (by decide)) u70 70),Z2206,Z2206⟩,⟨bk107.2.2.1.2.2.1,(zp false [29,39,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [7,55,61] [] 0 0 (by decide)) u8 8) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u93 Z1496 93),(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨bk113.1.1.1.2.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zu 63 1 [62,59,55] (by decide))⟩,⟨⟨Z924,(R (zp true [11,35,41] [] 0 0 (by decide)) u12 12),Z924,Z924⟩,⟨Z1771,(zp false [17,33] [40] 1 0 (by decide)),Z1771,Z1771⟩,⟨Z2671,(zp false [17,20,29] [] 0 0 (by decide)),Z2671,Z2671⟩,(zb 47 0 (by decide))⟩,⟨⟨(R u24 (R u22 Z1097 22) 24),(R (R (zp true [14,26,61] [] 0 0 (by decide)) u15 15) u126 126),(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨Z1996,(zp false [30,63] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨(R u24 Z2844 24),(zp false [20,24,57] [] 0 0 (by decide)),(R u24 Z2844 24),(R u24 Z2844 24)⟩,(R (zp true [14,22] [16] 1 0 (by decide)) u15 15)⟩⟩,⟨⟨⟨Z186,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u12 12),Z186,Z186⟩,⟨Z1323,(R (zp true [22,31,62] [] 0 0 (by decide)) u32 32),Z1323,Z1323⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3090,(zp false [33,53,57] [] 0 0 (by decide)),Z3090,Z3090⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R (zp true [11,14,61] [] 0 0 (by decide)) u12 12) u15 15) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1517 93),(zp false [3,51] [40] 1 0 (by decide)),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk49.1.2.2.1.1,(zp false [9,17,53] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 6 3 (by decide))⟩,⟨⟨Z970,(R (zp true [11,41,55] [] 0 0 (by decide)) u12 12),Z970,Z970⟩,⟨Z1837,(zp false [18,29] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨bk113.2.2.1.1.1,(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 55 3 (by decide))⟩,⟨⟨(R u22 Z1114 22),(R (zp true [14,37,55] [] 0 0 (by decide)) u15 15),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2046,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z2046,Z2046⟩,⟨Z2872,(zp false [20,39,53] [] 0 0 (by decide)),Z2872,Z2872⟩,(R (R (zp true [14,61] [16] 1 0 (by decide)) u15 15) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zp true [19,26] [16] 1 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1150 24),(R (zp true [14,38,59] [] 0 0 (by decide)) u15 15),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u48 Z2051 48),(zp false [3,6,29] [] 0 0 (by decide)),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2883,(zp false [20,54,57] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨Z191,(R (R (zp true [7,14,25] [] 0 0 (by decide)) u8 8) u15 15),Z191,Z191⟩,⟨Z1333,(R (zp true [25,37,61] [] 0 0 (by decide)) u126 126),Z1333,Z1333⟩,⟨(R u48 bk43.2.1.2.1.2.2 48),(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),(R u48 bk43.2.1.2.1.2.2 48),(R u48 bk43.2.1.2.1.2.2 48)⟩,⟨(R Z3101 u92 92),(zp false [39,53,57] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u12 12) u32 32),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u14 Z1538 14),(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨bk113.1.2.2.1.2.1,(zp false [9,20,24] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 18 0 (by decide))⟩,⟨⟨Z981,(R (R (zp true [11,55,61] [] 0 0 (by decide)) u12 12) u126 126),Z981,Z981⟩,⟨Z1862,(zp false [18,53] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨Z35,(R (zp true [26,31] [16] 1 0 (by decide)) u32 32),Z35,Z35⟩,⟨Z1188,(zp true [19,22,55] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z2091,(zp false [3,20,29] [] 0 0 (by decide)),Z2091,Z2091⟩,⟨Z2962,(zp false [24,51,57] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨Z328,(R (zp true [7,19,62] [] 0 0 (by decide)) u8 8),Z328,Z328⟩,⟨Z1360,(R (zp true [31,35,38] [] 0 0 (by decide)) u32 32),Z1360,Z1360⟩,⟨bk109.1.2.2.2.2.2,(R (R (zp false [5,27,39] [] 0 0 (by decide)) u70 70) u92 92),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u46 46)⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u12 12) u32 32),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u93 Z1609 93),(zp false [6,18] [40] 1 0 (by decide)),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨bk113.2.1.2.1.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 26 2 (by decide))⟩,⟨⟨Z998,(R (zp true [14,19,62] [] 0 0 (by decide)) u15 15),Z998,Z998⟩,⟨Z1889,(zp false [24,53] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨Z2795,(zp false [17,53,57] [] 0 0 (by decide)),Z2795,Z2795⟩,(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u12 12)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (R (zp true [31,61] [32] 0 1 (by decide)) u32 32) u126 126),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1254,(zp true [19,35,41] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R Z2178 u46 46),(zp false [3,33,57] [] 0 0 (by decide)),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z352,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u32 32),Z352,Z352⟩,⟨Z1417,(R (zp true [31,41,55] [] 0 0 (by decide)) u32 32),Z1417,Z1417⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [5,39,57] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(m.sepC 63 (by decide))⟩,⟨⟨Z776,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u12 12) u126 126),Z776,Z776⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(zp false [17,18] [40] 1 0 (by decide)),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨Z2654,(zp false [17,18,24] [] 0 0 (by decide)),Z2654,Z2654⟩,(zb 38 1 (by decide))⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (zp true [14,25,41] [] 0 0 (by decide)) u15 15),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1975,(zp false [29,53] [46] 0 1 (by decide)),Z1975,Z1975⟩,⟨Z2831,(zp false [18,30,63] [] 0 0 (by decide)),Z2831,Z2831⟩,(R (zp true [11,41] [16] 1 0 (by decide)) u12 12)⟩⟩,⟨⟨⟨Z172,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z172,Z172⟩,⟨Z1312,(zp true [19,59,62] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨(R (R u43 Z2225 43) u47 47),(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3067,(zp false [29,51,63] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z488,(R (R (zp true [11,14,19] [] 0 0 (by decide)) u12 12) u15 15),Z488,Z488⟩,⟨(R u93 Z1501 93),(zp true [55,59,62] [] 0 0 (by decide)),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨bk113.1.1.2.1.2.1,(zp false [6,29,33] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112) u126 126)⟩,⟨⟨Z933,(R (zp true [11,37,38] [] 0 0 (by decide)) u12 12),Z933,Z933⟩,⟨Z1780,(zp false [17,53] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨Z2676,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2676,Z2676⟩,(m.conC 10 (by decide))⟩,⟨⟨(R u22 Z1102 22),(R (R (zp true [14,31,41] [] 0 0 (by decide)) u15 15) u32 32),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z2021 u47 47),(zp false [51,63] [40] 1 0 (by decide)),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u24 Z2853 24),(zp false [20,29,33] [] 0 0 (by decide)),(R u24 Z2853 24),(R u24 Z2853 24)⟩,(R (zp true [14,26] [32] 0 1 (by decide)) u15 15)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [19,59] [16] 1 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u24 Z1154 24),(R (zp true [14,41,59] [] 0 0 (by decide)) u15 15),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u48 Z2060 48),(zp false [3,17,18] [] 0 0 (by decide)),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨(R Z2890 u88 88),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u15 15),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1341,(R (zp true [25,55,61] [] 0 0 (by decide)) u126 126),Z1341,Z1341⟩,⟨(R u48 bk43.2.1.2.2.2.2 48),(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),(R u48 bk43.2.1.2.2.2.2 48),(R u48 bk43.2.1.2.2.2.2 48)⟩,⟨bk45.2.2.2.2.1.1,(zp false [51,53,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u12 12) u126 126),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1572,(R (R (zp false [5,27] [40] 1 0 (by decide)) u70 70) u92 92),Z1572,Z1572⟩,⟨bk113.1.2.2.2.1,(zp false [9,20,51] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 18 5 (by decide))⟩,⟨⟨Z985,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u12 12) u126 126),Z985,Z985⟩,⟨Z1873,(zp false [20,24] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨(R u22 Z2749 22),(zp false [17,29,51] [] 0 0 (by decide)),(R u22 Z2749 22),(R u22 Z2749 22)⟩,(zb 61 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1192,(zp true [19,25,62] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨(R Z2099 u112 112),(zp false [3,24,51] [] 0 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2982,(zp false [24,53,63] [] 0 0 (by decide)),Z2982,Z2982⟩⟩,⟨⟨Z332,(R (zp true [7,22,62] [] 0 0 (by decide)) u8 8),Z332,Z332⟩,⟨Z1365,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u32 32) u126 126),Z1365,Z1365⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u47 47)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (zp true [11,25,41] [] 0 0 (by decide)) u12 12),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1613 93),(zp false [6,53] [40] 1 0 (by decide)),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 30 3 (by decide))⟩,⟨⟨(R u24 Z1002 24),(R (zp true [14,22,35] [] 0 0 (by decide)) u15 15),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨bk109.1.1.2.2.1,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2807,(zp false [18,20,29] [] 0 0 (by decide)),Z2807,Z2807⟩,(R (R (zp true [11,14] [16] 1 0 (by decide)) u12 12) u15 15)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [35,38] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u93 Z1281 93),(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2199,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),Z2199,Z2199⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (zp true [7,35,37] [] 0 0 (by decide)) u8 8),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R Z1435 u32 32),(R (zp true [31,55,59] [] 0 0 (by decide)) u32 32),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u48 (R u16 Z2455 16) 48),(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,(zu 63 0 [62,59,55] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,31,38] [] 0 0 (by decide)) u12 12) u32 32),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [17,24] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2662,(zp false [17,18,51] [] 0 0 (by decide)),Z2662,Z2662⟩,(zb 39 1 (by decide))⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (zp true [14,25,62] [] 0 0 (by decide)) u15 15),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1986,(zp false [29,57] [46] 0 1 (by decide)),Z1986,Z1986⟩,⟨Z2835,(zp false [18,53,63] [] 0 0 (by decide)),Z2835,Z2835⟩,(R (zp true [11,59] [32] 0 1 (by decide)) u12 12)⟩⟩,⟨⟨⟨Z176,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u12 12),Z176,Z176⟩,⟨Z1316,(R (zp true [22,26,31] [] 0 0 (by decide)) u32 32),Z1316,Z1316⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3075,(zp false [29,54,63] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨Z500,(R (R (R (zp true [11,14,31] [] 0 0 (by decide)) u12 12) u15 15) u32 32),Z500,Z500⟩,⟨(R u93 Z1507 93),(zp false [3,17] [40] 1 0 (by decide)),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk113.1.1.2.2.2.1,(zp false [6,29,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 0 4 (by decide))⟩,⟨⟨Z957,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u12 12) u126 126),Z957,Z957⟩,⟨bk107.1.1.2.1.2.2,(zp false [17,63] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2680,(zp false [17,24,39] [] 0 0 (by decide)),Z2680,Z2680⟩,(zb 51 2 (by decide))⟩,⟨⟨(R u24 (R u22 Z1106 22) 24),(R (R (zp true [14,31,62] [] 0 0 (by decide)) u15 15) u32 32),(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨Z2029,(zp false [53,57] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨(R u24 Z2859 24),(zp false [20,29,54] [] 0 0 (by decide)),(R u24 Z2859 24),(R u24 Z2859 24)⟩,(R (zp true [14,37] [32] 0 1 (by decide)) u15 15)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [22,26] [32] 0 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u24 Z1158 24),(R (R (zp true [14,55,61] [] 0 0 (by decide)) u15 15) u126 126),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2076,(zp false [3,17,51] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u15 15),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1351,(R (zp true [25,61,62] [] 0 0 (by decide)) u126 126),Z1351,Z1351⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u109 (R u93 (zu 60 1 [56,44,28] (by decide)) 93) 109)⟩,⟨⟨Z593,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u12 12) u32 32),Z593,Z593⟩,⟨(R u93 Z1600 93),(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨bk113.1.2.1.2.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 23 2 (by decide))⟩,⟨⟨(R u24 Z990 24),(R (R (zp true [14,19,31] [] 0 0 (by decide)) u15 15) u32 32),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1879,(zp false [20,33] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨Z2772,(zp false [17,29,63] [] 0 0 (by decide)),Z2772,Z2772⟩,(zb 61 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [31,37] [32] 0 1 (by decide)) u32 32),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R Z1196 u88 88),(R (zp true [19,31,35] [] 0 0 (by decide)) u32 32),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2992,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z2992,Z2992⟩⟩,⟨⟨Z336,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u8 8) u126 126),Z336,Z336⟩,⟨Z1404,(R (zp true [31,37,59] [] 0 0 (by decide)) u32 32),Z1404,Z1404⟩,⟨bk109.1.2.2.1.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨(R u14 Z688 14),(R (zp true [11,25,62] [] 0 0 (by decide)) u12 12),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1618,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1618,Z1618⟩,⟨Z2645,(zp false [9,33,53] [] 0 0 (by decide)),Z2645,Z2645⟩,(zb 33 3 (by decide))⟩,⟨⟨(R u24 Z1006 24),(R (zp true [14,22,59] [] 0 0 (by decide)) u15 15),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1943,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z1943,Z1943⟩,⟨Z2818,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2818,Z2818⟩,(R (zp true [11,25] [32] 0 1 (by decide)) u12 12)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [37,55] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u93 Z1292 93),(zp true [19,38,62] [] 0 0 (by decide)),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2203,(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),Z2203,Z2203⟩,⟨bk107.2.2.1.2.2.2,(zp false [29,33,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [7,37,59] [] 0 0 (by decide)) u8 8),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u93 Z1493 93),(R (zp true [31,59,62] [] 0 0 (by decide)) u32 32),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u48 (zu 63 0 [61,59,47] (by decide)) 48)⟩,⟨⟨Z883,(R (R (R (zp true [11,31,61] [] 0 0 (by decide)) u12 12) u32 32) u126 126),Z883,Z883⟩,⟨Z1756,(zp false [17,29] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨Z2667,(zp false [17,18,63] [] 0 0 (by decide)),Z2667,Z2667⟩,(zb 41 5 (by decide))⟩,⟨⟨(R u93 Z1088 93),(R (zp true [14,26,41] [] 0 0 (by decide)) u15 15),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1993 u70 70),(zp false [30,53] [40] 1 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2839,(zp false [20,24,39] [] 0 0 (by decide)),Z2839,Z2839⟩,(R (zp true [11,62] [32] 0 1 (by decide)) u12 12)⟩⟩,⟨⟨⟨Z181,(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u12 12),Z181,Z181⟩,⟨Z1320,(R (zp true [22,31,55] [] 0 0 (by decide)) u32 32),Z1320,Z1320⟩,⟨bk107.1.2.2.1.1,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3080,(zp false [30,54,57] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [11,14,41] [] 0 0 (by decide)) u12 12) u15 15),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1514 93),(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u113 Z2521 113),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 3 4 (by decide))⟩,⟨⟨Z967,(R (zp true [11,38,59] [] 0 0 (by decide)) u12 12),Z967,Z967⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.2.1.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(m.conC 3 (by decide))⟩,⟨⟨(R u24 (R u22 Z1110 22) 24),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u15 15) u126 126),(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨Z2041,(zp false [57,63] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨Z2868,(zp false [20,30,57] [] 0 0 (by decide)),Z2868,Z2868⟩,(R (zp true [14,55] [32] 0 1 (by decide)) u15 15)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [22,35] [32] 0 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1167,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u15 15) u126 126),Z1167,Z1167⟩,⟨Z2082,(zp false [3,18,29] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z2942,(zp false [24,33,53] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u32 32),(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨(R Z1355 u92 92),(R (zp true [26,31,62] [] 0 0 (by decide)) u32 32),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2294 u112 112),(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),(R Z2294 u112 112),(R Z2294 u112 112)⟩,(zu 61 0 [63,53,29] (by decide))⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [11,22,59] [] 0 0 (by decide)) u12 12),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1605,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),Z1605,Z1605⟩,⟨bk49.2.1.1.1.2.1,(zp false [9,24,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 24 3 (by decide))⟩,⟨⟨(R u24 Z994 24),(R (zp true [14,19,41] [] 0 0 (by decide)) u15 15),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1885,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z1885,Z1885⟩,⟨(R (R Z2784 u86 86) u126 126),(zp false [17,39,63] [] 0 0 (by decide)),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩,(zb 62 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [31,55] [16] 1 0 (by decide)) u32 32),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u24 (R u22 Z1205 22) 24),(R (zp true [19,31,59] [] 0 0 (by decide)) u32 32),(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,⟨Z2155,(zp false [3,29,51] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2996,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z2996,Z2996⟩⟩,⟨⟨Z347,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u32 32),Z347,Z347⟩,⟨(R Z1410 u92 92),(R (zp true [31,38,55] [] 0 0 (by decide)) u32 32),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.2.1.2.1.1,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨(R Z772 u80 80),(R (zp true [11,26,38] [] 0 0 (by decide)) u12 12),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1673 u88 88) u92 92),(zp false [9,51] [46] 0 1 (by decide)),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨Z2649,(zp false [9,53,54] [] 0 0 (by decide)),Z2649,Z2649⟩,(zb 37 0 (by decide))⟩,⟨⟨Z1018,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u15 15) u32 32),Z1018,Z1018⟩,⟨Z1962,(zp false [29,30] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨Z2822,(zp false [18,29,51] [] 0 0 (by decide)),Z2822,Z2822⟩,(R (R (zp true [11,31] [32] 0 1 (by decide)) u12 12) u32 32)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1308,(zp true [19,55,59] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [5,9,51] [] 0 0 (by decide)) u70 70),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3047,(zp false [29,39,53] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨Z455,(R (zp true [7,55,62] [] 0 0 (by decide)) u8 8),Z455,Z455⟩,⟨(R u93 Z1497 93),(zp true [41,55,62] [] 0 0 (by decide)),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk113.1.1.1.1.2.2,(zp false [6,17,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zu 63 1 [62,59,31] (by decide))⟩,⟨⟨Z929,(R (zp true [11,35,55] [] 0 0 (by decide)) u12 12),Z929,Z929⟩,⟨Z1772,(zp false [17,39] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨Z2672,(zp false [17,20,30] [] 0 0 (by decide)),Z2672,Z2672⟩,(zb 47 1 (by decide))⟩,⟨⟨(R u24 (R u22 Z1098 22) 24),(R (zp true [14,26,62] [] 0 0 (by decide)) u15 15),(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨Z2006,(zp false [33,53] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2846,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z2846,Z2846⟩,(R (zp true [14,22] [32] 0 1 (by decide)) u15 15)⟩⟩,⟨⟨⟨Z187,(R (R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u12 12) u126 126),Z187,Z187⟩,⟨Z1324,(zp true [25,26,37] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3092,(zp false [39,51,53] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [11,14,62] [] 0 0 (by decide)) u12 12) u15 15),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1518 93),(zp false [3,53] [40] 1 0 (by decide)),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk49.1.2.1.2.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 6 4 (by decide))⟩,⟨⟨Z971,(R (zp true [11,41,59] [] 0 0 (by decide)) u12 12),Z971,Z971⟩,⟨Z1849,(zp false [18,30] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.2.2.1.1,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(m.conC 9 (by decide))⟩,⟨⟨(R u22 Z1115 22),(R (zp true [14,37,59] [] 0 0 (by decide)) u15 15),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2047,(R (zp false [3,5,24] [] 0 0 (by decide)) u70 70),Z2047,Z2047⟩,⟨Z2874,(zp false [20,51,57] [] 0 0 (by decide)),Z2874,Z2874⟩,(R (R (zp true [14,61] [32] 0 1 (by decide)) u15 15) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zp true [19,31] [32] 0 1 (by decide)) u32 32),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u24 Z1151 24),(R (R (zp true [14,38,61] [] 0 0 (by decide)) u15 15) u126 126),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2052,(zp false [3,9,20] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2887,(zp false [20,54,63] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨Z192,(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u15 15),Z192,Z192⟩,⟨Z1338,(zp true [25,38,55] [] 0 0 (by decide)),Z1338,Z1338⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z3102 u92 92),(zp false [39,54,63] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [11,19,41] [] 0 0 (by decide)) u12 12),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u22 (R u14 Z1539 14) 22),(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),(R u22 (R u14 Z1539 14) 22),(R u22 (R u14 Z1539 14) 22)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 18 1 (by decide))⟩,⟨⟨Z982,(R (zp true [11,55,62] [] 0 0 (by decide)) u12 12),Z982,Z982⟩,⟨Z1866,(zp false [18,53] [46] 0 1 (by decide)),Z1866,Z1866⟩,⟨Z2731,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),Z2731,Z2731⟩,(zb 59 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zp true [26,31] [32] 0 1 (by decide)) u32 32),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1189,(zp true [19,22,62] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z2094,(zp false [3,20,39] [] 0 0 (by decide)),Z2094,Z2094⟩,⟨Z2965,(zp false [24,51,63] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z329,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u32 32),Z329,Z329⟩,⟨Z1361,(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),Z1361,Z1361⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [5,27,53] [] 0 0 (by decide)) u70 70) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u46 46)⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,25,35] [] 0 0 (by decide)) u12 12),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u93 Z1610 93),(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 27 0 (by decide))⟩,⟨⟨Z999,(R (zp true [14,22,25] [] 0 0 (by decide)) u15 15),Z999,Z999⟩,⟨Z1890,(zp false [24,57] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨Z2796,(zp false [17,53,63] [] 0 0 (by decide)),Z2796,Z2796⟩,(R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u15 15)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [31,62] [16] 1 0 (by decide)) u32 32),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z1276 u29 29),(zp true [19,35,55] [] 0 0 (by decide)),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2193,(zp false [3,39,53] [] 0 0 (by decide)),Z2193,Z2193⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z386,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u32 32),Z386,Z386⟩,⟨Z1422,(R (zp true [31,41,59] [] 0 0 (by decide)) u32 32),Z1422,Z1422⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zu 63 0 [62,61,59] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,26,62] [] 0 0 (by decide)) u12 12),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [17,18] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2659,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2659,Z2659⟩,(zb 38 2 (by decide))⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (zp true [14,25,55] [] 0 0 (by decide)) u15 15),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1980,(zp false [29,54] [40] 1 0 (by decide)),Z1980,Z1980⟩,⟨Z2832,(zp false [18,39,51] [] 0 0 (by decide)),Z2832,Z2832⟩,(R (zp true [11,41] [32] 0 1 (by decide)) u12 12)⟩⟩,⟨⟨⟨Z173,(R (R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u12 12) u15 15),Z173,Z173⟩,⟨Z1313,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1313,Z1313⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3070,(zp false [29,53,54] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨Z489,(R (R (zp true [11,14,22] [] 0 0 (by decide)) u12 12) u15 15),Z489,Z489⟩,⟨(R u93 Z1503 93),(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk113.1.1.2.1.1,(zp false [6,29,51] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(R (R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112) u126 126)⟩,⟨⟨(R Z934 u86 86),(R (zp true [11,37,41] [] 0 0 (by decide)) u12 12),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1781,(zp false [17,53] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨Z2677,(zp false [17,24,29] [] 0 0 (by decide)),Z2677,Z2677⟩,(zb 48 4 (by decide))⟩,⟨⟨(R u22 Z1103 22),(R (R (zp true [14,31,55] [] 0 0 (by decide)) u15 15) u32 32),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z2025,(zp false [51,63] [46] 0 1 (by decide)),Z2025,Z2025⟩,⟨(R u24 Z2855 24),(zp false [20,29,39] [] 0 0 (by decide)),(R u24 Z2855 24),(R u24 Z2855 24)⟩,(R (R (zp true [14,31] [16] 1 0 (by decide)) u15 15) u32 32)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u24 Z1155 24),(R (R (zp true [14,41,61] [] 0 0 (by decide)) u15 15) u126 126),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u48 Z2063 48),(zp false [3,17,24] [] 0 0 (by decide)),(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨(R Z2891 u88 88),(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u15 15),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1342,(zp true [25,55,62] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [53,57,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [11,19,62] [] 0 0 (by decide)) u12 12),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1590,(R (R (zp false [5,27] [46] 0 1 (by decide)) u70 70) u92 92),Z1590,Z1590⟩,⟨bk113.1.2.2.1.2.2,(zp false [9,20,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 21 3 (by decide))⟩,⟨⟨Z986,(R (zp true [14,19,22] [] 0 0 (by decide)) u15 15),Z986,Z986⟩,⟨Z1875,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1875,Z1875⟩,⟨(R u22 Z2750 22),(zp false [17,29,53] [] 0 0 (by decide)),(R u22 Z2750 22),(R u22 Z2750 22)⟩,(zb 61 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [26,62] [16] 1 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1193,(R (zp true [19,26,31] [] 0 0 (by decide)) u32 32),Z1193,Z1193⟩,⟨(R Z2100 u112 112),(zp false [3,24,53] [] 0 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2986,(zp false [24,57,63] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨Z333,(R (R (zp true [7,25,31] [] 0 0 (by decide)) u8 8) u32 32),Z333,Z333⟩,⟨Z1371,(R (zp true [31,35,62] [] 0 0 (by decide)) u32 32),Z1371,Z1371⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u47 47)⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (zp true [11,25,55] [] 0 0 (by decide)) u12 12),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u93 Z1614 93),(zp false [9,17] [40] 1 0 (by decide)),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,29,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z1003,(R (zp true [14,22,38] [] 0 0 (by decide)) u15 15),Z1003,Z1003⟩,⟨bk109.1.1.2.1.2,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2809,(zp false [18,24,53] [] 0 0 (by decide)),Z2809,Z2809⟩,(R (R (zp true [11,14] [32] 0 1 (by decide)) u12 12) u15 15)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [35,55] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u93 Z1286 93),(zp true [19,37,62] [] 0 0 (by decide)),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2200,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),Z2200,Z2200⟩,⟨bk107.2.2.2.1.2.2,(zp false [29,30,39] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (zp true [7,35,55] [] 0 0 (by decide)) u8 8),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R Z1436 u12 12) u32 32),(R (R (zp true [31,55,61] [] 0 0 (by decide)) u32 32) u126 126),(R (R Z1436 u12 12) u32 32),(R (R Z1436 u12 12) u32 32)⟩,⟨(R u48 (R (R Z2456 u46 46) u47 47) 48),(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),(R u48 (R (R Z2456 u46 46) u47 47) 48),(R u48 (R (R Z2456 u46 46) u47 47) 48)⟩,(R u48 (zu 63 0 [62,59,47] (by decide)) 48)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,31,41] [] 0 0 (by decide)) u12 12) u32 32),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1731,(zp false [17,24] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨Z2663,(zp false [17,18,53] [] 0 0 (by decide)),Z2663,Z2663⟩,(zb 41 1 (by decide))⟩,⟨⟨Z1042,(R (R (zp true [14,26,31] [] 0 0 (by decide)) u15 15) u32 32),Z1042,Z1042⟩,⟨Z1990,(zp false [29,63] [40] 1 0 (by decide)),Z1990,Z1990⟩,⟨Z2836,(zp false [18,54,63] [] 0 0 (by decide)),Z2836,Z2836⟩,(R (R (zp true [11,61] [16] 1 0 (by decide)) u12 12) u126 126)⟩⟩,⟨⟨⟨Z178,(R (R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u12 12) u32 32),Z178,Z178⟩,⟨Z1317,(zp true [22,26,59] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3077,(zp false [29,57,63] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨Z501,(R (R (zp true [11,14,35] [] 0 0 (by decide)) u12 12) u15 15),Z501,Z501⟩,⟨(R u93 Z1509 93),(zp false [3,17] [46] 0 1 (by decide)),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk113.1.2.1.1.2.2,(zp false [9,17,18] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(m.conC 10 (by decide))⟩,⟨⟨Z958,(R (zp true [11,37,62] [] 0 0 (by decide)) u12 12),Z958,Z958⟩,⟨bk107.1.1.2.2.1.2,(zp false [17,63] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2681,(zp false [17,24,51] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 51 4 (by decide))⟩,⟨⟨(R u24 (R u22 Z1107 22) 24),(R (zp true [14,35,41] [] 0 0 (by decide)) u15 15),(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨Z2032,(zp false [53,57] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨(R u24 Z2860 24),(zp false [20,29,57] [] 0 0 (by decide)),(R u24 Z2860 24),(R u24 Z2860 24)⟩,(R (zp true [14,38] [32] 0 1 (by decide)) u15 15)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [22,26] [32] 0 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1160,(R (zp true [14,55,62] [] 0 0 (by decide)) u15 15),Z1160,Z1160⟩,⟨Z2078,(zp false [3,17,53] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨bk113.2.2.2.2.1.1,(zp false [24,29,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u15 15) u126 126),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1352,(R (zp true [26,31,41] [] 0 0 (by decide)) u32 32),Z1352,Z1352⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [5,24,33] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(R u109 (R u93 (zu 60 1 [52,44,28] (by decide)) 93) 109)⟩,⟨⟨Z606,(R (zp true [11,22,38] [] 0 0 (by decide)) u12 12),Z606,Z606⟩,⟨(R u93 Z1601 93),(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2575,(zp false [9,24,29] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 23 4 (by decide))⟩,⟨⟨Z991,(R (zp true [14,19,35] [] 0 0 (by decide)) u15 15),Z991,Z991⟩,⟨Z1880,(zp false [20,51] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨(R Z2781 u126 126),(zp false [17,30,53] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩,(zb 61 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [31,38] [16] 1 0 (by decide)) u32 32),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z1197 u88 88),(R (zp true [19,31,38] [] 0 0 (by decide)) u32 32),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R Z2993 u126 126),(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z341,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u32 32),Z341,Z341⟩,⟨(R Z1407 u92 92),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u32 32) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R (R u14 Z696 14) u46 46),(R (R (zp true [11,26,31] [] 0 0 (by decide)) u12 12) u32 32),(R (R u14 Z696 14) u46 46),(R (R u14 Z696 14) u46 46)⟩,⟨Z1623,(zp false [9,29] [40] 1 0 (by decide)),Z1623,Z1623⟩,⟨Z2646,(zp false [9,39,57] [] 0 0 (by decide)),Z2646,Z2646⟩,(zb 33 4 (by decide))⟩,⟨⟨(R u24 Z1007 24),(R (R (zp true [14,22,61] [] 0 0 (by decide)) u15 15) u126 126),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1955,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),Z1955,Z1955⟩,⟨Z2819,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z2819,Z2819⟩,(R (zp true [11,26] [16] 1 0 (by decide)) u12 12)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u93 Z1293 93),(zp true [19,41,55] [] 0 0 (by decide)),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2204,(R (R (zp false [5,9,27] [] 0 0 (by decide)) u70 70) u92 92),Z2204,Z2204⟩,⟨bk107.2.2.2.2.2.2,(zp false [29,33,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [7,41,59] [] 0 0 (by decide)) u8 8),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u93 Z1494 93),(R (R (zp true [31,61,62] [] 0 0 (by decide)) u32 32) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk113.1.1.1.2.1,(zp false [6,9,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(R u48 (zu 63 0 [61,55,47] (by decide)) 48)⟩,⟨⟨(R u22 Z894 22),(R (R (zp true [11,31,62] [] 0 0 (by decide)) u12 12) u32 32),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1768,(zp false [17,29] [46] 0 1 (by decide)),Z1768,Z1768⟩,⟨Z2669,(zp false [17,20,24] [] 0 0 (by decide)),Z2669,Z2669⟩,(zb 42 2 (by decide))⟩,⟨⟨(R Z1091 u86 86),(R (zp true [14,26,55] [] 0 0 (by decide)) u15 15),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R Z1994 u70 70),(zp false [30,57] [40] 1 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2840,(zp false [20,24,51] [] 0 0 (by decide)),Z2840,Z2840⟩,(R (zp true [14,19] [16] 1 0 (by decide)) u15 15)⟩⟩,⟨⟨⟨Z184,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u12 12),Z184,Z184⟩,⟨Z1321,(R (zp true [22,31,59] [] 0 0 (by decide)) u32 32),Z1321,Z1321⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3083,(zp false [30,54,63] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u12 12) u15 15),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1515 93),(zp false [3,29] [40] 1 0 (by decide)),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨Z2522,(zp false [9,17,29] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 3 5 (by decide))⟩,⟨⟨Z968,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u12 12) u126 126),Z968,Z968⟩,⟨bk107.1.2.1.1.1,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,24,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 54 5 (by decide))⟩,⟨⟨(R u24 (R u22 Z1111 22) 24),(R (zp true [14,35,62] [] 0 0 (by decide)) u15 15),(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨Z2043,(zp false [57,63] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨Z2869,(zp false [20,33,53] [] 0 0 (by decide)),Z2869,Z2869⟩,(R (zp true [14,59] [16] 1 0 (by decide)) u15 15)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [22,37] [32] 0 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1185,(zp true [19,22,26] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z2085,(zp false [3,18,51] [] 0 0 (by decide)),Z2085,Z2085⟩,⟨Z2946,(zp false [24,39,57] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z300,(R (zp true [7,19,37] [] 0 0 (by decide)) u8 8),Z300,Z300⟩,⟨(R Z1356 u92 92),(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [11,22,61] [] 0 0 (by decide)) u12 12) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1606,(R (zp false [5,63] [40] 1 0 (by decide)) u70 70),Z1606,Z1606⟩,⟨bk113.2.1.2.1.2.2,(zp false [9,24,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 25 1 (by decide))⟩,⟨⟨(R u24 Z995 24),(R (zp true [14,19,55] [] 0 0 (by decide)) u15 15),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1886,(zp false [24,29] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨(R (R Z2785 u86 86) u126 126),(zp false [17,51,53] [] 0 0 (by decide)),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,(zb 62 2 (by decide))⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (zp true [31,55] [32] 0 1 (by decide)) u32 32),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u24 Z1208 24),(R (R (zp true [19,31,61] [] 0 0 (by decide)) u32 32) u126 126),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2175,(zp false [3,29,53] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R Z2997 u126 126),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z349,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u32 32),Z349,Z349⟩,⟨(R Z1411 u92 92),(R (zp true [31,38,59] [] 0 0 (by decide)) u32 32),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2328 109),(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨(R Z773 u80 80),(R (zp true [11,26,41] [] 0 0 (by decide)) u12 12),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1674 u80 80) u92 92),(zp false [9,53] [40] 1 0 (by decide)),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨Z2650,(zp false [9,53,57] [] 0 0 (by decide)),Z2650,Z2650⟩,(zb 37 1 (by decide))⟩,⟨⟨Z1019,(R (zp true [14,25,35] [] 0 0 (by decide)) u15 15),Z1019,Z1019⟩,⟨(R Z1967 u46 46),(zp false [29,33] [40] 1 0 (by decide)),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2823,(zp false [18,29,53] [] 0 0 (by decide)),Z2823,Z2823⟩,(R (zp true [11,35] [32] 0 1 (by decide)) u12 12)⟩⟩,⟨⟨⟨(R Z164 u8 8),(zp true [55,62] [32] 0 1 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1309,(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),Z1309,Z1309⟩,⟨bk43.2.1.1.1.1,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3052,(zp false [29,39,63] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z459,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u126 126),Z459,Z459⟩,⟨(R u93 Z1498 93),(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk113.1.1.1.1.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨(R Z930 u86 86),(R (zp true [11,35,59] [] 0 0 (by decide)) u12 12),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1774,(zp false [17,39] [46] 0 1 (by decide)),Z1774,Z1774⟩,⟨Z2673,(zp false [17,20,53] [] 0 0 (by decide)),Z2673,Z2673⟩,(zb 47 2 (by decide))⟩,⟨⟨(R u24 (R u22 Z1099 22) 24),(R (R (zp true [14,31,35] [] 0 0 (by decide)) u15 15) u32 32),(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨(R Z2017 u47 47),(zp false [33,57] [40] 1 0 (by decide)),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u24 Z2847 24),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R u24 Z2847 24),(R u24 Z2847 24)⟩,(R (zp true [14,25] [16] 1 0 (by decide)) u15 15)⟩⟩,⟨⟨⟨Z188,(R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u12 12),Z188,Z188⟩,⟨Z1325,(R (zp true [25,26,61] [] 0 0 (by decide)) u126 126),Z1325,Z1325⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3095,(zp false [39,51,54] [] 0 0 (by decide)),Z3095,Z3095⟩⟩,⟨⟨Z512,(R (zp true [11,19,22] [] 0 0 (by decide)) u12 12),Z512,Z512⟩,⟨Z1519,(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),Z1519,Z1519⟩,⟨bk49.1.2.1.2.1,(zp false [9,17,63] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 9 0 (by decide))⟩,⟨⟨Z972,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u12 12) u126 126),Z972,Z972⟩,⟨Z1850,(zp false [18,33] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(m.conC 2 (by decide))⟩,⟨⟨(R u22 Z1120 22),(R (R (zp true [14,37,61] [] 0 0 (by decide)) u15 15) u126 126),(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨Z2048,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),Z2048,Z2048⟩,⟨Z2877,(zp false [20,53,54] [] 0 0 (by decide)),Z2877,Z2877⟩,(R (zp true [14,62] [16] 1 0 (by decide)) u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
