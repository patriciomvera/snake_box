import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s17587 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1062965520469164052) (lf 57349) (lf 57349)) (node (lf 1499191) (lf 8707718980185845383210) (lf 1499191) (lf 1499191)) (lf 16443613413) (lf 3178833)) (node (node (lf 11476885643) (lf 1153051261945249900) (lf 11476885643) (lf 11476885643)) (lf 8412670170696942895236) (lf 17114718415) (lf 1335340)) (node (node (lf 118757524684936) (lf 9445471633052583362572) (lf 118757524684936) (lf 118757524684936)) (lf 8781650092566125297806) (lf 70926621122617) (lf 360488)) (node (node (lf 33538124898317) (lf 765702100364902436) (lf 33538124898317) (lf 33538124898317)) (lf 16711885001) (lf 3162371) (lf 136351656640566))) (node (node (node (lf 7158066364012550996100) (lf 1153037514224697382) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11511308765289750364200) (lf 8707709977384637136946) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 16040911015) (lf 3539291)) (node (node (lf 13892837519) (lf 7231862342004387381256) (lf 13892837519) (lf 13892837519)) (lf 99135164195684672269221896) (lf 1153052362330144976) (lf 13826023502)) (node (node (lf 319523) (lf 7231970430594467725324) (lf 319523) (lf 319523)) (lf 1712329) (lf 8523849851) (lf 1117002666804314152)) (node (node (lf 1466419) (lf 8560136017098110894116) (lf 1466419) (lf 1466419)) (lf 2056403) (lf 3440925) (lf 138551887888456))) (node (node (node (lf 11074183301) (lf 1098994318964588586) (lf 11074183301) (lf 11074183301)) (node (lf 8389107765) (lf 8707746011679214305340) (lf 8389107765) (lf 8389107765)) (lf 1117020816129425608) (lf 3285391)) (node (node (lf 3422773267) (lf 936823494652919816) (lf 3422773267) (lf 3422773267)) (lf 15772278987) (lf 136905641320629) (lf 112160387203112)) (node (node (lf 1026919682161262724) (lf 6125057700878335901710) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 9003002018649834406036) (lf 139104664527037) (lf 16912449580)) (node (node (lf 33538661834789) (lf 7010528451209908797478) (lf 33538661834789) (lf 33538661834789)) (lf 827459) (lf 3424565) (lf 139654889193596))) (node (node (node (lf 1188989884648439812) (lf 1153044112770859068) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 17047216286) (lf 9445831947411052724284) (lf 17047216286) (lf 17047216286)) (lf 16980484331) (lf 3416479)) (node (node (lf 954862087049461892) (lf 9002947931467330224136) (lf 954862087049461892) (lf 954862087049461892)) (lf 130305886822541) (lf 9298276040562678857908) (lf 17046896766)) (node (node (lf 57727112241161) (lf 7674728318260832927758) (lf 57727112241161) (lf 57727112241161)) (lf 1827015) (lf 140204578824383) (lf 1144052852273938478)) (node (node (lf 93091568025198314593222676) (lf 6936777505910978658346) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 8929278100447367282850) (lf 3195205) (lf 1004407179904008204)))) (node (node (node (node (lf 1138821) (lf 1004406082002976804) (lf 1138821) (lf 1138821)) (node (lf 93694038668630720082395158) (lf 8560226092389193351210) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16443547813) (lf 3375445)) (node (node (lf 5167751181) (lf 7231754255613330292744) (lf 5167751181) (lf 5167751181)) (lf 13893181639) (lf 1958125) (lf 1597486)) (node (node (lf 10671579275) (lf 765688906225369100) (lf 10671579275) (lf 10671579275)) (lf 44535523156041) (lf 113643749955258445950943288) (lf 12080021544)) (node (node (lf 59927477723173) (lf 8560054952304818077732) (lf 59927477723173) (lf 59927477723173)) (lf 1007691) (lf 3293443) (lf 9298276005921082507318))) (node (node (node (lf 4630585349) (lf 950362886877184042) (lf 4630585349) (lf 4630585349)) (node (lf 34638576115755) (lf 882808885621522488) (lf 34638576115755) (lf 34638576115755)) (lf 1908841) (lf 3440993)) (node (node (lf 9597722761) (lf 6936723444023752441864) (lf 9597722761) (lf 9597722761)) (lf 128106595131529) (lf 9224480056519836713138) (lf 16644333688)) (node (node (lf 1368227) (lf 8781496932788888633356) (lf 1368227) (lf 1368227)) (lf 1728707) (lf 8255266875) (lf 1144050653250650152)) (node (node (lf 92487031301390908245950482) (lf 9445579732637779984420) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 2056347) (lf 3195173) (lf 136353133035596))) (node (node (node (lf 1105927) (lf 1062965522482430002) (lf 1105927) (lf 1105927)) (node (lf 16912982196) (lf 8707800054874742849596) (lf 16912982196) (lf 16912982196)) (lf 16846266603) (lf 3277173)) (node (node (lf 1220629) (lf 8707709954294892953608) (lf 1220629) (lf 1220629)) (lf 42336231399437) (lf 139104933028053) (lf 1245228)) (node (node (lf 88859811120682653817520134) (lf 8707601871202370748430) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 680007) (lf 9445872513899808129212) (lf 475182)) (node (node (lf 64324987412517) (lf 846767993437749286) (lf 64324987412517) (lf 64324987412517)) (lf 1925349) (lf 3408183) (lf 950373879711924232))) (node (node (node (lf 1188989886728839172) (lf 950373883738456132) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1614019) (lf 8560226106682844512324) (lf 1614019) (lf 1614019)) (lf 16980484301) (lf 3359103)) (node (node (lf 10671562903) (lf 6936615359831718608908) (lf 10671562903) (lf 10671562903)) (lf 8707854109071898132620) (lf 8523800631) (lf 1294382)) (node (node (lf 57728185999369) (lf 738671706507608084) (lf 57728185999369) (lf 57728185999369)) (lf 2023575) (lf 9445881518900173848766) (lf 109963242962996)) (node (node (lf 99517816152213) (lf 1062942977796014122) (lf 99517816152213) (lf 99517816152213)) (lf 7047258181) (lf 3375433) (lf 1062965519932293132)))) (node (node (node (node (lf 1138823) (lf 1071979317867429924) (lf 1138823) (lf 1138823)) (node (lf 1107989974220161190) (lf 8707908131370195288106) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7047274535) (lf 3490133)) (node (node (lf 112159649513604) (lf 6936615357632695353352) (lf 112159649513604) (lf 112159649513604)) (lf 13893165191) (lf 2105583) (lf 13087719478)) (node (node (lf 4093812749) (lf 7674611223571009454092) (lf 4093812749) (lf 4093812749)) (lf 1513254010252525640) (lf 113643749955257345633878072) (lf 13690830888)) (node (node (lf 61026049810471) (lf 801730897383931940) (lf 61026049810471) (lf 61026049810471)) (lf 1810643) (lf 3211529) (lf 14227767354))) (node (node (node (lf 4630814725) (lf 950367284923760682) (lf 4630814725) (lf 4630814725)) (node (lf 94905178124558541550600218) (lf 1071960072789655608) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 13282128667113555558440) (lf 3178857)) (node (node (lf 14026924169) (lf 7010528434717234380808) (lf 14026924169) (lf 14026924169)) (lf 8560262138234951729288) (lf 66528305913909) (lf 16913031292)) (node (node (lf 29140078370853) (lf 8560172032700990390284) (lf 29140078370853) (lf 29140078370853)) (lf 64327403610181) (lf 17114816755) (lf 918833285130780716)) (node (node (lf 1089971177462849698) (lf 8560226089090658467876) (lf 1089971177462849698) (lf 1089971177462849698)) (lf 16980353229) (lf 3326245) (lf 136353267253326))) (node (node (node (lf 11208302727) (lf 950367286131720252) (lf 11208302727) (lf 11208302727)) (node (lf 1564735) (lf 8707908141265799938108) (lf 1564735) (lf 1564735)) (lf 16040943787) (lf 3408249)) (node (node (lf 10182981059645083369476) (lf 7674701293364533772296) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 59928551661581) (lf 136905641074869) (lf 12215058486)) (node (node (lf 126455045701766) (lf 6936777490517815869454) (lf 126455045701766) (lf 126455045701766)) (lf 1777875) (lf 14093889002893577470062) (lf 14227767342)) (node (node (lf 31339638464533) (lf 7674692302657953431590) (lf 31339638464533) (lf 31339638464533)) (lf 1925351) (lf 3359035) (lf 950349690724188172))) (node (node (node (lf 13490004101) (lf 1044951125986181200) (lf 13490004101) (lf 13490004101)) (node (lf 97926681079912863791333380) (lf 9445795923012080205892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 61030076637231) (lf 3506559)) (node (node (lf 12282159251) (lf 9445399575458545303564) (lf 12282159251) (lf 12282159251)) (lf 12322920481182758551622) (lf 16712130743) (lf 1294394)) (node (node (lf 11476942986) (lf 846758097833099284) (lf 11476942986) (lf 11476942986)) (lf 5973385289) (lf 8658083965) (lf 136351522422836)) (node (node (lf 134702859460773) (lf 7231970447087142141994) (lf 134702859460773) (lf 134702859460773)) (lf 7315693605) (lf 3391821) (lf 1153037512479866892)))) (node (node (node (node (lf 1204363) (lf 950362886608748582) (lf 1204363) (lf 1204363)) (node (lf 31339772813353) (lf 1098976173398360114) (lf 31339772813353) (lf 31339772813353)) (lf 16040927463) (lf 3490135)) (node (node (lf 10671480971) (lf 8781289765007005958152) (lf 10671480971) (lf 10671480971)) (lf 44535120437257) (lf 1941713) (lf 13423370312)) (node (node (lf 999903581552459918) (lf 846753699786588172) (lf 999903581552459918) (lf 999903581552459918)) (lf 14027448521) (lf 1121531563521933528) (lf 16912449576)) (node (node (lf 61026049777679) (lf 1062939679261130788) (lf 61026049777679) (lf 61026049777679)) (lf 1827027) (lf 3178773) (lf 112163608428616))) (node (node (node (lf 13221568645) (lf 1062965521945559082) (lf 13221568645) (lf 13221568645)) (node (lf 4094124077) (lf 8707718990081450033212) (lf 4094124077) (lf 4094124077)) (lf 15638257865) (lf 3195245)) (node (node (lf 1712265) (lf 8707628889501600137224) (lf 1712265) (lf 1712265)) (lf 5302231115) (lf 112434676543674628493180980) (lf 112160790478924)) (node (node (lf 98967120789636) (lf 8781587004781436207116) (lf 98967120789636) (lf 98967120789636)) (lf 12544308436063486623764) (lf 68727329366077) (lf 13690830892)) (node (node (lf 33538930286643) (lf 8781713118765142343716) (lf 33538930286643) (lf 33538930286643)) (lf 729169) (lf 3244331) (lf 138552693194836))) (node (node (node (lf 13356032135) (lf 1062972120223285308) (lf 13356032135) (lf 13356032135)) (node (lf 69823216672815) (lf 8781713131959281877052) (lf 69823216672815) (lf 69823216672815)) (lf 1941613) (lf 3187075)) (node (node (lf 117108257235077) (lf 8707745983091911983112) (lf 117108257235077) (lf 117108257235077)) (lf 112713566560397) (lf 9298276040563618513108) (lf 13825671246)) (node (node (lf 22542605918217) (lf 8560136005003482988558) (lf 22542605918217) (lf 22542605918217)) (lf 1777815) (lf 14093884496544902529086) (lf 927851479636181038)) (node (node (lf 64325524299813) (lf 9445579733737291612198) (lf 64325524299813) (lf 64325524299813)) (lf 1990891) (lf 3522875) (lf 950357387305697292))) (node (node (node (lf 2885787659) (lf 1062977069569114216) (lf 2885787659) (lf 2885787659)) (node (lf 117111478853765) (lf 8781713156148537688168) (lf 117111478853765) (lf 117111478853765)) (lf 17114718443) (lf 1597598)) (node (node (lf 84122707067016) (lf 6936714439023520940044) (lf 84122707067016) (lf 84122707067016)) (lf 131405666967751) (lf 17114783927) (lf 14228373588)) (node (node (lf 128654337392778) (lf 9445579723841686962196) (lf 128654337392778) (lf 128654337392778)) (lf 8120901705) (lf 17249067261) (lf 109963377180726)) (node (node (lf 1098981675319574692) (lf 8781496949281563050026) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 15906709733) (lf 3408207) (lf 1004407180038225934))))) (node (node (node (node (node (lf 155655) (lf 1098994317488193556) (lf 155655) (lf 155655)) (node (lf 34638441930803) (lf 7674728333653995716650) (lf 34638441930803) (lf 34638441930803)) (lf 15906676933) (lf 3211601)) (node (node (lf 13624500363) (lf 1153052360651571310) (lf 13624500363) (lf 13624500363)) (lf 8412670172895966150788) (lf 1144045712696983758) (lf 1597484)) (node (node (lf 118757524668552) (lf 6936723446222775697420) (lf 118757524668552) (lf 118757524668552)) (lf 8781650092566125265038) (lf 66528306077753) (lf 112155286667304)) (node (node (lf 59927477723179) (lf 6936741473815424745508) (lf 59927477723179) (lf 59927477723179)) (lf 14564270233) (lf 3187075) (lf 138550679928886))) (node (node (node (lf 1089541) (lf 950357389318963242) (lf 1089541) (lf 1089541)) (node (lf 1405189058262908980) (lf 8781496953679609561138) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 16577781927) (lf 3318163)) (node (node (lf 113810124955787) (lf 7674584199774221926408) (lf 113810124955787) (lf 113810124955787)) (lf 99135754527527676485861384) (lf 7852679219) (lf 14228414548)) (node (node (lf 352291) (lf 7674692288364302270476) (lf 352291) (lf 352291)) (lf 1728595) (lf 8389615675) (lf 1117004865827602472)) (node (node (lf 32439284441139) (lf 8707709969688055742500) (lf 32439284441139) (lf 32439284441139)) (lf 1728667) (lf 3490077) (lf 139651399532616))) (node (node (node (lf 13221666949) (lf 1153037514493132842) (lf 13221666949) (lf 13221666949)) (node (lf 8389107757) (lf 8781532987974186729532) (lf 8389107757) (lf 8389107757)) (lf 7449976939) (lf 3482023)) (node (node (lf 12013707411) (lf 7231970428395444469768) (lf 12013707411) (lf 12013707411)) (lf 13893197963) (lf 139104664576213) (lf 116558433779752)) (node (node (lf 1368103) (lf 6272631653468280750094) (lf 1368103) (lf 1368103)) (lf 9002984002601856041108) (lf 9445872513900345131228) (lf 17046683692)) (node (node (lf 33538661834773) (lf 7674611237864660615206) (lf 33538661834773) (lf 33538661834773)) (lf 942187) (lf 3506485) (lf 950336496316022792))) (node (node (node (lf 9740205152082650513412) (lf 1062972120357503038) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 139650796011678) (lf 7674728344649111994430) (lf 139650796011678) (lf 139650796011678)) (lf 15906726093) (lf 3441021)) (node (node (lf 954862087250813060) (lf 9445669789237164769288) (lf 954862087250813060) (lf 954862087250813060)) (lf 8707854109071898132676) (lf 2023543) (lf 918844285347528776)) (node (node (lf 31338833158153) (lf 8560226076996030562318) (lf 31338833158153) (lf 31338833158153)) (lf 2023647) (lf 9445881521099734106334) (lf 100067638165556)) (node (node (lf 103915996995749) (lf 7674647268860702900266) (lf 103915996995749) (lf 103915996995749)) (lf 1876069) (lf 3227973) (lf 950367282910494732)))) (node (node (node (node (lf 1204357) (lf 950373881590972452) (lf 1204357) (lf 1204357)) (node (lf 93696104730989123407855654) (lf 8707800044979138199594) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15369543845) (lf 3391829)) (node (node (lf 9887797121270128132100) (lf 7674476113383164837896) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 15503794375) (lf 17248936169) (lf 12080930868)) (node (node (lf 172045) (lf 6936741460621285212172) (lf 172045) (lf 172045)) (lf 5436465229) (lf 113643749955258445950812216) (lf 1116992771199516712)) (node (node (lf 59926403915789) (lf 8707628904894762926116) (lf 59926403915789) (lf 59926403915789)) (lf 1007643) (lf 3318163) (lf 13422362682))) (node (node (node (lf 2483134469) (lf 1004406082405629994) (lf 2483134469) (lf 2483134469)) (node (lf 94902964506261946789871642) (lf 936852081955274808) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 66527500754985) (lf 3490145)) (node (node (lf 1171597) (lf 7674593206973476683784) (lf 1171597) (lf 1171597)) (lf 8560262142083443769540) (lf 2007157) (lf 16643981379)) (node (node (lf 1400995) (lf 9445579719443640451084) (lf 1400995) (lf 1400995)) (lf 1990867) (lf 17114833147) (lf 376876)) (node (node (lf 100617462112403) (lf 8707718976887310499876) (lf 100617462112403) (lf 100617462112403)) (lf 9224371956932425629850) (lf 3227941) (lf 138552156323916))) (node (node (node (lf 1006706695) (lf 116011093688376) (lf 1006706695) (lf 1006706695)) (node (lf 2064573) (lf 8781587031169715273788) (lf 2064573) (lf 2064573)) (lf 15906726059) (lf 3309941)) (node (node (lf 5704425491) (lf 8781496930589865377800) (lf 5704425491) (lf 5704425491)) (lf 59928820162629) (lf 139104933028021) (lf 112160387203116)) (node (node (lf 127005875298439) (lf 6936723447322287325198) (lf 127005875298439) (lf 127005875298439)) (lf 974931) (lf 9335178535360133824700) (lf 13422362670)) (node (node (lf 33538930286629) (lf 936839987327336486) (lf 33538930286629) (lf 33538930286629)) (lf 1990885) (lf 3424567) (lf 1044951121154342920))) (node (node (node (lf 10268778631) (lf 1044951125180874820) (lf 10268778631) (lf 10268778631)) (node (lf 1630403) (lf 8707800059272789360708) (lf 1630403) (lf 1630403)) (lf 139104127590605) (lf 3383707)) (node (node (lf 10268893319) (lf 7674485122781442850828) (lf 10268893319) (lf 10268893319)) (lf 8707854109071898083468) (lf 16712130803) (lf 113260301500462)) (node (node (lf 1400875) (lf 6936714443421567451156) (lf 1400875) (lf 1400875)) (lf 9076798002143725928598) (lf 9408965512754617893054) (lf 112162266251316)) (node (node (lf 134702322573477) (lf 1098971775351849002) (lf 134702322573477) (lf 134702322573477)) (lf 7047258149) (lf 3408201) (lf 1062972117002059788)))) (node (node (node (node (lf 1204359) (lf 1153037514090479652) (lf 1204359) (lf 1204359)) (node (lf 1107989974220161174) (lf 8781713122063677227050) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7449927719) (lf 3539285)) (node (node (lf 1171471) (lf 7010402333927667777544) (lf 1171471) (lf 1171471)) (lf 8486430125394151096454) (lf 1958097) (lf 1335354)) (node (node (lf 1279055281267048460) (lf 8560054939110678544396) (lf 1279055281267048460) (lf 1279055281267048460)) (lf 14027448525) (lf 9445854497302812360920) (lf 13825065000)) (node (node (lf 34637770743823) (lf 6936777502612443775012) (lf 34637770743823) (lf 34637770743823)) (lf 1810635) (lf 3293449) (lf 16643981370))) (node (node (node (lf 9463472261) (lf 950373881993625642) (lf 9463472261) (lf 9463472261)) (node (lf 1548349) (lf 1098981670956531768) (lf 1548349) (lf 1548349)) (lf 13282196222757367775272) (lf 3211625)) (node (node (lf 1712271) (lf 7231889363602151653384) (lf 1712271) (lf 1712271)) (lf 8560262142083443769480) (lf 68727329169461) (lf 17046986878)) (node (node (lf 88255274378863047984037892) (lf 9445615748240659480588) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 64327135043605) (lf 17114816747) (lf 12214255660)) (node (node (lf 8929043885775664726162) (lf 8707800041680603316260) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1827023) (lf 3162407) (lf 138552290541646))) (node (node (node (lf 11208351879) (lf 1004417078730031164) (lf 11208351879) (lf 11208351879)) (node (lf 34638576148527) (lf 8781695117560772362300) (lf 34638576148527) (lf 34638576148527)) (lf 16846250155) (lf 3424633)) (node (node (lf 99516071190675) (lf 8560145008904202862600) (lf 99516071190675) (lf 99516071190675)) (lf 12248998395249496195084) (lf 139104664461525) (lf 1245242)) (node (node (lf 1035927981061849222) (lf 846754799298215950) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1827033) (lf 14093889002893577470014) (lf 16643981358)) (node (node (lf 64325255864357) (lf 8560136018197622521894) (lf 64325255864357) (lf 64325255864357)) (lf 1990887) (lf 3391803) (lf 1004392886252634124))) (node (node (node (lf 13490135177) (lf 1062965524495695952) (lf 13490135177) (lf 13490135177)) (node (lf 97926681115943859833552900) (lf 8707908152260916215888) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 61029808201775) (lf 1335448)) (node (node (lf 10671546503) (lf 6125057699778824273932) (lf 10671546503) (lf 10671546503)) (lf 12322785372643846045710) (lf 17114783987) (lf 13423067208)) (node (node (lf 15704875170) (lf 1098959680723943444) (lf 15704875170) (lf 15704875170)) (lf 8120901717) (lf 8658083961) (lf 138550545711156)) (node (node (lf 134702859460757) (lf 7674692304856976687146) (lf 134702859460757) (lf 134702859460757)) (lf 7852564549) (lf 3440973) (lf 1153044109549633548)))) (node (node (node (node (lf 1335435) (lf 1004406082137194534) (lf 1335435) (lf 1335435)) (node (lf 66524279136309) (lf 1153019369732112434) (lf 66524279136309) (lf 66524279136309)) (lf 16577798375) (lf 3359067)) (node (node (lf 13892706443) (lf 7674512142180183867400) (lf 13892706443) (lf 13892706443)) (lf 57729259970569) (lf 2105577) (lf 13691543628)) (node (node (lf 999903581552427150) (lf 1044912086343680012) (lf 999903581552427150) (lf 999903581552427150)) (lf 1712335) (lf 1153058410315186392) (lf 17046683688)) (node (node (lf 61027123585039) (lf 1098968476816965668) (lf 61027123585039) (lf 61027123585039)) (lf 2056415) (lf 3293461) (lf 113263120072776))) (node (node (node (lf 10000375941) (lf 1062972119015325738) (lf 10000375941) (lf 10000375941)) (node (lf 68723570860077) (lf 9445588753031174275132) (lf 68723570860077) (lf 68723570860077)) (lf 16712016101) (lf 3244397)) (node (node (lf 114358739894408) (lf 8781415865796572561416) (lf 114358739894408) (lf 114358739894408)) (lf 13893214411) (lf 112434676557187076642734132) (lf 98966247473192)) (node (node (lf 125356406513826) (lf 9445669791436188024844) (lf 125356406513826) (lf 125356406513826)) (lf 134704470204565) (lf 14020102025499227619388) (lf 13825065004)) (node (node (lf 31339638579237) (lf 9445795905419894161444) (lf 31339638579237) (lf 31339638579237)) (lf 1056849) (lf 3522863) (lf 139652204838996))) (node (node (node (lf 7305658333200028598407) (lf 1071979319478042684) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 140200551833759) (lf 9003074060844199149628) (lf 140200551833759) (lf 140200551833759)) (lf 68726792233005) (lf 3219847)) (node (node (lf 117110136316053) (lf 8560226073697495678984) (lf 117110136316053) (lf 117110136316053)) (lf 114912724033677) (lf 9298276040563618513076) (lf 14228324436)) (node (node (lf 57727112241189) (lf 8707709957593427836942) (lf 57727112241189) (lf 57727112241189)) (lf 1728711) (lf 141304358985919) (lf 927853678659469358)) (node (node (lf 64325524299797) (lf 7674701309857208188966) (lf 64325524299797) (lf 64325524299797)) (lf 1925283) (lf 3178813) (lf 116007872430092))) (node (node (node (lf 2885804043) (lf 1153049062116687976) (lf 2885804043) (lf 2885804043)) (lf 8412670172896167502018) (lf 16040943823) (lf 1335336)) (node (node (lf 972861642219094152) (lf 7674584201973245181964) (lf 972861642219094152) (lf 972861642219094152)) (lf 131405532684431) (lf 2039929) (lf 16644292728)) (node (node (lf 33538124898341) (lf 6272640672762163413028) (lf 33538124898341) (lf 33538124898341)) (lf 14564368585) (lf 17249067257) (lf 112162400469046)) (node (node (lf 1098981675319574676) (lf 9002857878166480322602) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 16443580645) (lf 3457359) (lf 950352989795991572))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 950352990869733412) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339772796967) (lf 8560172049193664806954) (lf 31339772796967) (lf 31339772796967)) (lf 15906676901) (lf 3244369)) (node (node (lf 7453250302387237781643) (lf 6051162634893771505672) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 5302198343) (lf 16040960233) (lf 112161125400620)) (node (node (lf 483355) (lf 7674593209172499939340) (lf 483355) (lf 483355)) (lf 8781650092016033906830) (lf 66528305946681) (lf 376872)) (node (node (lf 59926403964941) (lf 7010528450110397169700) (lf 59926403964941) (lf 59926403964941)) (lf 16711884953) (lf 3219847) (lf 139650191573046))) (node (node (node (lf 872488965) (lf 116009885696042) (lf 872488965) (lf 872488965)) (node (lf 34638710399019) (lf 9002857882564526833714) (lf 34638710399019) (lf 34638710399019)) (lf 15503777959) (lf 3375457)) (node (node (lf 113810124955783) (lf 8560027915313891016712) (lf 113810124955783) (lf 113810124955783)) (lf 128106595147973) (lf 16443662515) (lf 14228676692)) (node (node (lf 417827) (lf 8560136003903971360780) (lf 417827) (lf 417827)) (lf 696403) (lf 8523833403) (lf 1117009263874179112)) (node (node (lf 92484965266054652776169490) (lf 8781496945983028166692) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 2056395) (lf 3522845) (lf 113263388508236))) (node (node (node (lf 13221798021) (lf 1153044111562899498) (lf 13221798021) (lf 13221798021)) (node (lf 11658900734477227950124) (lf 9445615774628938547260) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 7315742763) (lf 3178869)) (node (node (lf 12013756563) (lf 7674692286165279014920) (lf 12013756563) (lf 12013756563)) (lf 8634004080183119200394) (lf 139104664576181) (lf 98966247473196)) (node (node (lf 30239724216359) (lf 6936714440123032567822) (lf 30239724216359) (lf 30239724216359)) (lf 729159) (lf 9445872513900345131196) (lf 12080021550)) (node (node (lf 64325524299827) (lf 8707628905994274553894) (lf 64325524299827) (lf 64325524299827)) (lf 106994141370981130044981282) (lf 3522869) (lf 950352988990685192))) (node (node (node (lf 9740205152082650513412) (lf 1071979319612260414) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 139650796011678) (lf 8560172060188781084734) (lf 139650796011678) (lf 139650796011678)) (lf 139104127639757) (lf 3506557)) (node (node (lf 3691175943) (lf 8707908112678497615880) (lf 3691175943) (lf 3691175943)) (lf 8117504253868195217548) (lf 8523817079) (lf 1294376)) (node (node (lf 57728185999397) (lf 8707800029585975410702) (lf 57728185999397) (lf 57728185999397)) (lf 2023623) (lf 9445881521099733975230) (lf 12080070708)) (node (node (lf 103915996995733) (lf 846770192461004842) (lf 103915996995733) (lf 103915996995733)) (lf 7315726437) (lf 3293509) (lf 950373879980359692)))) (node (node (node (node (lf 1335429) (lf 1062965521542905892) (lf 1335429) (lf 1335429)) (node (lf 105015642841255) (lf 8781587021274110623786) (lf 105015642841255) (lf 105015642841255)) (lf 1892455) (lf 3424597)) (node (node (lf 13758472331) (lf 8559919828922833928200) (lf 13758472331) (lf 13758472331)) (lf 13490512007) (lf 1958121) (lf 13087703092)) (node (node (lf 499733) (lf 7010528436916257636364) (lf 499733) (lf 499733)) (lf 5436465225) (lf 113643491687329514818043960) (lf 475176)) (node (node (lf 59927477723149) (lf 8781415881189735350308) (lf 59927477723149) (lf 59927477723149)) (lf 1558312546783019034) (lf 3514795) (lf 13690830906))) (node (node (node (lf 4630618117) (lf 950363986388828202) (lf 4630618117) (lf 4630618117)) (node (lf 94905178124558541550665770) (lf 1044938474622779448) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 66527500509225) (lf 3514795)) (node (node (lf 14026924173) (lf 8707610875103090622472) (lf 14026924173) (lf 14026924173)) (lf 7969930299079227113608) (lf 68727597867093) (lf 16644595832)) (node (node (lf 1466531) (lf 8707718963693170966540) (lf 1466531) (lf 1466531)) (lf 1728659) (lf 16980599027) (lf 112155286683692)) (node (node (lf 133602945179827) (lf 7674728330355460833316) (lf 133602945179827) (lf 133602945179827)) (lf 14832804045) (lf 3260709) (lf 139651667968076))) (node (node (node (lf 2617319431) (lf 129756532932664) (lf 2617319431) (lf 2617319431)) (node (lf 16912982196) (lf 9002947960054632546364) (lf 16912982196) (lf 16912982196)) (lf 16846282987) (lf 3252619)) (node (node (lf 5704425477) (lf 9445579717244617195528) (lf 5704425477) (lf 5704425477)) (lf 44535388872717) (lf 136905641205973) (lf 1245230)) (node (node (lf 100066766635142) (lf 6936741461720796839950) (lf 100066766635142) (lf 100066766635142)) (lf 974871) (lf 9445872510601273245884) (lf 13690830894)) (node (node (lf 33538930286613) (lf 1044926379994841126) (lf 33538930286613) (lf 33538930286613)) (lf 1876163) (lf 3211577) (lf 1153037512211431432))) (node (node (node (lf 110511187370119) (lf 1062965523690389572) (lf 110511187370119) (lf 110511187370119)) (node (lf 1663171) (lf 9445669822222513602628) (lf 1663171) (lf 1663171)) (lf 1135037413930598604) (lf 3408255)) (node (node (lf 12282175639) (lf 8707502790911056789516) (lf 12282175639) (lf 12282175639)) (lf 61028331806795) (lf 17114800375) (lf 12080889908)) (node (node (lf 32438747504683) (lf 9002749779680795328532) (lf 32438747504683) (lf 32438747504683)) (lf 1777753) (lf 2105473) (lf 113261777895476)) (node (node (lf 134702322573461) (lf 1153014971685601322) (lf 134702322573461) (lf 134702322573461)) (lf 7852630117) (lf 3424585) (lf 1071979316256817164)))) (node (node (node (node (lf 1335431) (lf 1153044111160246308) (lf 1335431) (lf 1335431)) (node (lf 1107986125593821334) (lf 9445795908718429044778) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7986798631) (lf 3359063)) (node (node (lf 43433863536651) (lf 7231763262812585050120) (lf 43433863536651) (lf 43433863536651)) (lf 1646665) (lf 1941737) (lf 1597498)) (node (node (lf 999886538786652302) (lf 8707628891700623392780) (lf 999886538786652302) (lf 999886538786652302)) (lf 14027448525) (lf 1153058410315284712) (lf 14227767336)) (node (node (lf 61027123585067) (lf 9002812838871671652388) (lf 61027123585067) (lf 61027123585067)) (lf 2056413) (lf 3326217) (lf 16912449594))) (node (node (node (lf 10000343173) (lf 1004417077522071594) (lf 10000343173) (lf 10000343173)) (node (lf 4094124085) (lf 1153024867290284088) (lf 4094124085) (lf 4094124085)) (lf 13282196222757233557544) (lf 3309929)) (node (node (lf 1155209) (lf 7674611221371986198536) (lf 1155209) (lf 1155209)) (lf 8560262142083443753096) (lf 112434676557187077582389300) (lf 17047249022)) (node (node (lf 88255274414891845003001860) (lf 8560226075896518934540) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 12544308436063486623812) (lf 2072701) (lf 475180)) (node (node (lf 1089970077883973778) (lf 8707908128071660404772) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 2089183) (lf 3326247) (lf 139651802185806))) (node (node (node (lf 13355835527) (lf 1044951124644003900) (lf 13355835527) (lf 13355835527)) (node (lf 69823216705591) (lf 9003056046445689634876) (lf 69823216705591) (lf 69823216705591)) (lf 15772246187) (lf 3449251)) (node (node (lf 117108257235091) (lf 8781505937789120135176) (lf 117108257235091) (lf 117108257235091)) (lf 12249124497688531386380) (lf 139104664461493) (lf 13423018056)) (node (node (lf 1035927981061849222) (lf 7231970431693979353102) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1777863) (lf 14093889002893577404478) (lf 16912449582)) (node (node (lf 64325255864341) (lf 8707709970787567370278) (lf 64325255864341) (lf 64325255864341)) (lf 1892547) (lf 3440955) (lf 950350790235832332))) (node (node (node (lf 900803497552822404) (lf 1062972121565462608) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 117111747322053) (lf 8781713142954398154832) (lf 117111747322053) (lf 117111747322053)) (lf 69826438094895) (lf 1597592)) (node (node (lf 12282224791) (lf 6272631652368769122316) (lf 12282224791) (lf 12282224791)) (lf 12322920481182758551566) (lf 16577880247) (lf 13691502668)) (node (node (lf 128654337392778) (lf 8707709960891962720276) (lf 128654337392778) (lf 128654337392778)) (lf 729161) (lf 8658067577) (lf 139650057355316)) (node (node (lf 134702322458773) (lf 8560136020396645777450) (lf 134702322458773) (lf 134702322458773)) (lf 7852564517) (lf 3457357) (lf 950352989393338382)))) (node (node (node (node (lf 1335443) (lf 1062965521677123622) (lf 1335443) (lf 1335443)) (node (lf 66524279136297) (lf 7010609522600271380530) (lf 66524279136297) (lf 66524279136297)) (lf 15638257831) (lf 3440987)) (node (node (lf 10671480967) (lf 6272631650169745866760) (lf 10671480967) (lf 10671480967)) (lf 57729796874249) (lf 1908945) (lf 13691805772)) (node (node (lf 8191210140077751713934) (lf 1062926485121597452) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 14027432137) (lf 1153058410180968664) (lf 918844280247222312)) (node (node (lf 11142328850567594852366) (lf 7010609514903689986084) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1826971) (lf 3375389) (lf 116561655005256))) (node (node (node (lf 11074117765) (lf 1071972721200316458) (lf 11074117765) (lf 11074117765)) (node (lf 8389107771) (lf 7674728343549600366652) (lf 8389107771) (lf 8389107771)) (lf 15638241481) (lf 3309933)) (node (node (lf 3422724115) (lf 7674647250169005228040) (lf 3422724115) (lf 3422724115)) (lf 15772262603) (lf 139104933028083) (lf 1245224)) (node (node (lf 125355399856260) (lf 8707908114877520871436) (lf 125355399856260) (lf 125355399856260)) (lf 9003002018649834406084) (lf 14020102025499227553852) (lf 14227767340)) (node (node (lf 31339638579221) (lf 765703199876530214) (lf 31339638579221) (lf 31339638579221)) (lf 193522637144144) (lf 3162419) (lf 138555109113976))) (node (node (node (lf 1122313) (lf 1098994320172548156) (lf 1122313) (lf 1122313)) (node (lf 12819284126) (lf 9445795918614033694780) (lf 12819284126) (lf 12819284126)) (lf 13429788191944845590604) (lf 3375485)) (node (node (lf 954846693886673028) (lf 8707800026287440527368) (lf 954846693886673028) (lf 954846693886673028)) (lf 130306960629957) (lf 9298276040563618382004) (lf 16644243576)) (node (node (lf 31338833174537) (lf 8781496933888400261134) (lf 31338833174537) (lf 31338833174537)) (lf 2023635) (lf 141304358887615) (lf 1135043453861691438)) (node (node (lf 64324987297813) (lf 8707800042780114944038) (lf 64324987297813) (lf 64324987297813)) (lf 1990851) (lf 3350935) (lf 950362884863918092))) (node (node (node (lf 11476770955) (lf 1071986468652433516) (lf 11476770955) (lf 11476770955)) (lf 7822338331541218279556) (lf 17114718439) (lf 1597480)) (node (node (lf 118757524684948) (lf 8560027917512914272268) (lf 118757524684948) (lf 118757524684948)) (lf 8781650092566125297862) (lf 66528440393785) (lf 16912728188)) (node (node (lf 24741897609229) (lf 6936723459416915230756) (lf 24741897609229) (lf 24741897609229)) (lf 16711885013) (lf 17249050873) (lf 113261912113206)) (node (node (lf 1098977826827436180) (lf 9445579735936314867754) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15638241477) (lf 3490127) (lf 950362885400789012))))) (node (node (node (node (node (lf 1106053) (lf 950362886474530852) (lf 1106053) (lf 1106053)) (node (lf 34638441930791) (lf 9445615764733333897258) (lf 34638441930791) (lf 34638441930791)) (lf 16443547845) (lf 3293521)) (node (node (lf 1155085) (lf 6936606350433440595976) (lf 1155085) (lf 1155085)) (lf 5302181895) (lf 16040960209) (lf 1335342)) (node (node (lf 10671579283) (lf 8560036924712169029644) (lf 10671579283) (lf 10671579283)) (lf 1712209) (lf 70926621024313) (lf 113254932529192)) (node (node (lf 33538124849165) (lf 7674611236765148987428) (lf 33538124849165) (lf 33538124849165)) (lf 1007699) (lf 3252619) (lf 9298077847537477845046))) (node (node (node (lf 2483101701) (lf 846770194004541482) (lf 2483101701) (lf 2483101701)) (node (lf 33539064487979) (lf 9445579740334361378866) (lf 33539064487979) (lf 33539064487979)) (lf 9076870068535266164902) (lf 3408225)) (node (node (lf 927828394254614662) (lf 8707601867903835865096) (lf 927828394254614662) (lf 927828394254614662)) (lf 114912455598217) (lf 16577880243) (lf 16643981347)) (node (node (lf 1351843) (lf 8707709956493916209164) (lf 1351843) (lf 1351843)) (lf 1745107) (lf 8255332411) (lf 1135043453861691432)) (node (node (lf 92487031319406406334308386) (lf 9002857874867945439268) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 1663131) (lf 3178789) (lf 116561923440716))) (node (node (node (lf 7231862348606289805445) (lf 846774592051052594) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1548468) (lf 8560226102284798001212) (lf 1548468) (lf 1548468)) (lf 7449960491) (lf 3195253)) (node (node (lf 7748434236364146507923) (lf 8560136001704948105224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1679437) (lf 139104933028069) (lf 10201022508)) (node (node (lf 88859811084653856798556166) (lf 8560027918612425900046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 974937) (lf 9445872513900345000124) (lf 12214255662)) (node (node (lf 29140480991253) (lf 6936777503711955402790) (lf 29140480991253) (lf 29140480991253)) (lf 1892581) (lf 3359031) (lf 950367282642059272))) (node (node (node (lf 1188989886728839174) (lf 1153044112905076798) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 565315) (lf 8560226103384309628990) (lf 565315) (lf 565315)) (lf 16980484325) (lf 3539325)) (node (node (lf 10268893331) (lf 6051171644292049518604) (lf 10268893331) (lf 10268893331)) (lf 8707800064226900869260) (lf 8121147447) (lf 1294380)) (node (node (lf 57727112224777) (lf 8707908115977032499214) (lf 57727112224777) (lf 57727112224777)) (lf 1630359) (lf 9445881521099197104318) (lf 1135006070465839156)) (node (node (lf 134702859460787) (lf 936842186350592042) (lf 134702859460787) (lf 134702859460787)) (lf 7852597349) (lf 3342661) (lf 1044951121422778380)))) (node (node (node (node (lf 1597573) (lf 1062972118612672548) (lf 1597573) (lf 1597573)) (node (lf 855784546461073558) (lf 9445669807928862441514) (lf 855784546461073558) (lf 855784546461073558)) (lf 7449944167) (lf 3473749)) (node (node (lf 13758472325) (lf 6272532570977943535624) (lf 13758472325) (lf 13758472325)) (lf 15503843527) (lf 17248936145) (lf 12215148598)) (node (node (lf 499725) (lf 7231889365801174908940) (lf 499725) (lf 499725)) (lf 5436448841) (lf 113643749955258445145505848) (lf 13422362664)) (node (node (lf 25841409253391) (lf 9445498667844487168036) (lf 25841409253391) (lf 25841409253391)) (lf 1827037) (lf 3178761) (lf 13825065018))) (node (node (node (lf 4630683653) (lf 1004407181917274154) (lf 4630683653) (lf 4630683653)) (node (lf 94905178124558541550665754) (lf 1062952873400696888) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13282196222757368004648) (lf 3309923)) (node (node (lf 1171593) (lf 6936741458422261956616) (lf 1171593) (lf 1171593)) (lf 8560226109437932765320) (lf 68727597867061) (lf 16912769148)) (node (node (lf 1351717) (lf 7674728317161321299980) (lf 1351717) (lf 1351717)) (lf 1744981) (lf 16980599019) (lf 12080021548)) (node (node (lf 819754100241744018) (lf 8560172045895129923620) (lf 819754100241744018) (lf 819754100241744018)) (lf 16980353237) (lf 3309861) (lf 116562057658446))) (node (node (node (lf 2617368583) (lf 1004407183125233724) (lf 2617368583) (lf 2617368583)) (node (lf 16912982196) (lf 9445669817824467091516) (lf 16912982196) (lf 16912982196)) (lf 16040943819) (lf 3375481)) (node (node (lf 5704687637) (lf 7231979435594699227144) (lf 5704687637) (lf 5704687637)) (lf 59928820162573) (lf 136905641205941) (lf 12080840756)) (node (node (lf 126456052375714) (lf 8707628892800135020558) (lf 126456052375714) (lf 126456052375714)) (lf 12618104419557378146326) (lf 2089087) (lf 13825065006)) (node (node (lf 64325524332597) (lf 7231970444888118886438) (lf 64325524332597) (lf 64325524332597)) (lf 1876131) (lf 3309881) (lf 950340894631034892))) (node (node (node (lf 10268778629) (lf 1153037516237963332) (lf 10268778629) (lf 10268778629)) (node (lf 46734412161093) (lf 8707908145663846449220) (lf 46734412161093) (lf 46734412161093)) (lf 1957999) (lf 3473791)) (node (node (lf 10671546515) (lf 6936642381429482881036) (lf 10671546515) (lf 10671546515)) (lf 61028331806735) (lf 16712130791) (lf 12215107638)) (node (node (lf 90068884532266470469812234) (lf 801722101290909716) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 729173) (lf 70927023841401) (lf 116560312827956)) (node (node (lf 103915996881045) (lf 7010609518202224869418) (lf 103915996881045) (lf 103915996881045)) (lf 7315693637) (lf 3375437) (lf 1098994316951322636)))) (node (node (node (node (lf 1597575) (lf 950352991003951142) (lf 1597575) (lf 1597575)) (node (lf 1107989974220062870) (lf 846774590507515954) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6912794663) (lf 3424599)) (node (node (lf 43433863536647) (lf 7674485120582419595272) (lf 43433863536647) (lf 43433863536647)) (lf 57729796874309) (lf 2105581) (lf 13423108168)) (node (node (lf 999903581552459926) (lf 9445498654650347634700) (lf 999903581552459926) (lf 999903581552459926)) (lf 14027448521) (lf 1153058410315284696) (lf 16643981352)) (node (node (lf 61026049810447) (lf 846766893926121508) (lf 61026049810447) (lf 61026049810447)) (lf 1810587) (lf 3244301) (lf 17046683706))) (node (node (node (lf 11074084997) (lf 1044951123436044330) (lf 11074084997) (lf 11074084997)) (node (lf 68723570860085) (lf 1153051255569743928) (lf 68723570860085) (lf 68723570860085)) (lf 16712016103) (lf 3342697)) (node (node (lf 1712269) (lf 8560054936911655288840) (lf 1712269) (lf 1712269)) (lf 1663051) (lf 112434528969722038816768052) (lf 1294488)) (node (node (lf 125906229436549) (lf 8707800028486463782924) (lf 125906229436549) (lf 125906229436549)) (lf 12544182333624451366932) (lf 70926889558077) (lf 13422362668)) (node (node (lf 1482805) (lf 8781695104366632828964) (lf 1482805) (lf 1482805)) (lf 1826975) (lf 3162411) (lf 136353669906516))) (node (node (node (lf 11208417415) (lf 1062965523153518652) (lf 11208417415) (lf 11208417415)) (node (lf 69823216705583) (lf 9445777904215524180028) (lf 69823216705583) (lf 69823216705583)) (lf 9224444023324234301610) (lf 3506553)) (node (node (lf 99516071190661) (lf 7674728314962298044424) (lf 99516071190661) (lf 99516071190661)) (lf 130305886871749) (lf 139104664330421) (lf 13691453516)) (node (node (lf 31338833174565) (lf 7674692289463813898254) (lf 31338833174565) (lf 31338833174565)) (lf 2023641) (lf 14093889002893308969022) (lf 17046683694)) (node (node (lf 33538661720085) (lf 8781496947082539794470) (lf 33538661720085) (lf 33538661720085)) (lf 1892515) (lf 3506491) (lf 950352989259120652))) (node (node (node (lf 1006739467) (lf 1153037517043269712) (lf 1006739467) (lf 1006739467)) (node (lf 112713432342661) (lf 9445795929609149972560) (lf 112713432342661) (lf 112713432342661)) (lf 13503584176538450182222) (lf 1335454)) (node (node (lf 12282159239) (lf 738667308461096972) (lf 12282159239) (lf 12282159239)) (lf 12322920481182758518798) (lf 17114783975) (lf 13825720398)) (node (node (lf 128654337392778) (lf 9002857866071852417044) (lf 128654337392778) (lf 128654337392778)) (lf 991321) (lf 141304359002361) (lf 12214288438)) (node (node (lf 846776247694688404) (lf 8707709972986590625834) (lf 846776247694688404) (lf 846776247694688404)) (lf 6778560549) (lf 3359055) (lf 846754800841752590)))) (node (node (node (node (lf 1597587) (lf 1062972118746890278) (lf 1597587) (lf 1597587)) (node (lf 66524279119913) (lf 7674692309255023198258) (lf 66524279119913) (lf 66524279119913)) (lf 16040911047) (lf 3490139)) (node (node (lf 13892706439) (lf 6936714436824497684488) (lf 13892706439) (lf 13892706439)) (lf 99135754527527676485877828) (lf 2105553) (lf 13825761358)) (node (node (lf 303139) (lf 7010609501709550452748) (lf 303139) (lf 303139)) (lf 1712333) (lf 2056315) (lf 927851479636181032)) (node (node (lf 91277957943849737030778894) (lf 7674692301558441803812) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1728715) (lf 3391773) (lf 136352864600136))) (node (node (node (lf 13221601413) (lf 1071979318270083114) (lf 13221601413) (lf 13221601413)) (node (lf 4094074925) (lf 8560172059089269456956) (lf 4094074925) (lf 4094074925)) (lf 16712016073) (lf 3162479)) (node (node (lf 3422740499) (lf 846751500763332616) (lf 3422740499) (lf 3422740499)) (lf 13758980235) (lf 136905641320661) (lf 109961363914792)) (node (node (lf 1026919682161262724) (lf 9445795892225754628108) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 8117540287063797563540) (lf 141304224522429) (lf 16643981356)) (node (node (lf 64325255864371) (lf 6936741474914936373286) (lf 64325255864371) (lf 64325255864371)) (lf 843877) (lf 3227955) (lf 139654620758136))) (node (node (node (lf 1188972292462395396) (lf 1153037515701092412) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 17047216310) (lf 9445804925813288452156) (lf 17047216310) (lf 17047216310)) (lf 110016824868412175078228012) (lf 3391869)) (node (node (lf 954862087250813074) (lf 8781587002582412951560) (lf 954862087250813074) (lf 954862087250813074)) (lf 121509793800333) (lf 9298262528114529304756) (lf 16912679036)) (node (node (lf 57728185999399) (lf 9445579720543152078862) (lf 57728185999399) (lf 57728185999399)) (lf 1728663) (lf 140204578889919) (lf 1144050653250650158)) (node (node (lf 93091568025198314593337364) (lf 8707908129171172032550) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1990819) (lf 3547567) (lf 1004406080392364044))) (node (node (node (lf 11476787339) (lf 1099008065611399276) (lf 11476787339) (lf 11476787339)) (lf 8412634141899923931268) (lf 16040911055) (lf 113260637044776)) (node (node (lf 972861642219094152) (lf 8707601870102859120652) (lf 972861642219094152) (lf 972861642219094152)) (lf 8191291231262545068174) (lf 70926621122665) (lf 17046945918)) (node (node (lf 59926403964965) (lf 8707610890496253411364) (lf 59926403964965) (lf 59926403964965)) (lf 14564368537) (lf 141304291885304) (lf 116560447045686)) (node (node (lf 1098981675319459988) (lf 7674701312056231444522) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 15638241445) (lf 3539279) (lf 950373880517230612))))))
set_option maxRecDepth 524288 in
private def p17587 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x54e094842502a50f6e1ed83d100a2054228ac03b01210bae09582ea897702041d544b586d203fa222c12d0889115620384da889f140425a4447883a04da222c0c303da22ea1f1c07f02e90f0e31185e4865f01f40bc42fb818606d609681b482a701640a942b58086113a141c51506ae1472126c5810009069e0908205034d091613482e10505089e16e82d70755088e32c85bc8407157412f41e3874a0ba20dec58b0c9506962a283950a9905be1348282828301641b541398c82192209bc05302a1048e0a6814f0022088a03dc6590b6501e6135805505f6107c1494049824e2304122889b009206dc0de4049848a226c460812702821a1446b8137024608a445a807b11a2012409e800702a2053420e8201041a236c45e83e9017a01e411388c503e223841998503094611540d44079828208a445a807b11a2049c024813d000e054421088df088e053410688bd007a222c03c8201024604dc34288d7048a226c1e181a503e216fc4628587030216e40b7407b8282048c09b81e304050126122889b081223840a0868507fe0abc19788c111b6140c1f183c7045222d4091813711ae00bc1338127029e05440248053112e01ec126813911a2083445e80bd0946001425b84450b01093610082451136102447081410d0a0ffc157832f1182236c28183e3024604dc10188d1041a12ea114c1270451048e0938123116a08a6112813d079205ca112c00700120544111c3d102e9078e09b8127027222d40b981710792002409e4139844a08a40f141378d0a235c093813b026e04e20f1c8bd03c62312101c24511361a1446b82b511c20ccc1f988c1024e080c01e813d07fe101446d88dd0a06093411188c503c612ee45e84a3034a115625b85bd088b1964322422391360ccc1f988c10a7212ec32385850b9a088a126c3c70282049c3264203848a23042228203049a22f2222c2450d0a235c15a83c3049b078c12688c48787226c4708333005e22f405e81a50b7a160c2cc80d0856b091444d8127081204f409d803d03e216da0d2c0bd0349093e2048221824e14da0a0c22111c2091444d824f078623140a0803d0569050611088e1049e0f0c46288dd08aa22d40c18445081222ac090824511362304093814103d622f405e8205044e06942df85870b7216ac0b744558442238412783c3118a10244558127027a23740938009007a01140ba888b11ae0b9c22882d1031a115446f43c391ba102409381f10282002401e80451116235c17382d10e6206140b888b4849f088447083c3118a07c42a0824e878708844708409024e0f0c1f688b50302222c29bc03d02790f0e09383c3116a0fb6225817287870884470824501f21b140f588bd044e1b1a110c8ab048a049c1f688bd044208042e788c50786236c1ff813d007a09321e1c3ed117a08042e788c5078614e429b88dd092e238a2e7c12703c622621e1c8c10a060f9c0af8411078610ba2cdc269008a102c13f432f865e0ccc46b845984d2011420582808787230428183e707da22f4122889b024e18cc2c286390c8e12ec25a832f06660f0c46b8269008a102c1418141058e078c22c845d11b9116646282e1056b044444542219156091444d88c10d0a235c1f9802f0666116446d85030822057c11085b30b0618c421742219182057c09082b50006226c46082210b9e03442c5c58b0b351166122889b07da22f409383ff027a04ec01e81e30b6d0936126888a87db0484122889b118202f42518205035216f42c186450d0a235c1f98333096e140c28088db0936238a122c1270082091446e84050279091602088c1024e0914445863b036e07bc0f481f5118a22f44708539024a128c1f6813d078e0f241ff88db0a0612d432285830b6616f422c88ab0c9a069c11382eb11691936100814e88b304940af820508b118ee02085e3824e04e2175c07d02e9091602081270272091445a804103de23140c6868505d5116615a800303510bae0438459024e235c17382d1027a230409383c707920ffc46d870302be22ac0a8801102e9091603c818505d609140f788c485d7021c22c80411182049c0a083cb0816102446b88e105a20b9c458873085cf0bac1c982e68bb70afc17445b7911604444624245836e111409181e903ea22f447082270a7205bc2db85830bb6091222fc64d0bc50936088889a826f010444d803d1116008c0048267024e0f241f18405081204dc46e88e105a20ccc13985e30b0e18ec0ba88b5088a061422f81110a6a09344624685824e0114205813c8b5701ec44b80790156222a22ac72d0d0a06440cc88b5112e01fc0b841778c9a16aa041c455010605da45dc4a5036906f60de81d5117a238420484a5036a002c0a048b1837e22f406181b4913306bc0d8800b07960502449c21d0da1223e03f8179889605e20cac893032a22640c988ba832b066c0ca888e912722c4449819711a92a061d98a809517114c0ba4a898212008215ac41102910abe15a8355055d113e134833b080e0a0a226c44f089a0eaa543c38301fd2a161c18100886b189c219c6610c150efe21a83bf08652a0e15c82d28bfb0ed41b5855f0755163633882f10b1a17f2540c289060529fe228817894fb13e41304a7b870a0402081c105046a08ba07cc10306b203e2301c5e10cb6180a232c46508d60f82099c11f0265) (ReplayFast.packedGroup 6 0x198431383bd060e19441da86810d0622f4273873304b6144408b811b0a8210a42168107013a1cdc46d80211572010c15741ff895612bc0ff872e917b0ddc2ba88bc958312b419283770aea1b9c0748735047a148c29d86650c5a2b02334c6690d912b063088ac1067128ee272856f0a42090425788bd842214ea334c06b0afe1cfc3a0824b0e8615bc39a823d06ee13942908ab70aa628ec334825f0cd6182432e8237117a1cbc39e8a8f81b62a3a396c1270e592b0606480fc957f14bc29683e08bdb19542f64abd88ce2af22c4c4cb0b1116962ef85a4957b11841f04ab981d201cc07d4ab5898a135431d49db8cd619a42a9406b80d61b222e9c4f10b57132c28b44bd8a4a09542748552867716ac2e9406b86761a04341806b0afa0e1427684bd0a2d01ae19d806b0dcd191e278851a8b1b149412a88b080d703a4035807314f501ae341868113961cec2be864701d20edc1c2873715720a142c684f114f6146c2c5851700d601bc21b84cb09920a4c070832d06d5163639a8743156e149439984e913b60c7c39c82b90e5611d42c6855893b71ccc39a8743156e03a41db86810e021cac12f81450236276c04e814c939703a41db80a1022a041c08488db14f5191e07483b7070a0e441cb8115022e0274050825f09e229ec28d836b00e610dc149433b8d920cec37344d7876a12042b1856709f2097219dc33b0e8615e426b45f7876e0a2418c86468bd30874273850e89af0cec3a180e911c214ac55d873b156a1cfc28e873309ce1c0410e837701d20edc34086830e6e10b455c828509ae0c7c39c82b90bd219ac2fb82f305e2024c23781150ac6041c08483570c9f236c08045e98c9e17a4286829f095609bc2a3873d048e0d061bf834089af14ac55d873b0e7e147439984e70e02087426b89ca8a3b0edc12d851c939714ac55d873b0e6e0a1439f8701085a272c23782f10bee19ac327850d095612242a144d78d060adc15c873908d20ba417185cd0a86023c12384d709aa0a024e5c7010a560edc340856309f213dc399872b029e05144e54abb876e1204050856306ca22aa55ac0e9076e1cfc3408701072e0ec41d78117022a1ce439e825b012602740508733029a1cac39d821d028a0c2c55a87370642272a55ac2b906160ddc216826f050a0a7c398c2f3154e17a219dc735067615b439f84e501d20ddc55a852501d22adc2a986690cd618941de873115730c1c1db86810d060c3c18687390e7611a405082bb022a0bfc174810702120a440478020866f0c9419b473191c21cda19dc73f09ca1cd4074870106ee15cc55a8731043e1cbc39f857306ee139429280e9076e2adc2a986690cd618941de830706751cc607484e506ee15cc55a85250e6219ac3348ab70aa51cc62b9837709ca153c32786250a16143c1de84ab085210b418387310e6e01cc1c182b305160a24241873b09420c2c234873886772ae41c1873706760c341d4873b0142045255cc30701d20edc340868302022a5403983a906752ade12b872a956b14941cb83b10e720edc08b811504a202842a9873b0cd20c2c3358ab38c4a0ef2381c37d0e052abe2bb8a9b89da145a2c4c57d153507ee0fc8aaf03f5001600286230b110d0626b834095631a141574aaf808204f219dc7370d060c34187873b0e7211a415d82e905c6150c0478407015602d414082ff06fe0cec5554aad85121932555c36701f52aa63168610954f19ac2fb4179825605e2324c4ed0aee12f42898649099d1c0e1938702954b0c941b980cf09620ce213ac32704e92a8e1d884690a850b161d585430e6211a41624aa189de10dc2894a9f8762150a54dc1a51536145a381c4c90e052a764ea82cf12050d0619383af06812a5607483b7022a040407e809915292a6e23384610cad2a662be85cc952f0ec42a44a9581a6236a2ddc5df0b75084628582110cbd2a4e46f850a83ff036c0ff4a9185760eaa0ffc32706fe07fc342834284231984328420f841e0da410842378a4612bc11b853a951f03b4546c37f01f9238e19284ad067123860398a8491bf10cc32848db80de01ac01045c9845e172446bc6610ba5171e33585c68c2b19ac30a834e91ab13cc27b83e08bf7190c2fd48c188d20c7c17448bd864a12b429d810d067122c60d181028683036c1a048ab86360c0a44dc4f10a2d226621d83e10e63118429785428e5b0ffc09d4703875e0d02363c0d300411b161d485468b9719542e5465789de13ac1f0464d89020bf2325c5330a620f82324c32b0a6212a2323c0a105fd191619383ad06810cf6193834084eb09d419e4641864e0cf2315c62d0c55166606181ae899f10ec2cc44c78982133c1f044bd8af613b41da84bd098e14ac2b1863b88f211f41f04639870a03f22c5c3850b1518c61db80e901fa040406c80d500d60084306c10901320452305c381087e146a2f2c6250b9f19ac33445cd876211a42a445bf8cc2197a2dec6630b660ce22dcc60d0a76195433142a3854616de30586610bd5167e1c2859e8b67195430645ab8cc219b22cfc0e901f9166627683b5086e0f8429984790ac5162e07680fc889b0c9c266844d07c1161e25e84c707c11616330859e8b0718ac31686568b0303b427c82128a9b13b4268854586fa145a2a0c109022d14de03185b30cb2163a211c42508460daa28ec4f90ac9)) (q (ReplayFast.packedGroup 6 0x143a2a0cad90a82193a579c4510d052bc600c80e095df101409d4aed80760382007c00d001e2352575c08902252ba602180208ca713943294ae78082011419f44d38a92134c2a34ae586f618c2571c36701e60bfc570c2c300412b7e1bd82b2951300ec01f833e81332b6404c44d38a561834269409981322b6408d811901e62a2229dc5230a7517ae21885dd0b6113fe1378285066a2a0c2f985f10bda189c14f84ff07790db6142836d053e17ac2f88add82162a0a56dc3a505c5027e148809f05fd2b6608380ef022d031e08380c695af10c4031858d8b2618d219dc58d067612f217ac30b05720bd22cbc46f0ac50c1e1b98307067108462ba821082ef05dc2cb453d88b614f2108c4af04212b560208ad3881204fa568c04302dd2b3e27489db93b60ef2566c0a1022909961db83b504c92b2e13783368a17142c2c1c583077908461088236959313540d249db93b61892563c4370505038e1d8846905c5037e071800b01bd2b1629084448aa7149412b85529587132c56181a486270c4c1804ac3892a0a0a560c03902dd2afe13683aa9577120417e4ab98c96158a55bc33d0c82150c06c8aad880609fa051c109014604522fac29306d50cd654185f506692aae1e984da8ccf17643334aa98436142a550c36505652a4e14482fc951703b40804a7f8b7a135a16ac38905a929ee03980f88c1b119c30649cb8572185a25ac3570969237e01f827c917b0e9c17448bb880e0a02455c2850c5913861b7830f04de1382451c09f00412266140840305d1197e2be865e911f10b42f447438aee14ac3a0c4ed0ac51cfe1aa8aaa8817102c0b7473d86d2040239dc0e902011ce6185862c8e6f096c08b42a384de0a8c19b466b95260ce2330c03f04fd13d61b2851a895300e401982e6835b13d40d684a88aa30e242a8465b84f20ab232cc66d0b7e190a32ac52509ca15cc2a9460f95422afc2a340f7807209f2078c0f701e110d621a83348beb17d430744e1866e10cc31383bc86db09bc1b6833689bb1394290855287970aec17e43c589c20f2c26e40c781de031a002c0050789194e29285528c87148c11e853a8c7f0114205813e8c6f1204317c52b0ac5134e26985628c5b0ae4178462385760bfa2efc03500720cfa078c0f10041170e21b8898889b12fc22644d786fe170a260c3850981133e55d84d683bb15ec26741db83b607721f6c317155909c61d988aa844b04a41f641238256048a0d4c12b07d905ce0958224828f04a40b94125824a06a2090c121028d099e133827084e7099c1394339864a0ce219ac325066904d608f81348bb3177c2ec45c58bbe171230dc62d0c35186631686188b4718b42d145e18cb617822d4c65b0b5117d632185f4869f19541a746218caa194a2e0c6550b8117c633085f08c2f19ac30b45d18cd617422eec5dd0c6d179e2ee85e68c0f188c30345938c46164a126c6590499187e32c863e878b18bc1e2438d8c420e3230ec61d0719186e30f838c8c2f186c1c6434f8c2e0d3a30cc619069d0526090814884eb0dec1d682748e6b03a408b4733870a191a2a0c3b70a811666096859887c704ac1f14137825204da397c12b111d1cae09688ba8dcf04ac54546c9825629fa09fc127027d09ee134827a850309a414044a9865612a2063c32d018d04ee093813a827b049c09e4155825205520b8c12b02e105460948150829f04a40a7414d8252053219fc327067d0d0e193834284fb09a413e427f84d209fa17fc3b305fd0a4e13582928d0704ac0b94175825605d2180c3b306010bf61d982fc86070ecc181430587660c122b5c3b50ad5158e1da85628acf0ed42b346818092228a0d9c12d036506be09681ae836304b40d8466981da29ea08dc3b7023504561db8114822f0edc08b4565876a15922b4c3b50ad10cbe095832e888f04a422340838256020a332c0e701f5197e28b8283154213ac44c464d870210fc28c411d876e0472318c28906320aca308c5bd004104661db811889a7134c261863a8c1b118446a441b883611022f2c36901f907fe1d9828906d507760ea81dd132d01ae0ff806b06fa1a0434186c90c621b9a2e1c0fd0202035446d45bd876e1832222c4b3088901ae03586c90dce16de03980e9150901ae0ff806b070a1b22035c06b0e79111619282410b79077e554866480d71b2439b81ff00d61d0438081df06e20c9434086830dce1cac39a823d0a461114276857b098216dc39785bd8a76033c2de450d828a2762222c7350d021a0c3a189cb156e1cec1868475077a17942aa41df8e821a04341856d0ae21d0c27684c10e5e077c373821901d2145c39980fd088a096c2c041df8d061a042b687410ae21d0c260872f019e13b42db8241064a0dc419c86110c5a170c0ef850d0852191c39a81a30e65130627685170a361304267450d8e820eec1258735047a14322dbc4ab0a2d14361b8832514560c7c18d87390e7609bc142833506db16dc14f430791be14320ffc1ff0d91026604c809d004107fe334873f00d607fc1aa836d06fe0e0c39e87370e8212b419285750e6a0ed4082823d0a4614ec32f865d0cc219ac313861b077a0e34183830d056e193439d465186ce0aca0ffc70100d61d0439f866915821cf437380e904961cd411e81ff0ca2087c07e80db0e5d19462ba837701d21cd4291853b0cbe) (ReplayFast.packedGroup 6 0x19161be8644969310ec1414abf87ce0012548c6cf04361b424a7c319129d10e621e843907c128de1948abe922b04b448a49ed861a1d3a189c2bb06250ece1d98a908c6728d451b818313d917862f08632851f0a3c13848c1876223025a0cb410cd9143e216821f0a1d2d1e11c806a968b039c06980fa968714ac2bc85cc956b14ac2bc8aa3156a158a267c52b099d13ce27985649683235c1184b3f880605ba59ec6bd043e1b3a39ec3570e7911960d684650a95011e1c180d9008d2a8e2bc852b154528ee10f8a3a85430a1418482a096771da4384888f0ec52ce6257892c95cf11bc22a4623862a188a1a3c21f068d2a26187879c911f0de444748ab804e04d244cc89905c9177e06b80f88a170c7c17342798c36175a023c2790bbe2a24573804688ab0c244554347885a0d1a19fc3770a150cf619f845506792cde201827a899f15e42674b358a5615e412e856480cf0a2418c80669557135426283e0950328f416889228ccf13e42b1462d8a46199a30bc31915010d2615c8aa70c2e0d2431641d7878e2aaa0e3ca3303ae266a0e1c1c3132e285c0e389709663108c0aa466b86e619aa247c305091e0bfa205c045081518761a7861c963f262c13d48e3829a053c02b842289b70dcc47143d987920f6426d455789f215a21a9c35307550d1615c830b08ea0d142ab48a386160ef204dc09b11452c3618d830095ab05b44fe466795aa08ec0b6866695c3095c4ed4ad58a462b52333c66704612b5611d853c9577293c507818314ed2aa62728552929f0a24161492d89ce2aa221ac30f04de10d41de4915824e07da43ec16d0461165e271859690eb21d425784ad0edd21d63b984b10f71219e4ad894902f6253a415c26b06520daa332c37f01aa1992408c35106be03f22f2c3570bc914460968129042914261ae832b036a0852034c073102220aa033c2b3055a0ff40b7400180ce000403443478a120d1c288486581d601b407d44c1874e0452151c371054507562bd84c0834f06fc0d341cd83aa0732422c3b51089218e01b85e28e6f03d439b43ed876a0fb22b3c1f515a90a46181830105222b82279c4f709e6192c31d856685e30c3414282f090b703a408085bd11b5214e15c8b04909f1ac42ba86ac908b0ca4135838509da0daa41fc4cb034920461ea83cd105e11022dcc36f095a15d42dc83388c830c7440843dd84d20f741e6837f067e190406d84da906b0ea42a4482f86422042415c26904d60e0c158481f925a2452071c31f01c5206e097864f031223fa2d2c5a502251bae27c86ea81c709a413680e2902309a4135807307060ab2407c31b0fd91fe635685730d691fb6136826b15751f861c2832904d613c4375c0ed06d5112e2658385155d0e3e34e826f0d490b0e04d82c305fd0e2e2bd8740845b0dbc1de422b845a0e2c115407f80fe1b221b1c28105c5091601f840304890986586836304c2213c3fc80ab021e1f821b1c06b08960d8c375838f032e1fb2375c36300d6112c244882b0dd61fb6130882e8dd7063c37581831036218c40446eb8912207c431880e871f20fc42d818102f6060c3f6881115ee21f21b1c06b08960e3c43283630dd60bbc24b849f10ea20d40c1885286c70d8c130886686c70d8c1a988450a2e132c58f8754908b0ed43afc7570ebb15cc3a9438f87360d8c1c78353091212442468549108a146c3af875c90cb09844324b21883a0ffc09e800702a1218e1d983b50842054424180071661112e59782610895216623a87b0889701ac58686830fc2213c225818d10c520ee0b8868300122cc23f5c07f02e11f7e1e486828fa72c843ef87d303121faa415c83b105605fc42c483b82f6062441d4881801a0242422c861108a060c4404af7807a2bda599c07d02ea00f4598c3c902792cbe03e8170965b0ffc1104b2b811213fe1bc84fe96530ffc593c03702792c86590818b030e2162592c5af0b26017a590c809031a203a587c6f904de1bca586c3b5076e2c845868b0e8ec310840a7475d876a1d842b9875c9647014c0a64b21876e1bc23afc3b50ae215d43af4b1f876a2c762b88756963701440a84b1980a2053258bc051162b10740a84b138096017a588c3750f392c3e1db86e8961b095c37f4b0b80a21c7e21081508e3b103c2184261876a0edc13046eb87660edc37545b58e3e0c2c38e44c78a36145c21b84c68243048421885dd0b692c26210813684170e1428d41cd839a07444d3420984160d3410445eb881e0fac2f58133805604ca4b7c5e70b29070e0e1896f03ae26420e1c1c3038225a2583c4750aa92c16142830d05e52c0e25281b296030df41d784c90c8113762b784dc85530aa41fe803905012bfe1ba830d077919c61ba83bc84eb1b5413a86d6868b19bc33885fb0c560bc41a283bc95fb0dfc03780d901f5069e25181a695f700e41fe82a904fd273610e814513992be61d783b102dd262e2018407034913fe18784fe88a31144175492d925a267c0be8922925b06040bd88fa922b27cc4888187130d193e48a864f121605fc47c464f830a193a48ac927134605f44fb48ff91fe06040c3898a91ff24540bd88fe923f0614524490d923e24345008181125924360c1818d1219247e51c89ef030a247a57bc40502792bd648c850712552b66495817d13f904ee204813a8c9f062c4c145838b06))) (q (q (ReplayFast.packedGroup 6 0x56401381d1164a2d220e9c2670c060c420e7c2cb08bd0736168886883970b3c43641c989f615cc33741c7838e24cc53682cf14e1071e0e38a77059a24fa0e3c2cb05a224ea0e2c1c7039607344b581d312ed06e60e281c9037107160e281d88397071c0e681cb039e25b2302ca7d04b9098e27884ed04c5117e356829908be18145b2480f853623723fcc57916e91fb6014896e8e57038c55a46eb804a2c4a1a2c57d06891ad62998b848d6313e44c946ad87de2d9a11bc575046d03ae10d80ea82ab0cb40aa42c185822a4a31bc5790c6d1a863f680168a1f203c00b4509826e0f441f14465876211921bcc37f156d09961bc850e82ab0d7c284414184ca055402b814089bf2e0c26f467d81d22bf404c4177807e09141708adf1559022e04581770265022e01582cf011503160f380c50e5514763f5851c8c9f0d7c1d5451d82321106084817087ab1bf437c84ad0df5005e00b8694879b13941bb85250ae62b821c7c16d13e501a6194826b06fe1baa00bc38f0d42005c1e6830d00d10f3635686b509ca14943fc837713b6095c3444017871e1a8433c801700d31a640348674802f19f4356830d002e1ac442786710c4e18a42df8621046e223c34686910cea2a3c32184ad0d49005e1e683d5052a110433e86ad085a005c4ca869102aa2734344411d84b6147407a811c886b0dbc21a438f871e19d2320c81b0c9d07660dc864103b20722320c1b9039e07221c7c6a1105e09a432086b116021a941928105071e2a9c2e78a7f0ada038c34e89cb08aa147c292846f0e821ad253fc679070a2a140748691097a2b221c7c30d0bde182407186a50d3a0e3c56e8a368c832a3434e86410d320dd41868a7e951b2a341ba882f905e1a62546c30b14ff148c1c28679150a03a43488ac904aa29fa422c0e910890d0e268837f068516e606785b88a4314841b7857108892a1627883b701ea20aa41ac3a107360daa398c397106919be5a585750f8107be02081ef0bc5196614e80008ca32a141c186508adf010409e42a1850a09bc15c8731054113762b784dd095a1962307c0db15190d161a2826916010d161be860e84b309641a245f7822a0e9c2fb45fb8cde17ec22a4597898a165a1a1c0db0685191606d8644971703a412f81169713096c2ab4b8796fe03dc07c4b5b82822d6a574c08f16d113be27784370a3507c60f8813a80db01cc470806d01f2039c57449638052258a5c2c47908ad2e0e1be851a9703076c454421189da08441054761876a1d8447183a10e812dfe021827c8c1f2c0426483af1316183a2e4c5c9041113de0a7876109ee18ba269caef0276069225fc3af0a56134a0dfc4bf0c7504960df8124960b0ff43304ab3809600a41f7829900c22d9a2f0c5dd08610486026841102c20522027c15b0822013c09043bf8bc20efa324c3850c910e262b98377061a0e245828aa715650e261bb84e50712276a5bec4e50aa11ce62dd85fe8b2f14b40d6453d848614f22a8caff08ea189455385cf0aa20bc21a7c7390b2e0d3a5bdc25710f91916268864492e30e1454a40b181d216f405888da84ef0e9c1cb831d04ee023c172455984ae11d4292855887030e04159496387d225c24b0c9f513a6063c4ac489792c6225c14d8960916b280c14d88b4935b0a6c4d64b5184221282335ca5f13fa06444ec44b1896219aa28bc4f1070a1ccc28b83fb16a12b2642286b494ab0cac0da45e781d20452030c5e70b2a0182375c3b50dd522ae43a87bd0f6e12cc3b843f587ea22aa4c9c45315e6158a26dc0ab0229077e256864303be136a4c8ca351352055c4ec4969891a0842280c9690a0e140452a496994c2140c52b41db82c605744be41c792d2076c0e341d983b226420e2c1c5037107260e481bf03a6264a0e4c9970392285a233c46715912a4e23d8a9282670fc40c5813296f3162c334803501c12dde216830d0b0521f6082823910f92dd630684890c5d08ee291823b10f908be291823d020a08ba2c4c3850b112dce1d4873683fb12ac0fe4b7180b20542108c1dd0a620e2a075c4e7042101b6075806d15092dbe52e89a902fe27f25b6c08912550fe61fc828296d70c2c1de89cb0c492da61fe828096cf0b2c14c826696cb0bbc18848ff8eaa15d43a948f58216043447c464f8c9e23fc0c6818311e90496251812496c70fac09a4b4982ae04d208ec3a902392ae624088d515712b3e02182e494ff15c456745df8132236c2ef40b1816228ce0838114837b03ac04e811481a302f419984a301a206f425c4a19919a0a6c52245a58b4a184a2c1c3770b0525be1f4829b000225bc133413f806e0ffc09f49a7865a0c9c070499b81d229fa252c4a50361265629585790a3907060128062837306e44ca8a25039628620dcc1b9134e06ec51941b9837207044cd4a21945e081451044eb89de13ac1f0858716912d86240874296bf1b24008815096bb0e1428b4b5b884617d2229c4530d0525ce1b3811492e30a6c133496992e225cc0ec8968952b2a54083885a84230ddc1084b598d1e2d5e07684f10a212d563dc85710f752b2e3d085710f450ce61b78338946f0dc4565486587062192162ca3705892ade1d78ab68b8715f42e14ae381de2b8a5a9c2bd08ad2d4625284de89eb0d5427a41b3865a0cac0d94b4f8af62a6a5a6c5710dbd2d2e3df85710f79) (ReplayFast.packedGroup 6 0xeec50f831f06361b3436b86d904a60ae413c88b080ab015436781a700aa14c41d481170361069e02a852b0492040c0e4823d075203540d18a1704361b7206cc0cf0db5035635b87370da101560ec83950a5614c40d380d901aa03241bf83dd0396092408181c900aa1bec257823d046e198c2e086e5043e07860f0813100d5015611e853307520e941d08395076a03a439b8735022a156c2b0855f0bfa05041f1805503e21aa430841f18aea03ac335874683b3072c29582490206072411e85310752147c45583c503e21cdc39a81b10ab62894530857503b107c637d85b90df1072e295877103e222ac1e2852b0492040c0e4823d07521bb439a8575039507c6345868d0a6214ac1d48395034e035406c86ed01d206f430841d98ee2068c3c041c98206076429582490eca1e4c12083a90aea1b4c37881c90e6e086c3bb41d982061d9412086950d2614ac1248531075215ec0ee86d30de207641c2873301d20eec38687610eee1d2408a814503df02cc4e841d98a560ea41d083b504921bc43698737037a03a439a83850eee1c34598855b13b205143a441d189da14c429583b50362145c0f88210822f1cdc35b41038406081c07483a9022e07442958795046a0924101820701d207bc29885330a3e0e841da8b8903621e0c0d18a2303b209442af81030eaa04d42ea89c70b960504104838504361ef2103c52b0df9080e29586de83e30ea41ca837d0a8a146c20c844c83df15840ecc52b07521b7c39a86fc83a314ac3b94141884605020e6c4090c95072e2ad8a6083930ea439a855b146906ee0a289c8824b04944e941b591b603ea0d9c2f90525069e1bf833c82ab0ea439a41498a620e14076858105f603f20a1c197046104e60c7819713ad045e2ad8116826b06640c8895107c62782092c16712f9047e1968a5480cb01940e688728183030443c40dd900221fc199886c818321fc281884c80f70c9c1ad8351167e2cdc01c82b280cb0b340e540038006201403285670ff607c412780c080cb019442080dd0006201402088410f8a0d6c1ae83510d0a04f4418882507fe20dc28c82b10a0605a403d40dd904a01943fd835f06a203fc03287c500062014193868510620ccc361815d02d2205c590883680cb2094001880507420d741c8835100ca159c4208b27165207bc1e38405106e1464414854b1072140c29c872702be2c6c40b40c18fae044441440658ff620940018805006e0c9c1ae8351164e2ca43428409106e20c442085190666140c392815f00ca205a042c3eb02b61044218400380062092032c329065a04a4028802107460e7c05a80af010900c60e48b4a8007000c41e8065105212241a9806a8007030408f8003093620da001c0030f8a058c060811f081e00c2001c0c1023e019400188171636107441b816501b9047e2378003102e0e841ae83511086158c08f8b1b083a20dc28d81650a0e1ca208fc46f07420d742b187c502c61c6a060c0c1023e210a018c3eb00621f140138b630b621774218829d093e20ca08fc49b106e059403280dd9052125c1a987008183000c40b80c101ba107458d87c502c61c1423a871281bb15b41ae8351106e146c28388590ea50306237839f06b60c1405982fc80cb0194060803b064e0cb406e835f06a202d408040c180ca0e8c1af8811017b136c35b406580621f5c01580c10f8a058c032883716c616bc2c988370f8a1bac3fa8659016620ca032c0c10f8a058c3eb802b00ca00c40018817088e1fd402580770dd6047c2c785910b5204d41fa83c1108209340f381f3104602f43fd40c18006205c02880c10006205c032805102520e8c1cf8329065a04940f98035004204e42238084827321041ae8351106e14642818716824b04943eb407b85361c82032c0651022000c40b807b0f8a014401886bb0183059458a883680f70194018835f06a201740b180ff0d75019619380df06be0d4419680e1006a0402018c32b036e07440dd87fb05f6208a001c143000606dc0aa81b28007055c19382170b5e164c00183f707e20fac4188839106e091415487d70f8a00ac02f400380061f5c10b8065106200c42d7859302ae02d43e2804d016e018c14c88328007055c10382170b4e01ec11185af00ca20c401881d90b5a04e408783c31052000c42080c1024b042c3fd40c1806a07cc4d34003905209440a1832306ba0d7c08587fb036a08544118205024a128c0d380bf000603040a48413082e09cc20a883d066218642eb82310a46113c101884284e709cc16484b9096e148c27e85050c3906d6195832d03ca06d20ecc21700ca20c401885af0b26055c02f87c480cb16bc2c986030fae07642d885dd02ae0c9c032827d0f8a0aa41538837117610444208503085d09f6015815700bf013402f40658c061f5c015815700ca076601c80430f8a1fec02681d880cb16c42ee85af0b260e7c193839100ca20dc2088431052a226413e4065864e0aa45b487c5052a0192301c5b10bba16bc2c98157064e00fc301883705522da43e28295004e019602680648c070c9c01f8411086210bc14a85031176210210bc2171692009c01587c5016a1f5a10bc3f107d620e424a8836836706dc0dd81b31045081e416820706ba0d7c0a1821707460d7c08b86ee88bf0d4c406818310090d4e0c4817b10710c461a8835283b3)) (q (ReplayFast.packedGroup 6 0x28bc5148a2b1566254a009c01301ce17d20d6c57b050610dc21d81dd0c9606b2176c49313850af61d18114850f02e417342598142188a052c29d04e5028e05180a5004108ee04e805a80cf0e0c0398066842313a412c41c580e6194207fcaf308a61d02071c85f06d503561db8b570fc225c2062c0d50db61be43c887a7168e01ac06280e301cb096c27c833081c71ee4291810516aa1eec3a883dd0476235c3368555160e11bc17d87ae818b03a41db8105132a03943dd8751018a07ac27287b6818b0f8c07183b1070a2d5c278857d0189039635286a30ada0f045aa838509e20f8c1d880c5842213bc5ae852f057a1734062821501fe004c0a84005870e14a400280e5050e185206ac7910df21b6c3d381050efe0fd41f780d5049603a43dc806b0a461d44129823b02da0ff42eb85d90f7618ac0e287b706ee0ef40f789fd13de209c2ae838d05f627e417687ae838b1a94351838503aa15ec3a887610e2a092428640d596aa071435286a30f721d4438a81d50a4603543b743f58efe04145a383f700d61a8c3a883fd0f7615e41fa8b4287fb13a40f543f78ada01ac5a386a30efe03a41dd831f0ea207bc129816d13fe27cc12f83f58786091a172c395074a0b921f1c4f10762038c2be83e287e308e456a43ef847a1ee21f1c5d30b2e132c1ac8511038d0f7612b87ba87872a8c26284d50a560ed4071846907621cac279863b06ba235430282bd16a611041d543c18f7615cc3db439f89962a8a1a9c25310f90cf602a838a86631cd41d480fa81ff0e1427780fe860b0ec4265865e851f0ffc204851883a311a41d8831f11822ba417140ff82a22c6c00380e101fd072e1828016838f15f42e18282838b1ee42ba87b6838701cc0e5411983a21afa047c08f023226840c688fc823306240c58924811f24f44da818714a100f623f828e806f056c4e440358eca08f43b94033867a091c050823706360bec240847f08f604640068489091a12443648035006e00cc1958587034900de431803d017500ce01980bb0c8200e425481c70d9500ce019808f007e0abc0358abb0daa0c3c36b4035806a00dc019808f007a00fc157806b038618cc55d8b3d0f3e0c3c3d441c380620cc439881c301ea045201bc0bb006e00ee320806a806b00ec01a80ba823302840e28367042e0e9c07a82fb0902097c08c41c58636028411b81c505f6120408a83a7042e0d941a9811a867b028411b831b01d20bec08a811b074e085c19e81c5074e085c1b2848106a7144412f433d80de2bf405d8aed0e7d0cc63ba85730ee10cae5a686e0865315c438d4323813e0aec13c42fd89020bee050831b060209c41d38972838b02840108ae30982027a0e1c1c51606070c17ccb3d0db90b2638b85730e350a9e3cb85730f2509f6273858284f70a6c1394279800e00440484273809a104456b423784da08da133c26b04da0bf400b407f84d609b400b831b05fa01fc04182fe849b0ebc29684c30a8d08de1358217002d006e00d88808447132c563400b8032002c048421786360bfa00ec00d003a0382108c38509de161c2758b5c8417004c00380e0840f033c2d28aa484070414272857303d508060508b0c83e304140f541ef82e21fac040811483d714940b682571682154a08fc00915e1031608f80c483b30e1444d40c5818a0eaa0e8c6c104de1b0a0e5c3830c6107261d38397011e0c5405082e5007202ea0d3cb5b0429022e0c5808a82eb1ba437782530de105561c285aa829307ac569414187de00b413340fb8ad612442b2406582fa0604403404186d60e4405980ab015e0e7c0a082ad05ca010403287e50f861fa43f182cb01f501961b58141015e02cc156804101560e7c1c882e500ca01ac1dd80b310e606143f5800280cb01940a4849b02aa21a43e4887105361e620aac1550f8e21ac14e879882ab03ec3e582970f310526032886f0f9a21dc07dc2990f31010605580b3073e0e4417280af092e1224397849500060524202813d008203ec0aa8175077621bc3e682cd05321b8a0bac10b0ffd05260a481558fca0eec3f84149829201ac0be83bb1015052643788130f9a21dc441887b02fa0a640b385ea82830dac1c880b301560e7c4158835028223041748497091212542b1851b049600c442f810f0fe1050634280ab016601ac0a4807b0fd6000c0a0818502fa20320a4c39f06560c9c246849507fa1fac13d816f08ae003421c41418fd21f4409ac17f00d5045e1d882e882070df41b540d58432068c12981450b91015608181c90a6214ac12480d5022e04d402a82010362156c11e81a3143a094c1d487350dd1015602a81350ab603540a483a90e6a1bba09ac05501aa04d42768b5902ea1a4429881a6826b045c02a80d5070a13b429582490206072411e85310a660e841da8201034606c40e5884501d205542b08a230282271c09a86870421072e06a80550a6213b433b8679034f07741054175876a1f840ba4125824a22a20bac1d1042215842c0411780aa03541c2852b0492040c0e4823d0a660ea41d083b50dda03a439b8735037a16f408a87630ab615840ba870916621d143358145077607ba06ac1170752035208bc1c90d9e14c410081b10a56092408181170ab6068c11e8a1d04a61b3208bc531040206c408181c9047a14ac12486cf0346211c082851f144e) (q (ReplayFast.packedGroup 6 0x2ca408b411f801e264208bc4c714ad01fe0ae8a2e80930e540f1400f801e20ec08b8049001e01fc07f84f280ff045c024800f0256063c03f86b100d614b408f88ff028a1e0c2ba8780823f25a429941178092063c19481170d0a109a08bc0490652003c0c78427085e020c035811705d20eb408f842f09420aa40ab41178a5a13ac08b8089091a161a08fc48d0a6503461cb88bc8093003c41d818f009203445a187110e0a01ac296808902722d0c388852b0a920ebc1c984f512462c7c18583ed0e25034602481a5001e063c16484cb09921c2438a80cf01061c1403588c10a5a113c38882b5023e022427a86c9016614a2024c00f0256063c03f808300d62304296842f00921ac420980d10e9a05143bd40d189ea03444c58ac0809310bc04188c100d6069402484cb09920b3c0ac442f893a02e409242cf8a5a1234364808f023e056c47a844e82b314b408b874d0a5e02bc0ab40498a5a16340448587093a012209cc493016614ba08bc11709410126024858d022f13d457d80d18a0a2a74068815913460b3c47c40d191920b3c44340498b9a0e9408b400f831e00ec09386850a16003c2a980490e0a13cc068849309ea1c42024c18f0076003c2a98127034a134c20484c5085e169c382400f831e00ec342850b00d6137c093800f084e143c2d4896904f60fa423580d10926012459384090505034606880b3027111ae3aa874d08b611aa2d4c50b11fe169c24984f50f5615d43d445a7827202cc2d244278a1601ac275808909ea240c24e80b9084d003e035818f0076049c0d284d3081213142658b27027a169c2d4852b085e152431783930d6a003a2d4c75f02da0a9a2d3c9bf13ca0574457458d8f5a15cc3d4455386520b24261c1a50996134a0c7cb2f0aa62cb4055858d13b227f452b895f031e02d446684c30e0916362a9824f034a02ac59680b7016a0a0c47f84f30b1a25822a9c553026b29744fe81351351154e05b855300d516961dd81da8b2310845af458b93ca28bc0bf89968a0b141446241db93a227cc0c88a4a82af055c5c089c882af055c0ac81db132d055e44f8157117d154e1dd856a839b049c0e645338a66154c5168157134114164cf815913a112064d2817f13f109ee52889f5030a2492052c58f147e0a744614049809228f451f8921139e230c2a380a480930abc28283290902162c523804913a2248c1f4802504f5162e2c785b48a0b0abc28287990b1e162c523458f852e0a64463458d8776162e024816113a1161e47c815b1249029601280a48abb1574528432986521c622c0c89f119205fc45745538aa614ca2b5c513149115a62b489a1113e05a44cb45698ad2058c0b288c68ad328b40b388be8acf294c4fa819712b115964f7899d02fe28e22a9c15f02b6265a298c9291216065c4744517829e05341e38007027914162a384270a0a275227ac517149214c449344df948224840c289f0884f151c26f816114a20b4449241cd89da1d0414184f5084e0732092c553024915864ad88e903162512297c5290a5e062c52c819912b5157e22985628a5b14b44ea455d934205fc4fa45538aa6056c0b0889e8ab725140bf894c8aaf22bc46581971121154e4d088c702b2274a081c3270205151e51f88c302c2273a2a2c4ef076a155c2b4835711c514ce4e9897d02ca2722298c2cd148114be4d28199128914b6481818b12f914a6494819911d1147e524899f0316248a28bca81059e0b2c49041398272275c4df8197129504e628b81390322257228bc9f903322532289c9f302fe267a286c011001201d2282c2d1120513f6278860a89e71c642ba871689df0d741d0856289d71eac2b887ac89bf221c46482d111851356141874109da14c426f44d190ba214419987fc899b2c743aa44c782be28d2261c1691469013e0cc804e8983101459344bf82ba28d225cc4030cc112de50c8a5689632b644d4417d82fa24aa256cb0f0de9128e36d84ad0db911fe3c88793095a1e5223dc919132e062c517446b8112249a227c96b12ea062c477444d934a24a40be89f8857f0ba405d82bf11b501b603682ac8823095c2084445843e0c5a220c523088910de10d8316882f005c05082368357034c0d580c6870f1054398437389f20e1a1b6c373085a09bc184836c87e7143c4cd4317819e12c2068c57b07e500be01780d08523099c148408d811a105a111c57d0445073e01481ce811701dc045414185a20502160c317058110be23e84790902005c1f044238e8611e423e8b61002e161a036c26900d90fce1338b5081a30fcc068404f87d6013a20ec57d15851066074860e882f0c7c2ed41b581d216f40da44158ff2126435044138af212fa0e5c26b04da072a1a1ca3113ca065c4a9409b8136185a0dfc4ed0af60cf45a78413037d0b0e1c284d101b619141a180f90bca0b0a209c37d099a10ec28942c395f61462019c2c30065104623a85fb160d0806237820087fb2d5c3f084d685ff0bfc00b437186fa132455742a186e20c2415043f7946600ca1fac57d02a90fbe32b84c6871b0e141c640018b1a00021f1ca47133e056c4e840c381d20edc1c2885b0186041c56643dd842a069e1b5842316e1030e074838509e203542c58b790b6e0cb406181a6871b02bc39d438784b603ea198c4d508d62a7a0eec4f904b62dcc07d40e7917e) (ReplayFast.packedGroup 6 0xe9c10b87b506da0c343d6831f03a22822015c0e90b7a16dc1258995035601ac1a08233005615cc15383c10d521e7c0b68257020a078c08b80f90baa175c06480d70b66168c51b802102261ea404e8087076211a418f82be805716dc0d5806b0466020434987930f16078c42d84e50aa203e439e83550f1e035c050802b074e085a040c16d0a4a095c08281f1022e0d2c27285d711ae1e7c315861b0cda2bfc15b855504021ec202fc24b000e0d042db81db132a105c07485bd0356022c3ab86870e921d4c3a8875d0e96020442d852509ca03e402f83550192094427089db0e9a0c3412c874e8117001c074824b0896035412f838d02350206343868911b5001e35b81c7000e022c12586e10102092c03585790da61b340b686dd0da21b3435e84f7028a224c4de40818a560edc041815703de05c4040853f0c9d022e00381c70d6e092c03586e10d9a1b4c368857702ae1d0c0b684cf073e1b6436b84f70d7a0c2c0a282ec800f1adc0e3854f04be147420b806b01161b3433986d30da205b404c8007029a1af4101c1451381071e35b81c70496265437041c7838e1b4c03582330d9a080c36e41c784961adc07a84f10a22132c0f78597082e15f411181c705062af41c9839508760f842468456846319b42ac421384be084a112c31f01a1084e074854083ef106436941e5861a1ec20f1c0ed03c5017e076873d00be03e20f1c5bd082e236a0e5c6950395076e1b78b1083971a4c4b841c18d4625c20d6ca89018903fe2bd80fe831f042c270415795e607bc1b4855e82a7116c04483bd0c4e17c42df82d50a7904de2738436826b0c244e585ef150504ce3d687a90ca61e3208cc7b90f421ecc15087aa822f149411840a795221b72052c5250821028e12b86e881171b4c12a86d080bf0794109402b81ea14440518114801f017c015800f0e5e04cc035405f822e00ac2238053001e101409e8517161204dc00483d1084a02cc02f846d0796029c5c480310e660caa02fc0b315de2bdc09b806b0252105411181c10776248a02bc0a503b500ae08b8129001e017c57b80b7016a06b419784950912015c0ab826b0ace155c0b3802b059218342794057801e122408b805f016e02d40d68495065e2bdc09484fb011604e42a287410752112402b864706aa04d40bb846d058e15a43828567031e155a02bc14d04ba015c26d408b801e122402f80b5092a0cbc57b808b099a0ca4136826a8117003c244811700be02dc05a8495065e2bdc0948469068a0914157808b0e6615a43828119049d022e13c814c80bf045c094800f03c6072c24a849900d609ec02f81390116055c11284f28117151427783b50e8213b41ca83a50892022c10681350c1613542a6846d11322b3c0fb408b82a6053c58c814d11c60f1c1c0800706fa2264236405f83c609ec035800f092a045c02f8031099a0ca4045812302f21ccc2b484fd0a19017e007846103c609ec03584990d06017a13dc00f0932072c08b81290a2e1a1415481390cce0b9413d42a9801e045c114806b092a0aa4266808b06510aa6007811715de08a40358495083a055c04582c884f7101428b846d0892199a136c56702ce155a135c26b13490896112808b8ace0d0c0b481650aae022c226826b928a065c4c1418f831e093e5218955032e27c211bc30f06161e6a08bc11703c7122400741db948e231414d8a3c839b1acc2b886ae835b09ac13682fe822f003c0d481ad022e003c26081cd03c6125424c868506521334157854703b6163c56541e3801e045c0d6841d15dd073624a849904ce07320d6c00f093206b20e0c03108d202242c641ad8b4a055a0b1c6a90aea1aba032c00300ca1f720abc75f11fe1a1c20a41398c1a18ba09ac40107f104ce05580b300bd045e0078499092a0eec0ed83e30e09017e1dd881e801f003c08b8229001e045c2c8805e823b062c495405f80be003c4d4811d14ba04cc250806b031602dc495413394be111c58a849d12be0164527830305de1c4a08ec05f1352003c51a816302ca233458b8a56822f045c02f800f023a2c2c51a88cd091a124c52b8a4f02d20a74558870e823b045c02f89fd00be297408e81c11255047659681e2822f04d402fc00f00be045c007811d00bd045e08b8150823b0f440a34117802205c2073c169145d017e073800f00be00ec5908a510d0a047458584931192292414e8116823b01ac02f800f00761a1426f80e713ee2c845288a59094202e419080b31192256c14d81970e95039e007805f0076039c585806b0d0a2c8413d815709be0a6c08bc49309ea0b9c157879881cf003c02f803b00d61a14590827b0a16137c25080b9064202cc0ab829b01ce11ac3cc82d10a61039e035803b098604cc09c81690e2d022e59383c71635017e02f80ab0552124c0078b0b0842022c0948237029e05440038323022e1a1412782210bc60f24241811d035a039c28086fa8553022c0f1c0b70941022e0358b2d016e022a0e0c18500d5063e14d83bf12c505664f9891f124504ce099891882af221c0c288ae8273141c57a8133830a279208bc06b01170eec289405f816e0eec524402b89e618bc164400f831e003c52e89d91256045c01589a90e02061441d89fc805700ac09985af0b26017c46680af0172257c0458a4e823f01340e04117801e276425f88cd023e))))) (q (q (q (ReplayFast.packedGroup 6 0x64003803303d603a41db87710d1a1a2c3b18769070a1db43848aff0c4a173c25e877509da0cf42bd87610e8a01e40a2882106d5001e00c8077012e001c3cf87b709c21ea2003c007019a138435281c0819b1a7434d8970812f001400c80e903ca0e140808097019702bc08a409781d218e406b838502020c7c1cb83a7016a226203bc00503d6076c00c810501d2032431c86a70d561e7c3db8781064a033406581e50f520c3c1de843504de18943138629154e173c2f885ed097a1efc17e87530f620a1422a8b6b10a62a0c14f840f08e2149c03b8097157d07963cf801901d20c7c3a9806b168e07bc040816d0f7e27cc17e81e483d700640d7875301ca1efc0358b47010107762db8018837f1db409b877c8367189c31484330c422a9459d41b18752017a061c0e90b7a06ac20b80f90186236a05dc12d024e045a03cc0e90b7a107c03c8115020e236c0da8aed041606cc05d40fd814217da00fc1af070a03a439d80fd00de084c00f8269160203820d7c0e90b7a0edc05187e1013d03ae07c80d7082e03aa07fc3b716460af4471401381d20edc08380c7022a06c405083d3094e004a07dc243047e08e43b340ef821a043c47840eb952a0d5407485bd01f208ec36340a7825a0f3c09383df09b2045a00cc1dd03d603ec36881bf0dba03bc36980eb0dbe133c0f580fb0da206fc36e81370db61b4c07586df075e068c19380ff014e03bc02a83b70af2286c0d784a50032041c16241bf81de03fc339867503e60df40df41f383d603bc07f86db06de037c36d80d90da608d422086df0aee07c6084897881f703bc12d84f901fe015407d41eb81fe1b3a0f3c06b03c7042411f800e806b03dc0078035048208d43ca40ef81de077607f86cf0da608d40a6c109001d03be07f86d30dc2149401986d90d9a11d412b85550cda235c0a6806a80670c6c0ee836701de00ca0eec0a10b7a0fda0e8c7b9047a1e420dbc7bd0eaa2aa43e040ff80d6001407f800f04721b4a07fc1b700d60014369823901fe15e45a181d10dae2cbc5b640ff80d61b4c07f81b70dbe077436886cd020a148c1a982530bae1744316862b0cba190c25584a305fa09d457f86d883bb07740db40ff800a01ac0db857b01fe074636983f10d99072611c82a6838f11a42a583a5118106de03580050d9a1b4c3708239029a149412b800f11ae19b42aa8b0708de0bec36c419f872e1b120cec24304721e5209cc5790271055e0028588829b14945bd413587ca1c7208dc00508cd045e00281f88213001412340f7800a092206ac2e10971030e0028914817f001413040b3800a07ea056c00508c9028e07683fc813f2d5c0614013865a004a04ac16104e5022e082823903d5003e2b6800e80bf0aec18a809f0766042408381c9004100be076851080571d2c0b6878a800f1a6434b8970800b092c00286f10cee19e4035800706821be401586ff0896133c2bc86fb0dee0f0c37a8b2b0de601cc1c188e115160da459a402b849601ac374816d020a08cc05181170bae235c2d1866d0caa1bec1c283f50bca0c140648aeb0de900161258007068203a4045802b0b6e001406a806b005e1a4c3c587770f22139c02f84cf0af20f0c3c78b2b0f19017e12f8797054e046c2a880a10f1d00be1258007068203a4045802b0b6e001406a85bd03de01ac119816d017e02540178115072e0e9c08380ad016603dc351805f0d2d03de28788db049615e429580f90e7a07cc28a862f0a86121c05d40b38496133c287806b06821a7c3d7879b0f4a236c1378089170e03e428a890e815b092c2bc852b08d20f0c18f8331001a0d8a017c0070056092c1a080e9011616dc06a823300d6001405f809502da07bc05983bb01ee02b409a802f0d46017e595869a805f092c07481ef00d605b409a80ad0b6e03dc1a0805f01122cac017877e80bf092c07481ef00d605b409a82850af2143c3bd82530126092c54a83570c5e11bc02f4135849615e455183c3063e079c094868f13c6279c10289c2815b092c07481ef0b6e01ac0b680f70af21de434b815707860224017c2530126092c2bc850f020a16dc1a08535046606dc54a8b8706ae02b4317846f08fa11e417a8aab0bf217fc2c288d70b76044c115819f005e08144f540f7849615e4267806b06821a7c3d7879b07861e94044826f015a2dfc07b88df096a2444249862e815b243c0568a028167092c2bc84cf00d605b409a814d02ae0c340598a0e82af092c2bc869707861e620a6c0890616245c0568a0e826b092c2bc806b0d3e1ebc3cd83c30f4a0224137891711be281a04ac06b02da03a40f7825f012902fe2b98080812b03a408d878504a61c6c5918202800b035412581db00d608cc3c986a70d521aac3db87810f3e05b4082832504a6053429584cf0af20f0c3d887a9061a0a1415c808904de0b4c09a83350bde17cc29385d1154e17b42d9834f04560bc4179829f066e0d3405f8473012a0f9c0668004829b1e4c3c0825304be1efc08d84e9022e028446b82310f610356125806b0d0e1d4c3a8874b01aa133c2bc83c30e9e2cac3a640d58e8e1d2412f87570236095404980a107121d3a02fc19d0e720bda015c24b132a001c0d5808b01d207bc03583410b6e16f420b805f00561eec3cb86b30f7e1e8c0b681e310b603e41aa871b01ae10b4010809d037a) (ReplayFast.packedGroup 6 0x234a034c57d08d220fa01acb6f006a26ec0c1898e806b05ec0c48a14805f00d427c802e806b01a401a405f8212093201ac109082500ce019897b032e2502019c1990322250a00fc16111e500660c18942802f005c473818d1291005e0c4818711d9005604d80170632099a009c00f14ad0036144894f00d9001e00c8015001a004c003869307e60a9a00ac015001a001c0f38764802b0034002800f0ada004c00380190d260a9c3c987910aea16dc17e879507861e2c3c7878d021e13fa006c00d000e1e5c00a82fd0f1d005600f8007001a1e5c02a876500261e4c00c801506ee1a5434985b70f1619f457f825b0c521ddc3108b39125a1e54255857915460de200fc00703ee00560098007003e00cc00a89950f261e443bb81370ec900ce002801f0032001c00680130f261e5c5a187910f1a0bf42db878f0f16063c27f401f800e004c23f800d0f2e1e4c00c82fd0f1e16dc072878b0eee0c34273833f043a1c3200ac00d000e1e5a009c00d000e0064009838501d20edc3cb85bd0146072c07f877706e200d43b2870d0e921e5407b8241028a15ec4ec4013802a006400680070d261e5c2bb8012802b0064003838501d21a543ca80f7013e072c07f87770eca1c343a48241043206ea006c019000e153c00680150d26007a00ac00d0a9e073400a400d800e1a4c2a78019001a03a42de86930d2a135a00fc2a70396007a006c00d0066001c3c987910eca139418b821f0e1900ce00c8385001a005400380e90d2a1e443b281af019e2e2c3bb839707460ea408381b501c22bb401980fd00be1e2c270878c80670e9c3c780330f1609dc3c682110e9100ce27088c10f1900360068005002a001c00c80e90d2a1e442de85b70f1600cc0508115072e0e8c1d383a9020e017c46d878d086a138425580c9033e1cfc2474015882e00544cd8018802b00540188007082e1e5c0ee806f000e0064074847f0f221e2c0508435022a1e341cb83a3036101be00380338e921e4c3c58b7d0f1d005600a800d006900560068019082e00543e08775035e266c120871b0f0a1eec10c80cf09660ce430985c503c100ae1878670802b003400c8007002a105c3c881af04be19f200ac00706de1e545628764801b00641c284171529001e006800680270e142118a9a801b04245a3800e800f00642db8019002600cc006837f064e001c07483b7005600541eb868b0d2e1a7c1498aff06d618a4271862104ca19ea015c019002600cc00b899b0019004e00c8419001b00642db8013001a00cc0038377005601bc03b877f035a1e7406287af0ede1d440d1821b077a08d412986250b8e174455382090456064422a407780660ddc0df80770366228a03bc77b026e1daa037c05506e500ae006800700ee00cc003802b0f321e943d6874d061a0f32015c377046e0ef43138433154a1da43b68745014a1dd2009c019001a00cc00384fb01d20c7c0358109168e07bc0098b4310ea0f1452689fb005605b44f64013803203a40f78b47021201ac16380c5001a001c082801300f2081c043806e80f3001c27d874501021dd2037c3b108d2071c09d8640802713ec43a83c50afe2982006c00700320014009806f025a0f3c00681270d461a5c140808b00f2025c34d80c903fa10d203ccb4300f1022e27d80a680f30c7c3478b8b0d660e5c1d3825509ba0b8c23486ae80df00140038377003203a42de8105015a022c28782fd00de032406b80d301320084128809d037a024c03c81ad018a1ebc3a881d10f720ef4291862516d60d242e881430fed01e60ef8078812700142bc838680df006404582fd015a004c002800706ee030c11b83bd0c4a174406582fd0a1e03a42de805d00de236c0588099020e031c12881150342024c054822f023215e40778a4e81871dec388821d0f321dec38880c30f49022e009808b0031032e07c8018815b004c0028007003203a4163831f018a01ac5a381ef0116143c17e8b43015a03240ef87a10f661d54186838e815b006405680f88187139c5bb40ad81d216f446d81070195022e07485bd1716097c20b81070bbd004e00c80e901ca004c28886870d66138c045806a8027001c00c80e50186032403b81df01ae105c0d5800509f603a42de885b0132008446d835504a202740de80eb072e0e9c1d4814b042e004c03c8597157a152c25583390c1210cc2e78627026608dc11640798f5613843d04077835a1d441e687ba8027006407284170356030c06b80e90b7a008446d80eb029606f41d483a7072e032400384fb020a0b1c18f8899018a2d1c04381df022616742d085cf0b6606dc19c84ab0159001e00c85b7003203a42de8007083200cc00b80130d52135a009c019000e1064019801701d216f41db84d7002a0f5c5ac868b05260cec08184ed0d65001e0ed81eb000e01dc009879f0f6e1e040678441067613843de87bf0f5200760848b42802708d400c8033002e076c1c2801d00f2004c0d6877f0f3a03143d783bd067618943dd8aa715ce0cf2009c019070a00cc00b8441012e004c2cc80cd09c21de43d0833b0c921e8a066c77b0f560cec32487ac8027004c0da40978d2e138434d40798192033c00986a30369007600c83850066005c07483b7063e04242cf801d012e13b419e857b00f2038a04bc01d1716097c1cb83a7020e02645768ace80ef)) (q (ReplayFast.packedGroup 6 0xbe2013c10900d611a401a40038212000c0328181031d00960498b2f0069000608480010052011446480251482009c0288a4905322c54157802d0156249c1668798805b042401480270e3e29640a883d1004a01140288b15055e29444648a4114920a644ad803d05de00b43ac8927032e0bac4fb4027821201d40848045119200945208a49053200a4029895b00b206c424d8491055e296413882ef0f3500960848045119200a40008025009e294434280ab016e268c4ad8a49004e059c1f5804b053a018c2ca85dd0862103413c8150804b04240288025009e2942028c10900e900960848029004a256c34285090075009608480451192292414e8927004a00a40258685134600ec0b383eb0b22018c52c8595081e1782022c1090052014405a815107b60f1c5938147007500a6084800113aa00a4464804514822bec52880b5015e02e4342895b1492268c01d815b010606c42488a5906020bbc0cc8706808b04244ea8029119200040278a51016a02e44938a49059a04e43884029821201fc0848029008a013c528829d149201d624f80cc80530424014802714821a144d140458212013403185950bba013c52880bb010a02540788a4113460f9c0228a5b02922882027c10909360332000c109009e232407389a3063e2924066849109362964528840f053a059c1f580010861013e05a8109013a0c7c25480e7134603340688491093602bc52c8a5112b6179c08a80f301ea01d458c8295009e275204ec10901ce01ac4d180cd016a126c52886e502ca0272073c109058e06cc46486851482142c5968a5101ce1fb20d9c685013d06c608480cc835f122424b8562835704240d541ad821200d42288092821f04240878189031a1f42088c109037204420d5c3bb026500ce0198199032e06244e241018212040408341a395161ada0d0c0070d6d05ee00386ed02f61bea0acc357154104760ac811d031a060c488419f935a1a02036c06d11a2298c14d8a6680db01b4467829d14c901b614c806c824322cc0c2888881e3013429b8120801f03c40074191800e1bc20bdc21f0dc9057e00386e482970f5437a86f3086a1be208bc2ef03321d6a089c113022e060c0c4898c825b1604096818902f622e209fc35706ca0ab420d411f8392003a080c11f01ba0404096413b81fa0884082c13b020a27a40c68908820b0604082413b82962792097c16702b622b208fc18902f604bc0838167117104060b08100822f1204089409b8afe026a065c3850195044608b807681bb25fc4da8161114d030614d86350b26047a059c07d01210016342806b027e03740f481f506b60d4405982b109820d4409f80dd03ea07a4059835d0a3200140c881a1018206340c2885110ba212c42a800305a2140c114872302be2062060c13f01ba07d40f480b30222001442b80c1033e08a400140b387fe02ca060c13f01ba21340f48849103a08141ae835f042a07d41a88519018221e409d870a834304fc06e81f507420e44002854b022207a40c8835d06be1fbc3ee87d90fb61f8c3f4819f0a72000c11482150faa08143c3864d05961e243f28503093a1f9a0cfc18303021fa206ec35f01ba2a1c1a8835b07460e641ae8041022a1ada06ec0dd08122c9a06ec0dd02230d6c1a88b2d016a0ac206ec35106b60374158849d05590376260813f000a064403583a10722152c193811101ba067c3d340dd89a203740c687cf06661f8a0cfc32701121ee412187dc8223200c3f7811110b904fe1ad8351027e1cb4158413f86b60d4409f80b90555064618e835b06a20ab459482aa831f05ec3e8417f902620541d5417d801e29820b6c09d011e05940b488850ad206344534157853a0a64498414b945e061448c414391ca231c0c188b6827721340af881c827328bc0af89d4826f26c40c48a7280b70d7c1ad832d00b5034e06985648033219c2ad8189003104ce2b58133030606244c34133941605ec4d9412d913a060c45340198032219a073ca5101ce232208ec9370302282a08cc1191226063450841198306060449e409d813a11ea089ca1314b205ec4dc410f90ae1fa40c3880c820f028c2ae409d813a24740c38998820b060c48e41038106114c25d8170802f005c2b04101830625ea069c0d3030605ec4d540d3930a062450040bb8052034a059c0bb016503fe24b803a80b7016c01040fd8b1603f44c0818913d103f60bd8183133103e622f800310ae05fc40340f7800e1bea078c23f04721d92016c297005a0fa416681d281d71bf42b886fe81d3001c37a40e58dde04dc37d40e3892e1254399400d80e60e1418c800c81c3003c42f40d387d20a6c04a40cf800e1bf2066c00f14b901be0378138819701bc1f740c980de104a063c06f12d103160378156818701bc55c40b180de10e2056c06f01e102a603781d4814f01bc46a402180de008204bc09713fa245c0c3898e814b0a3c2b740a3814626d40bd8a10814706240c18988806f028c0b28036814725f40af89968117022c28f40a1948e063449a408b811606240c688fa813f02d4143409d8312063447b409b8062024a04cc3850a31025e04b817b02f9025e4d481811201024e04989a9120206344dd40938126047452e40938312061c49f408b9366061c49b4081800e19da03cc39515b501de00386ec80df001c33c406d852e) (ReplayFast.packedGroup 6 0x100c23180a7035d00460018225003a00442488685031e06b2008c00307520e2c00882db003a153c16386850266044c05581a502be03dc0ce814d00020094221849b020e10ac01e84770c3e1802008c003073a0e8c1cb8102800b073404b4003863e1a14002802b0006004408a80370912010c1da80310fe620540c3806480870b5c021822709de00c201bc18f0125004624d849701fe023c04188c102be059c0af80f7085a06cc04d80730d6e1cdc0ce8123006d000e002802b02020044001404182e6007a008c68501fe125c24d808f0d0600440b8401f811e049400f8189025d007e092808f01ba063400f888480230f440af801102a2067401b40038056040434280050006020c0af8041017e063c021c09305ba089c0bf80e1030e1fc2020c07701f604c40a680748007040400280030076025c113814d017e03ea015c685000a012423484970056063c04b402f81961ada015c00503520122002c2df007e0b6c1708005011a1a141cd83a10dce04cc015849b077600d2015c133016a04b40af802d020e0a740d9815900560d641c180bc805704a447180ad034d00861b381a6800b0084002835f05b20b7c18884db00550016193800508b100ae16f82e1011a0e641ad835d06be00fc07c8041016a04ac02d81a30245008616c82df075602fc03b863f02be04c411f80fc802b05340ad400d801a00540af400d8d6e03a4006838300e62a2c377815f00aa010c1908429087e03dc10e8021005600bc13e8575019d00ae190807307060eec18586f70512019c15680d7007e01ac0778089009d008635b807307062a2c3778b450cee0d0406d80cf10ca1cfc2ba807104fa0084185894f0ded0036006802b02bd003633b86b7001a031405480ea801b1adc16184ad0df22e1c07481b30cee138408680c5001a03c2015c6b701ee011c1a080cf0aea00aa023c1b301ee10b4074830f0df212b41b686f7008e1384085810d0636014c0318b0501a1011e25686f901ee03a40d9830f0ada05342ba85730636043406786ff0546051c08d863700ba04fc534402f8d6e0d0437c8677070601cc54586ef02be015401780f7043a139c0238573029a1bfc021810d08520c1c25580cd090a01ba023c07307062a2c377836f045a18a431085e90852010a017c73d02a9005635b80e90dda00bc006802f0ada15f42bc80f702f61bfc27284450df20ebc00a8583085210b402181b2802b19dc185830f0dee06cc0e18073008e122c332801480ab1adc24d804386420712006c6b701d215b4067800d01ee0ddc0af802b070601cc02186f70616054a021c49b0c6100ae07b86b701d206cc0a5802b0c52188444786ef151e1bb42578346801b19dc35b80a9008600340d94043819e03a42b681b8801b03a403986690ada001c33b86ff0dde003437b82110dd100be03b802f046a0642017c0c3058e01dc0a68007005e1bfc02a81b301be017c07b8b0109921c0c0218aad0199017e0a6802b0c521884272826502bd01560a682c701020e0c039832100960c2c37b82c103860a2421e80b114f60ab402f8ad0805f0534070807700aa00bc1c180c9018e0c8437c804b01ca0c2c07684f903fe1bda017c2c703660dd401586290c42037c017837906e21bbc255892d01ed037e06f86f8818701dc0678241029a020400381b70dfe031c07b8377095e05f41ec81d70376228c01586f70366030c1fd81c2837712bc31385bf0a761bc20dbc0070482053429086f9036e06e40d9832100960c2c1dc86f715ca057c21f8a3b01ed06e6187837502a7054c03541b7829a01cc0d9830f0172012a0dac2af036501c61bd80710cb5032604080c881e3053407841b3800e1bca054c0a9018d037e14a82c704de051c07840d981e2009c14c804a818f020406c857b09da031c28d40d9870a0df42bd807700d6037c06c823f029a07c20d8c49f0239069600c813305de044a0cbc197016e2cbc0d54197965e00d20c7c19d02990606482818d13b90426475818d12c9015e0848056820b0424082413b821204ea0bec10902f9004e0848012824b0424092416d821212c208ec1090239026e084809a82cf04240b640f9821203e20a1c109028504b6084812c802f042400b40978212025a089c1090225041e08481068267042409940d38212034a07fc10901fd05960848a9681c30424070415b821212da049c109012500de0848036829304242b440a182120282045c109011500d60848034811f042404740c9821203220a3c109163d00660848018827304243e9411f8212243208ac1090b9904060848a9881fb042440440f582122492079c109124103c60848a4481cf04244f840d1821228f2066c109034902760848956812b04245254085821224a203fc10914bd01d608489a880d304244d2403b821200ea032c10910c1018e0848a4680b304244e840538212248a028c10913e9013e084892a80970424527404582122762013c109119900960848024801f04240358469001e0b1c29a8027006a127c248849b0266044c083802900020f94221845d0c7a181c01ec109007602d4055812d00320a745b2402980d608e40c84027821201a45a1811e801f0424035800f0212009c035846901fe15f424f8133016a02ac248849b025a0c4c00c8113020e0a7417780290f3500b60848101024900a608480fd0ca2))) (q (q (ReplayFast.packedGroup 5 0x2222006c06b00260054003800c8027004c0af800700d6008c004814d1632011437481450ddd008e0ce806a802701ac0d080ed002613c407181d9070a18e40528197012604e40a681e3021e01dc0f683dc802706840af800700d603dc0148009016a01cc0d9800d085a000c00984950a1500562348003063e01e40b24005855e00140d94011800601aa004c0150012008c5968010804700540048011002a008c24d8196802302dc0084015802a008c016849f004d00b600a80230012004424d8027829a024a011c0090045005600480150047126424a8010802b002401180110926127c000802d004e0534017801501e2004c027804500fe030409a4023800200b4013800907fe04f4011849d09360534078804f01b201140a0804d00c100c6079818501cd00b601682290002009c01883ff020a00d40b4815e806b01440c280f48063009c01682290062057c09d81691642127c009403180122c84008402d80122c8424c8010804f009c004849b093e0042013c14d004d002600480030d0a0534016803f005602cc01a402d82be1a14004814d0126126c0a44021810a062c0344009806e126424b8003092a01ec0108009081600b2010c499092a125c018814d002601940258027053a06cc0ac837b00420aca01bc037093212540bb403781aa0a3414582a5092e0544018c15f005f0534009802702c20112016c14d02d9002659f800902f1005614a80150006166a015c15f016a127c24d80110d0a0522012c0730d6d00760f4820f02e9004615780570365003e0358685001e02dc05a8af7055e06cc02b8011003a0a6453781831666281200ec06b0d0a003c05a80b7055e06cc02b8af714e6060c5998a08802301ac00780b515ee2ccc0a1400f80d61a14498800f111a130404f80b9127a028416580e8801f00444898229001e241a008c0f500d61a140b581190982223400e8935055e004200ec06b01ea05ac24c81188023055c0d9400f923605740af400580ae047408c8297053a048446c40038d0a001424d800300220e741d18397016a0074081800e803b057c0ce8148800b00440028196802300141128002800b001400882e10806118c23484970d0a1a0c04b8031029a001c01780fa800b0044093812b001e0074170849700090076093812b001e04a40088003074e00ec16d81cd006a126c24880ab016a0c040d2802d0cfd00460018011024e04ac012803b05b6007424881ab03590076093812b007604a400e83a9071600ac24d80b5006700b40af402b822600ec01a814d11fe02ac0198018804b00440958127003a000c1d482e10912125c04b838b02c5004600183a90022) (ReplayFast.packedGroup 4 0x142400f815e8017002c0068491093e01ac24b80030d0a00ec0418301002e022c003800100420bbc37b400b801a125c001806b0d0a00ec24d87df0d0a04e401d810f0206057c0058af90339002e342803b00720102001c00d093e126c248849700d602ac01580110006009c055800d092201ac24b849b093e02d401580110d0a000c00d81b302b200fc07c800b02de0dec159836706c2069c019400b801a125c03584910936127c055802b00221a1405a800b078e101c019814f041a044200dc03f052a09fc1e482eb025a04cc14e80a2802302d404382af036600a400d8b330022003a014c0b5055e06cc04380291666003c45a8183004500a615781b3026e008c0c4819e8047203c535401b80360a7414b88a10312236200dc019031226bc4db88a5039e251a00cc8e5053229ba008c29d052e23640c188b280170034055806b016a021c24f849b0922125c003801100160abc0d98b2f0032003c00d86e9033606540c9829d1419006e15781b3112e0a7414b889480170034055849f0922125c0358685000600fc00540198032044c0cd86e88017002c00d8091052201f40d280190226066c3a7401180d602d4006849f0936125c011868501a60044013c03f0165008e03681b4802b22240c688d88027003c009888b017624ba009c157052e)) (q (ReplayFast.packedGroup 3 0x162007c011045201ac0058003001a127c24d8491092e001c0078181002602bc0848019031a005449c401994ea00560cc86e880270abc0d98013031a008c539400f8016003424f849b000e003c0d98025055d003e008822900d6020c001800d092e002c285849f0936124400a800f031a29e4537801913be0b340578301022e259a00ac06b0106000c00684970016142c24f8491000e0a7414b8015015e0c0400bc6f5052a08da008c06b0106000c00684970016142c24f849b0922001c0458011015e0c0435b8073046e1bd2008c08f0116002415781b3053a0a5c00a400b8006003424d849700d61a1401d800b015e) (q (ReplayFast.packedGroup 2 0x46459383c716361024431815f0d6e01cc0d9842d01ee026413185e5003a047a000c009000601ac00684970936127c00580050362142c0038001006a00c41658297036601cc35c4009800e1adc0068491093e01ac041800f001202bc18080110452000c24b800b0a16001c03981b30dd2005c04e80950332) (ReplayFast.packedGroup 0 0x1ac003800d092e126c24f80030016002407f80050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17587 : (runProg 6 (evenMask 217) (s17587,get4 s17587 0) p17587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 29] [40] 0 0 (by decide))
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
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h14 h16 h48 h72 h78 h86 h87 h88 h92 h93 h112 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u80 := (R u16 Z777 16)
  have u15 := (R u48 (R u16 (R u14 Z781 14) 16) 48)
  have u12 := (R u48 (R u16 (R u14 Z790 14) 16) 48)
  have u32 := (R u48 (R u16 (R u14 Z793 14) 16) 48)
  have u24 := (R u88 Z1201 88)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u48 (R u45 (R u14 Z2333 14) 45) 48)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s17587 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6218,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1360,Z7608,Z1360,Z1360⟩,(R u113 Z2553 113),Z3689⟩,⟨⟨(R u65 Z237 65),Z6700,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1781,(R u120 Z2821 120),(R (R (R Z4330 u32 32) u86 86) u96 96)⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z6945,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z2046,Z3065,(R (R (R (R Z5317 u32 32) u84 84) u86 86) u96 96)⟩,⟨⟨Z1103,(R Z7413 u92 92),Z1103,Z1103⟩,(R u107 Z2276 107),Z3317,(R (R Z5669 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6398,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1435 u32 32),Z7701,(R Z1435 u32 32),(R Z1435 u32 32)⟩,(R u113 Z2614 113),Z3741⟩,⟨⟨(R u72 Z335 72),Z6786,(R u72 Z335 72),(R u72 Z335 72)⟩,Z1859,(R u120 Z2887 120),(R (R Z4564 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7002,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u120 (R u72 Z2094 72) 120),(R u45 Z3108 45),(R Z5387 u84 84)⟩,⟨⟨Z1254,Z7456,Z1254,Z1254⟩,(R u109 Z2323 109),Z3454,(R (R Z5759 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6442,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u14 Z1538 14),Z7778,(R u14 Z1538 14),(R u14 Z1538 14)⟩,(R Z2678 u84 84),Z3823⟩,⟨⟨(R u1 Z423 1),(R Z6842 u92 92),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u109 Z1930 109),Z2976,(R (R Z4944 u12 12) u84 84)⟩,⟨⟨(R Z934 u86 86),Z7068,(R Z934 u86 86),(R Z934 u86 86)⟩,Z2204,Z3202,(R (R (R Z5471 u32 32) u86 86) u96 96)⟩,⟨⟨Z1312,Z7493,Z1312,Z1312⟩,(R u49 Z2493 49),Z3566,(R (R Z5788 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z6600,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),Z7796,(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,(R u120 Z2762 120),Z3875⟩,⟨⟨(R Z510 u78 78),Z6872,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1988,Z2998,(R (R (R Z5020 u12 12) u32 32) u96 96)⟩,⟨⟨Z999,Z7152,Z999,Z999⟩,(R u107 Z2235 107),Z3252,(R Z5586 u87 87)⟩,⟨⟨Z1333,Z7579,Z1333,Z1333⟩,(R u113 Z2521 113),Z3633,Z6072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6316,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1381,Z7618,Z1381,Z1381⟩,(R u113 Z2557 113),Z3707⟩,⟨⟨(R u14 Z267 14),Z6724,(R u14 Z267 14),(R u14 Z267 14)⟩,(R u107 Z1815 107),(R u120 (R u88 Z2870 88) 120),(R (R (R Z4384 u32 32) u87 87) u96 96)⟩,⟨⟨(R u109 Z659 109),(R Z6961 u92 92),(R u109 Z659 109),(R u109 Z659 109)⟩,Z2050,Z3074,(R (R (R Z5342 u32 32) u84 84) u96 96)⟩,⟨⟨Z1113,Z7418,Z1113,Z1113⟩,(R u45 Z2309 45),Z3325,Z5705⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6414,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1477,(R Z7734 u92 92),Z1477,Z1477⟩,Z2628,Z3760⟩,⟨⟨(R u72 Z380 72),Z6797,(R u72 Z380 72),(R u72 Z380 72)⟩,Z1879,Z2942,(R (R Z4578 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7006,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 (R u107 Z2139 107) 109),(R u45 Z3125 45),(R Z5416 u84 84)⟩,⟨⟨Z1278,Z7460,Z1278,Z1278⟩,(R u109 Z2327 109),Z3489,(R (R Z5765 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,Z6518,Z88,Z88⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),Z7783,(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,(R u113 Z2712 113),Z3847⟩,⟨⟨Z459,Z6852,Z459,Z459⟩,Z1950,Z2984,(R (R (R (R Z4956 u12 12) u32 32) u86 86) u96 96)⟩,⟨⟨Z960,Z7078,Z960,Z960⟩,(R u43 Z2216 43),Z3208,(R (R (R (R Z5532 u32 32) u87 87) u93 93) u96 96)⟩,⟨⟨Z1316,(R Z7522 u92 92),Z1316,Z1316⟩,(R u113 Z2507 113),Z3574,Z6006⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z6630,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7818,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u120 Z2774 120),Z3880⟩,⟨⟨(R u107 Z545 107),Z6892,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1993,(R u43 Z3018 43),(R (R (R (R Z5225 u15 15) u32 32) u87 87) u96 96)⟩,⟨⟨Z1009,(R Z7192 u92 92),Z1009,Z1009⟩,(R u107 Z2240 107),Z3262,(R (R Z5608 u32 32) u96 96)⟩,⟨⟨Z1341,(R Z7593 u92 92),Z1341,Z1341⟩,(R u49 Z2525 49),Z3652,Z6086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6340,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1408 u92 92),Z7623,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u49 Z2579 49),Z3713⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z6739,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,(R u107 Z1828 107),(R u120 (R u88 Z2875 88) 120),(R (R Z4476 u32 32) u96 96)⟩,⟨⟨(R u14 Z688 14),Z6965,(R u14 Z688 14),(R u14 Z688 14)⟩,(R (R Z2072 u8 8) u56 56),Z3078,(R (R (R Z5374 u32 32) u84 84) u96 96)⟩,⟨⟨Z1161,(R Z7434 u92 92),Z1161,Z1161⟩,(R u109 Z2314 109),Z3352,(R (R (R Z5711 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6422,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1490,(R Z7738 u92 92),Z1490,Z1490⟩,(R Z2651 u56 56),Z3793⟩,⟨⟨(R u72 Z386 72),Z6810,(R u72 Z386 72),(R u72 Z386 72)⟩,Z1887,Z2962,(R (R Z4584 u32 32) u96 96)⟩,⟨⟨Z894,Z7017,Z894,Z894⟩,Z2169,(R u109 Z3143 109),(R Z5435 u86 86)⟩,⟨⟨(R Z1302 u93 93),Z7474,(R Z1302 u93 93),(R Z1302 u93 93)⟩,(R u109 Z2363 109),Z3496,(R (R Z5771 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6574,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1572,Z7787,Z1572,Z1572⟩,(R u113 Z2720 113),Z3859⟩,⟨⟨(R Z483 u12 12),Z6857,(R Z483 u12 12),(R Z483 u12 12)⟩,Z1962,Z2988,(R (R (R Z4992 u12 12) u32 32) u96 96)⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z7119,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,(R u107 Z2226 107),(R Z3232 u47 47),(R (R (R Z5545 u32 32) u87 87) u96 96)⟩,⟨⟨Z1321,Z7533,Z1321,Z1321⟩,(R u113 Z2511 113),Z3589,Z6042⟩⟩,⟨⟨⟨(R u72 Z180 72),Z6654,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1754,Z7829,Z1754,Z1754⟩,Z2803,Z3885⟩,⟨⟨(R u107 Z554 107),Z6916,(R u107 Z554 107),(R u107 Z554 107)⟩,(R Z2017 u47 47),(R u107 Z3035 107),(R (R (R (R Z5258 u15 15) u32 32) u93 93) u96 96)⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R Z7248 u92 92),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,(R u43 Z2244 43),(R u48 Z3267 48),(R (R Z5614 u32 32) u96 96)⟩,⟨⟨Z1351,Z7598,Z1351,Z1351⟩,(R u49 Z2529 49),Z3672,Z6098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6366,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1415,(R Z7695 u92 92),Z1415,Z1415⟩,(R u113 Z2602 113),Z3722⟩,⟨⟨(R u72 Z328 72),Z6745,(R u72 Z328 72),(R u72 Z328 72)⟩,Z1850,(R u120 (R u88 Z2882 88) 120),(R (R Z4556 u32 32) u96 96)⟩,⟨⟨(R Z774 u80 80),(R Z6992 u92 92),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u72 Z2082 72),(R Z3102 u92 92),(R (R (R Z5380 u32 32) u84 84) u96 96)⟩,⟨⟨Z1167,(R Z7449 u92 92),Z1167,Z1167⟩,(R u109 Z2318 109),Z3412,(R (R Z5753 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6434,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u14 Z1527 14),Z7772,(R u14 Z1527 14),(R u14 Z1527 14)⟩,(R u120 Z2660 120),Z3811⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z6814,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,(R u45 Z1892 45),Z2971,(R (R Z4929 u12 12) u15 15)⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z7024,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,(R Z2178 u46 46),Z3176,(R (R (R Z5465 u32 32) u86 86) u96 96)⟩,⟨⟨Z1308,Z7483,Z1308,Z1308⟩,(R u48 (R u16 Z2453 16) 48),Z3521,(R (R Z5777 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6588,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1590,Z7791,Z1590,Z1590⟩,Z2734,Z3866⟩,⟨⟨Z500,Z6865,Z500,Z500⟩,Z1976,Z2993,(R (R (R Z5014 u12 12) u32 32) u96 96)⟩,⟨⟨Z992,Z7140,Z992,Z992⟩,(R u107 Z2230 107),(R Z3237 u47 47),(R Z5552 u87 87)⟩,⟨⟨Z1325,Z7538,Z1325,Z1325⟩,(R u113 Z2515 113),Z3596,Z6058⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6674,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1772,Z7843,Z1772,Z1772⟩,(R u120 Z2815 120),(R (R (R Z4216 u15 15) u32 32) u96 96)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z6937,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z2028,(R u107 Z3044 107),(R (R (R Z5271 u15 15) u32 32) u96 96)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z7264,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,(R u43 Z2250 43),(R u120 Z3292 120),(R (R Z5663 u32 32) u96 96)⟩,⟨⟨(R Z1355 u92 92),Z7602,(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u113 Z2549 113),Z3682,Z6140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6226,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1361,Z7612,Z1361,Z1361⟩,(R u113 Z2554 113),Z3690⟩,⟨⟨(R u65 Z239 65),Z6706,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1782,(R Z2839 u87 87),(R (R (R Z4332 u32 32) u86 86) u96 96)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z6950,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z2047,Z3067,(R (R Z5319 u84 84) u86 86)⟩,⟨⟨Z1104,Z7414,Z1104,Z1104⟩,(R u107 Z2277 107),Z3318,(R (R Z5670 u32 32) u96 96)⟩⟩,⟨⟨⟨Z35,Z6406,Z35,Z35⟩,⟨(R (R Z1436 u12 12) u32 32),Z7702,(R (R Z1436 u12 12) u32 32),(R (R Z1436 u12 12) u32 32)⟩,(R u113 Z2616 113),Z3756⟩,⟨⟨Z341,Z6787,Z341,Z341⟩,Z1863,(R u49 Z2902 49),(R (R Z4566 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7003,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2102,(R u45 Z3115 45),(R Z5394 u84 84)⟩,⟨⟨Z1255,Z7457,Z1255,Z1255⟩,(R u109 Z2324 109),Z3456,(R (R Z5760 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6446,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u14 Z1539 14),Z7779,(R u14 Z1539 14),(R u14 Z1539 14)⟩,(R u49 Z2682 49),Z3830⟩,⟨⟨(R u65 Z440 65),Z6849,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u109 Z1931 109),Z2978,(R (R Z4946 u12 12) u84 84)⟩,⟨⟨Z936,Z7069,Z936,Z936⟩,Z2205,Z3205,(R (R (R Z5472 u32 32) u86 86) u96 96)⟩,⟨⟨Z1313,Z7495,Z1313,Z1313⟩,(R u49 Z2499 49),Z3569,Z5954⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6616,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1623 u87 87) u96 96),Z7797,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,(R u120 Z2763 120),Z3876⟩,⟨⟨(R Z511 u78 78),Z6873,(R Z511 u78 78),(R Z511 u78 78)⟩,Z1990,Z2999,(R Z5021 u12 12)⟩,⟨⟨Z1003,Z7158,Z1003,Z1003⟩,(R u107 Z2236 107),Z3258,(R (R Z5588 u32 32) u96 96)⟩,⟨⟨Z1338,Z7582,Z1338,Z1338⟩,Z2522,Z3635,Z6074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6326,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1382,Z7619,Z1382,Z1382⟩,(R u113 Z2558 113),Z3708⟩,⟨⟨(R Z270 u8 8),Z6725,(R Z270 u8 8),(R Z270 u8 8)⟩,(R u107 Z1818 107),(R u120 Z2871 120),(R (R Z4430 u32 32) u96 96)⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z6962,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,(R u48 Z2051 48),Z3075,(R Z5360 u84 84)⟩,⟨⟨Z1114,Z7419,Z1114,Z1114⟩,(R u45 Z2311 45),Z3326,(R (R (R Z5708 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6416,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1487,(R Z7735 u92 92),Z1487,Z1487⟩,Z2637,Z3762⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z6800,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,Z1884,Z2946,(R (R Z4579 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7008,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 (R u107 Z2140 107) 109),(R u109 Z3134 109),(R (R (R (R Z5421 u32 32) u86 86) u87 87) u96 96)⟩,⟨⟨Z1283,Z7464,Z1283,Z1283⟩,(R u109 Z2328 109),Z3491,(R (R Z5766 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6534 u92 92),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R (R Z1569 u78 78) u86 86) u93 93) u96 96),Z7784,(R (R (R (R Z1569 u78 78) u86 86) u93 93) u96 96),(R (R (R (R Z1569 u78 78) u86 86) u93 93) u96 96)⟩,(R u113 Z2714 113),Z3848⟩,⟨⟨(R u14 Z466 14),Z6853,(R u14 Z466 14),(R u14 Z466 14)⟩,Z1955,Z2985,(R (R Z4958 u12 12) u86 86)⟩,⟨⟨Z982,Z7086,Z982,Z982⟩,(R u43 Z2217 43),Z3209,(R (R (R Z5542 u32 32) u87 87) u96 96)⟩,⟨⟨Z1318,(R Z7525 u92 92),Z1318,Z1318⟩,(R u113 Z2508 113),Z3575,Z6010⟩⟩,⟨⟨⟨(R u72 Z172 72),Z6634,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7819,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2777,Z3881⟩,⟨⟨(R u107 Z547 107),Z6895,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1995,(R u107 Z3028 107),(R (R Z5228 u15 15) u87 87)⟩,⟨⟨Z1042,Z7193,Z1042,Z1042⟩,(R u107 Z2241 107),Z3263,(R (R Z5609 u32 32) u96 96)⟩,⟨⟨Z1342,(R Z7595 u92 92),Z1342,Z1342⟩,(R u49 Z2526 49),Z3653,Z6088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6346,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1409 u92 92),Z7627,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u49 Z2588 49),Z3715⟩,⟨⟨Z300,Z6740,Z300,Z300⟩,Z1833,(R u120 (R u88 Z2876 88) 120),(R (R (R Z4514 u32 32) u93 93) u96 96)⟩,⟨⟨(R (R u14 Z696 14) u46 46),Z6966,(R (R u14 Z696 14) u46 46),(R (R u14 Z696 14) u46 46)⟩,(R u120 Z2078 120),Z3099,(R (R (R Z5375 u32 32) u84 84) u96 96)⟩,⟨⟨Z1162,Z7435,Z1162,Z1162⟩,(R u109 Z2315 109),Z3357,(R (R (R Z5714 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6426,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1519,(R Z7739 u92 92),Z1519,Z1519⟩,(R Z2653 u56 56),Z3794⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z6811,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,Z1888,Z2965,(R (R Z4586 u32 32) u96 96)⟩,⟨⟨Z906,Z7021,Z906,Z906⟩,Z2175,(R u109 Z3145 109),(R (R (R Z5444 u32 32) u86 86) u96 96)⟩,⟨⟨Z1304,Z7475,Z1304,Z1304⟩,(R u109 (R u107 Z2419 107) 109),Z3498,(R (R Z5772 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6580,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1583,Z7788,Z1583,Z1583⟩,(R u113 Z2725 113),Z3860⟩,⟨⟨Z488,Z6858,Z488,Z488⟩,(R Z1965 u46 46),Z2989,(R (R (R (R Z5002 u12 12) u32 32) u93 93) u96 96)⟩,⟨⟨(R Z986 u84 84),(R Z7128 u92 92),(R Z986 u84 84),(R Z986 u84 84)⟩,(R u107 Z2227 107),(R Z3234 u47 47),(R (R (R Z5548 u32 32) u87 87) u96 96)⟩,⟨⟨Z1322,Z7534,Z1322,Z1322⟩,(R u113 Z2512 113),Z3591,Z6044⟩⟩,⟨⟨⟨(R u72 Z185 72),Z6658,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1756,Z7833,Z1756,Z1756⟩,Z2806,(R (R (R Z4082 u12 12) u32 32) u96 96)⟩,⟨⟨(R u107 Z556 107),Z6932,(R u107 Z556 107),(R u107 Z556 107)⟩,(R Z2018 u47 47),(R u107 Z3037 107),(R (R (R Z5268 u15 15) u32 32) u96 96)⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R Z7255 u92 92),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,(R u43 Z2245 43),(R u48 Z3270 48),(R (R Z5615 u32 32) u96 96)⟩,⟨⟨Z1352,Z7599,Z1352,Z1352⟩,(R u49 Z2530 49),Z3674,Z6100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6368,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1417,(R Z7696 u92 92),Z1417,Z1417⟩,(R u113 Z2603 113),Z3733⟩,⟨⟨(R u72 Z330 72),Z6758,(R u72 Z330 72),(R u72 Z330 72)⟩,Z1853,(R u120 (R u88 Z2884 88) 120),(R (R Z4558 u32 32) u96 96)⟩,⟨⟨(R Z775 u80 80),(R Z6996 u92 92),(R Z775 u80 80),(R Z775 u80 80)⟩,(R u120 (R u72 Z2085 72) 120),(R Z3103 u92 92),(R (R (R Z5381 u32 32) u84 84) u96 96)⟩,⟨⟨Z1168,(R Z7451 u92 92),Z1168,Z1168⟩,(R u109 Z2320 109),Z3418,(R (R Z5754 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6436,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1528,Z7775,Z1528,Z1528⟩,(R u120 Z2665 120),Z3813⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z6815,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,(R u109 Z1918 109),Z2972,(R (R Z4939 u12 12) u84 84)⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z7026,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,Z2201,(R Z3181 u46 46),(R (R (R Z5466 u32 32) u86 86) u96 96)⟩,⟨⟨Z1309,Z7485,Z1309,Z1309⟩,(R u48 (R u16 Z2455 16) 48),Z3543,(R (R Z5778 u32 32) u96 96)⟩⟩,⟨⟨⟨Z139,Z6592,Z139,Z139⟩,⟨Z1617,Z7792,Z1617,Z1617⟩,Z2754,Z3868⟩,⟨⟨Z501,Z6869,Z501,Z501⟩,Z1982,Z2994,(R (R (R Z5015 u12 12) u32 32) u96 96)⟩,⟨⟨Z993,Z7141,Z993,Z993⟩,(R u107 Z2232 107),Z3241,(R Z5559 u87 87)⟩,⟨⟨Z1326,Z7540,Z1326,Z1326⟩,(R u113 Z2517 113),Z3598,(R Z6062 u92 92)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6686,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1778,(R u120 Z2816 120),(R (R (R Z4274 u32 32) u84 84) u96 96)⟩,⟨⟨(R Z613 u80 80),Z6940,(R Z613 u80 80),(R Z613 u80 80)⟩,Z2041,Z3052,(R (R (R Z5274 u15 15) u32 32) u96 96)⟩,⟨⟨Z1100,Z7398,Z1100,Z1100⟩,(R u107 Z2270 107),(R u120 Z3295 120),(R (R Z5664 u32 32) u96 96)⟩,⟨⟨(R Z1356 u92 92),Z7603,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u113 Z2550 113),Z3684,Z6182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6298,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1362,Z7613,Z1362,Z1362⟩,(R u113 Z2555 113),Z3691⟩,⟨⟨Z244,Z6716,Z244,Z244⟩,(R u43 Z1789 43),(R u120 Z2867 120),(R Z4338 u86 86)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z6953,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,Z2048,Z3068,(R (R (R (R Z5330 u32 32) u84 84) u87 87) u96 96)⟩,⟨⟨Z1105,Z7415,Z1105,Z1105⟩,(R u107 Z2278 107),Z3320,(R (R Z5671 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6410 u92 92),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1468,Z7703,Z1468,Z1468⟩,(R u113 Z2617 113),Z3758⟩,⟨⟨Z344,Z6788,Z344,Z344⟩,Z1866,(R u113 Z2928 113),(R (R Z4568 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z7004,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u45 (R u43 Z2103 43) 45),(R u45 Z3121 45),(R Z5405 u84 84)⟩,⟨⟨Z1275,Z7458,Z1275,Z1275⟩,(R u109 Z2325 109),Z3458,(R (R Z5761 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6448,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1541 u32 32),Z7781,(R Z1541 u32 32),(R Z1541 u32 32)⟩,(R u49 Z2688 49),Z3842⟩,⟨⟨(R u65 Z449 65),Z6850,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1939,Z2979,(R (R Z4953 u12 12) u86 86)⟩,⟨⟨Z941,Z7073,Z941,Z941⟩,(R u43 Z2212 43),Z3206,(R (R (R Z5511 u32 32) u87 87) u96 96)⟩,⟨⟨Z1314,Z7497,Z1314,Z1314⟩,(R u49 Z2505 49),Z3570,Z5978⟩⟩,⟨⟨⟨(R Z165 u12 12),Z6620,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1624 u87 87) u93 93),Z7798,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,Z2768,Z3878⟩,⟨⟨(R u43 Z532 43),Z6874,(R u43 Z532 43),(R u43 Z532 43)⟩,Z1991,(R u43 Z3005 43),(R (R (R (R Z5198 u15 15) u32 32) u84 84) u96 96)⟩,⟨⟨Z1004,Z7159,Z1004,Z1004⟩,(R u107 Z2238 107),Z3260,(R (R (R Z5598 u32 32) u93 93) u96 96)⟩,⟨⟨Z1339,(R Z7588 u92 92),Z1339,Z1339⟩,(R u49 Z2523 49),Z3639,Z6078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6334,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1397,Z7620,Z1397,Z1397⟩,Z2575,Z3710⟩,⟨⟨(R u72 Z277 72),Z6726,(R u72 Z277 72),(R u72 Z277 72)⟩,(R u107 Z1819 107),(R u120 (R u88 Z2873 88) 120),(R (R Z4432 u32 32) u96 96)⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z6963,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,(R u48 Z2054 48),Z3076,(R (R (R (R Z5363 u32 32) u84 84) u93 93) u96 96)⟩,⟨⟨Z1115,Z7420,Z1115,Z1115⟩,(R (R (R u45 Z2312 45) u46 46) u47 47),Z3337,(R (R (R Z5709 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6418,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1488,(R Z7736 u92 92),Z1488,Z1488⟩,Z2648,Z3763⟩,⟨⟨(R u72 Z383 72),Z6802,(R u72 Z383 72),(R u72 Z383 72)⟩,Z1885,Z2958,(R (R Z4580 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7012,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 (R u107 Z2141 107) 109),(R u109 Z3137 109),(R (R Z5423 u86 86) u87 87)⟩,⟨⟨Z1284,Z7468,Z1284,Z1284⟩,(R u109 Z2360 109),Z3493,(R (R Z5767 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6554 u92 92),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),Z7785,(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,(R u113 Z2718 113),Z3854⟩,⟨⟨(R u14 Z477 14),Z6855,(R u14 Z477 14),(R u14 Z477 14)⟩,Z1956,Z2986,(R (R (R (R Z4969 u12 12) u32 32) u87 87) u96 96)⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z7098,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,(R u43 Z2224 43),Z3210,(R (R (R Z5543 u32 32) u87 87) u96 96)⟩,⟨⟨Z1319,(R Z7526 u92 92),Z1319,Z1319⟩,(R u113 Z2509 113),Z3582,Z6026⟩⟩,⟨⟨⟨Z176,Z6638,Z176,Z176⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7822,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2785 u86 86),Z3882⟩,⟨⟨(R u107 Z548 107),Z6897,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1999,(R u107 Z3031 107),(R (R (R Z5237 u15 15) u32 32) u96 96)⟩,⟨⟨Z1044,Z7200,Z1044,Z1044⟩,Z2242,Z3264,(R (R Z5610 u32 32) u96 96)⟩,⟨⟨Z1343,(R Z7596 u92 92),Z1343,Z1343⟩,(R u49 Z2527 49),Z3654,Z6092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6348,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1410 u92 92),Z7629,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u49 Z2590 49),Z3716⟩,⟨⟨Z316,Z6741,Z316,Z316⟩,Z1837,(R u120 (R u88 Z2879 88) 120),(R (R (R Z4516 u32 32) u93 93) u96 96)⟩,⟨⟨(R Z772 u80 80),Z6967,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u72 Z2079 72),(R Z3100 u92 92),(R (R (R Z5376 u32 32) u84 84) u96 96)⟩,⟨⟨Z1163,Z7442,Z1163,Z1163⟩,(R u109 Z2316 109),Z3359,(R (R (R Z5715 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6428,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u14 Z1525 14),(R Z7740 u92 92),(R u14 Z1525 14),(R u14 Z1525 14)⟩,(R Z2654 u56 56),Z3799⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z6812,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,Z1889,Z2968,(R (R Z4588 u32 32) u96 96)⟩,⟨⟨Z907,Z7022,Z907,Z907⟩,(R Z2176 u46 46),Z3158,(R (R (R (R Z5454 u32 32) u86 86) u93 93) u96 96)⟩,⟨⟨(R Z1305 u93 93),Z7479,(R Z1305 u93 93),(R Z1305 u93 93)⟩,(R u109 (R u107 Z2420 107) 109),Z3506,(R (R Z5773 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6582,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1585,Z7789,Z1585,Z1585⟩,(R u113 Z2726 113),Z3861⟩,⟨⟨Z489,Z6860,Z489,Z489⟩,(R Z1967 u46 46),Z2990,(R (R (R Z5012 u12 12) u32 32) u96 96)⟩,⟨⟨(R Z988 u87 87),Z7138,(R Z988 u87 87),(R Z988 u87 87)⟩,(R u107 Z2228 107),(R Z3235 u47 47),(R (R (R Z5549 u32 32) u87 87) u96 96)⟩,⟨⟨Z1323,Z7535,Z1323,Z1323⟩,(R u113 Z2513 113),Z3593,Z6046⟩⟩,⟨⟨⟨(R Z191 u84 84),Z6660,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1768,Z7837,Z1768,Z1768⟩,Z2807,(R (R (R Z4084 u12 12) u32 32) u96 96)⟩,⟨⟨(R u107 Z557 107),Z6933,(R u107 Z557 107),(R u107 Z557 107)⟩,(R Z2020 u47 47),(R u107 Z3041 107),(R (R (R Z5269 u15 15) u32 32) u96 96)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z7261,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R u48 (R u43 Z2247 43) 48),(R u48 Z3276 48),(R (R Z5616 u32 32) u96 96)⟩,⟨⟨Z1353,Z7600,Z1353,Z1353⟩,(R u49 Z2531 49),Z3675,Z6118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6386,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1422,Z7697,Z1422,Z1422⟩,(R u113 Z2605 113),Z3737⟩,⟨⟨(R u72 Z331 72),Z6780,(R u72 Z331 72),(R u72 Z331 72)⟩,Z1856,(R u120 (R u88 Z2885 88) 120),(R (R Z4560 u32 32) u96 96)⟩,⟨⟨Z776,(R Z6997 u92 92),Z776,Z776⟩,(R u72 Z2088 72),(R Z3104 u92 92),(R Z5382 u84 84)⟩,⟨⟨(R Z1172 u24 24),Z7453,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u109 Z2321 109),Z3451,(R (R Z5755 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6438,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u14 Z1529 14),Z7776,(R u14 Z1529 14),(R u14 Z1529 14)⟩,(R u120 Z2666 120),Z3816⟩,⟨⟨(R u1 Z414 1),Z6833,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u109 Z1924 109),Z2973,(R (R (R (R Z4942 u12 12) u32 32) u84 84) u96 96)⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z7027,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,Z2202,(R Z3182 u46 46),(R (R (R Z5467 u32 32) u86 86) u96 96)⟩,⟨⟨Z1310,(R Z7491 u92 92),Z1310,Z1310⟩,(R u48 (R (R Z2456 u46 46) u47 47) 48),Z3553,(R (R Z5786 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,Z6594,Z141,Z141⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),Z7793,(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,(R Z2755 u56 56),Z3873⟩,⟨⟨(R Z507 u78 78),Z6870,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1986,Z2995,(R (R (R Z5018 u12 12) u32 32) u96 96)⟩,⟨⟨Z997,Z7142,Z997,Z997⟩,(R u107 Z2233 107),Z3246,(R Z5584 u87 87)⟩,⟨⟨Z1327,Z7553,Z1327,Z1327⟩,(R u113 Z2518 113),Z3613,Z6066⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6692,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1779,(R u120 Z2818 120),(R (R (R Z4276 u32 32) u84 84) u96 96)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z6941,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z2043,Z3056,(R (R (R Z5275 u15 15) u32 32) u96 96)⟩,⟨⟨Z1101,Z7402,Z1101,Z1101⟩,(R u107 Z2271 107),(R u120 Z3301 120),(R (R Z5665 u32 32) u96 96)⟩,⟨⟨(R Z1357 u92 92),Z7604,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u113 Z2551 113),Z3686,Z6198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6314,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1365,Z7617,Z1365,Z1365⟩,(R u113 Z2556 113),Z3694⟩,⟨⟨Z247,Z6722,Z247,Z247⟩,(R u43 Z1802 43),(R u120 Z2869 120),(R (R (R Z4382 u32 32) u87 87) u96 96)⟩,⟨⟨(R u109 Z657 109),Z6954,(R u109 Z657 109),(R u109 Z657 109)⟩,Z2049,Z3070,(R (R Z5333 u84 84) u87 87)⟩,⟨⟨Z1112,Z7417,Z1112,Z1112⟩,(R u45 Z2307 45),Z3322,Z5685⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6413,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1471,Z7704,Z1471,Z1471⟩,Z2626,Z3759⟩,⟨⟨(R Z352 u87 87),Z6789,(R Z352 u87 87),(R Z352 u87 87)⟩,Z1876,(R u113 Z2934 113),(R (R Z4577 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7005,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 (R u107 Z2129 107) 109),(R u45 Z3124 45),(R Z5415 u84 84)⟩,⟨⟨Z1276,Z7459,Z1276,Z1276⟩,(R u109 Z2326 109),Z3488,(R (R Z5762 u32 32) u96 96)⟩⟩,⟨⟨⟨Z87,Z6497,Z87,Z87⟩,⟨(R (R (R (R Z1566 u78 78) u86 86) u93 93) u96 96),Z7782,(R (R (R (R Z1566 u78 78) u86 86) u93 93) u96 96),(R (R (R (R Z1566 u78 78) u86 86) u93 93) u96 96)⟩,(R u49 Z2694 49),Z3843⟩,⟨⟨Z455,Z6851,Z455,Z455⟩,Z1943,Z2983,(R (R (R Z4955 u12 12) u86 86) u93 93)⟩,⟨⟨Z959,Z7077,Z959,Z959⟩,(R u43 Z2213 43),Z3207,(R (R (R Z5522 u32 32) u87 87) u96 96)⟩,⟨⟨Z1315,Z7513,Z1315,Z1315⟩,(R u113 Z2506 113),Z3572,Z6002⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z6628,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7803,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u120 Z2771 120),Z3879⟩,⟨⟨(R u107 Z542 107),Z6886,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1992,(R u43 Z3009 43),(R (R (R (R Z5212 u15 15) u32 32) u86 86) u96 96)⟩,⟨⟨Z1005,Z7163,Z1005,Z1005⟩,(R u107 Z2239 107),Z3261,(R Z5606 u93 93)⟩,⟨⟨Z1340,(R Z7591 u92 92),Z1340,Z1340⟩,(R u49 Z2524 49),Z3641,Z6082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6336,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1407 u92 92),Z7622,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u49 Z2576 49),Z3712⟩,⟨⟨(R u72 Z286 72),Z6735,(R u72 Z286 72),(R u72 Z286 72)⟩,(R u107 Z1827 107),(R u120 Z2874 120),(R (R Z4474 u32 32) u96 96)⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z6964,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,(R u48 Z2060 48),Z3077,(R (R (R Z5373 u32 32) u84 84) u96 96)⟩,⟨⟨Z1160,Z7422,Z1160,Z1160⟩,(R u109 Z2313 109),Z3351,(R (R (R Z5710 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6420,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1489,(R Z7737 u92 92),Z1489,Z1489⟩,(R Z2650 u56 56),Z3773⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z6809,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,Z1886,Z2959,(R (R Z4582 u32 32) u96 96)⟩,⟨⟨Z883,Z7016,Z883,Z883⟩,Z2155,(R u109 Z3139 109),(R (R (R Z5433 u32 32) u86 86) u96 96)⟩,⟨⟨(R Z1301 u93 93),Z7469,(R Z1301 u93 93),(R Z1301 u93 93)⟩,(R u109 Z2361 109),Z3495,(R (R Z5768 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6572,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u96 96),Z7786,(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R (R Z1571 u78 78) u86 86) u96 96)⟩,(R u113 Z2719 113),Z3858⟩,⟨⟨(R u14 Z478 14),Z6856,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1959,Z2987,(R (R (R Z4981 u12 12) u32 32) u96 96)⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z7103,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,(R (R u43 Z2225 43) u47 47),Z3211,(R (R (R Z5544 u32 32) u87 87) u96 96)⟩,⟨⟨Z1320,Z7532,Z1320,Z1320⟩,(R u113 Z2510 113),Z3586,Z6034⟩⟩,⟨⟨⟨(R u72 Z178 72),Z6650,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1742,Z7823,Z1742,Z1742⟩,Z2787,Z3884⟩,⟨⟨(R u107 Z551 107),Z6908,(R u107 Z551 107),(R u107 Z551 107)⟩,Z2006,(R u107 Z3033 107),(R (R (R Z5248 u15 15) u32 32) u96 96)⟩,⟨⟨Z1067,(R Z7238 u92 92),Z1067,Z1067⟩,(R u48 (R u43 Z2243 43) 48),Z3265,(R (R Z5611 u32 32) u96 96)⟩,⟨⟨Z1350,Z7597,Z1350,Z1350⟩,(R u49 Z2528 49),Z3671,Z6094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6350,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1411 u92 92),(R Z7688 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u49 Z2591 49),Z3719⟩,⟨⟨Z319,Z6742,Z319,Z319⟩,Z1849,(R u120 (R u88 Z2881 88) 120),(R (R Z4554 u32 32) u96 96)⟩,⟨⟨(R Z773 u80 80),Z6970,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u120 Z2081 120),(R Z3101 u92 92),(R (R (R Z5379 u32 32) u84 84) u96 96)⟩,⟨⟨Z1164,(R Z7444 u92 92),Z1164,Z1164⟩,(R u109 Z2317 109),Z3375,(R (R (R Z5716 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6430,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1526,(R Z7765 u92 92),Z1526,Z1526⟩,(R u120 Z2659 120),Z3800⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z6813,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,Z1890,Z2970,(R (R (R (R Z4927 u12 12) u15 15) u32 32) u96 96)⟩,⟨⟨Z929,Z7023,Z929,Z929⟩,(R Z2177 u46 46),Z3171,(R (R (R Z5464 u32 32) u86 86) u96 96)⟩,⟨⟨Z1307,Z7480,Z1307,Z1307⟩,(R u109 (R u107 Z2421 107) 109),Z3517,(R (R Z5776 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6586,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1587,Z7790,Z1587,Z1587⟩,Z2731,Z3863⟩,⟨⟨Z499,Z6863,Z499,Z499⟩,Z1975,Z2991,(R (R (R Z5013 u12 12) u32 32) u96 96)⟩,⟨⟨Z991,Z7139,Z991,Z991⟩,(R u107 Z2229 107),(R Z3236 u47 47),(R (R (R Z5550 u32 32) u87 87) u96 96)⟩,⟨⟨Z1324,Z7536,Z1324,Z1324⟩,(R u113 Z2514 113),Z3595,Z6050⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6670,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1770,Z7839,Z1770,Z1770⟩,(R Z2808 u56 56),(R (R (R Z4214 u15 15) u32 32) u96 96)⟩,⟨⟨(R u107 Z558 107),(R Z6936 u92 92),(R u107 Z558 107),(R u107 Z558 107)⟩,(R Z2021 u47 47),(R u107 Z3042 107),(R (R (R Z5270 u15 15) u32 32) u96 96)⟩,⟨⟨(R (R Z1093 u86 86) u93 93),Z7263,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,(R u48 (R u43 Z2248 43) 48),Z3291,(R (R (R Z5653 u32 32) u93 93) u96 96)⟩,⟨⟨(R Z1354 u92 92),Z7601,(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u49 Z2532 49),Z3680,Z6133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6388,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1428,Z7699,Z1428,Z1428⟩,(R u113 Z2613 113),Z3739⟩,⟨⟨(R u72 Z333 72),Z6784,(R u72 Z333 72),(R u72 Z333 72)⟩,Z1858,(R u120 (R u88 Z2886 88) 120),(R (R Z4562 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7001,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u120 (R u72 Z2091 72) 120),Z3105,(R Z5383 u84 84)⟩,⟨⟨Z1174,Z7455,Z1174,Z1174⟩,(R u109 Z2322 109),Z3452,(R (R Z5758 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6440,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u14 Z1536 14),Z7777,(R u14 Z1536 14),(R u14 Z1536 14)⟩,(R u120 Z2671 120),Z3818⟩,⟨⟨(R u1 Z420 1),(R Z6839 u92 92),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u109 Z1925 109),Z2975,(R (R Z4943 u12 12) u84 84)⟩,⟨⟨(R Z933 u84 84),Z7033,(R Z933 u84 84),(R Z933 u84 84)⟩,Z2203,Z3200,(R (R (R Z5470 u32 32) u86 86) u96 96)⟩,⟨⟨Z1311,Z7492,Z1311,Z1311⟩,(R u49 Z2490 49),Z3557,(R (R Z5787 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z6598,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),Z7795,(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,Z2759,Z3874⟩,⟨⟨(R Z508 u78 78),Z6871,(R Z508 u78 78),(R Z508 u78 78)⟩,Z1987,Z2997,(R (R (R Z5019 u12 12) u32 32) u96 96)⟩,⟨⟨Z998,Z7144,Z998,Z998⟩,(R u107 Z2234 107),Z3250,(R Z5585 u87 87)⟩,⟨⟨Z1330,Z7557,Z1330,Z1330⟩,(R u113 Z2519 113),Z3620,Z6068⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6694,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1780,(R u120 Z2819 120),(R Z4286 u84 84)⟩,⟨⟨(R Z615 u92 92),Z6942,(R Z615 u92 92),(R Z615 u92 92)⟩,Z2044,Z3063,(R (R (R Z5276 u15 15) u32 32) u96 96)⟩,⟨⟨Z1102,Z7407,Z1102,Z1102⟩,(R u107 Z2272 107),(R (R Z3313 u96 96) u112 112),(R (R Z5666 u32 32) u96 96)⟩,⟨⟨(R Z1359 u92 92),Z7606,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u113 Z2552 113),Z3688,Z6210⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17587 ok17587)
