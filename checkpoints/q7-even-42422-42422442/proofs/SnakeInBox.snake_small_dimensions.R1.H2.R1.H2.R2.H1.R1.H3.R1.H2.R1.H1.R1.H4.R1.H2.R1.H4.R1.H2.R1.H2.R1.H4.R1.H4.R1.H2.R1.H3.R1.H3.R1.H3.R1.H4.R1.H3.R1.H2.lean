import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s13824 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 738667308729532428) (lf 90119) (lf 90119)) (lf 12148170917) (lf 3506487) (lf 9371783745845017919518)) (node (node (lf 7600842271574581174406) (lf 1062939679261163556) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 97926681115943859833552900) (lf 774698305241579536) (lf 6863008545114027376684)) (node (lf 8412490009117514285188) (lf 7852630117) (lf 79173159288848) (lf 927840487606960180)) (node (lf 130303739076749) (lf 16443539636) (lf 100063611633688) (lf 113258020143182))) (node (node (node (lf 10000343173) (lf 882782497342455820) (lf 10000343173) (lf 10000343173)) (lf 1499305) (lf 3440975) (lf 1144001175227432990)) (node (node (lf 5704425491) (lf 882802288551755824) (lf 5704425491) (lf 5704425491)) (lf 5302231115) (lf 79172890460176) (lf 94566322470956)) (node (lf 57727649128485) (lf 1908841) (lf 86866250678296) (lf 1144014369366573110)) (node (lf 61026049810447) (lf 14020102025499227619388) (lf 8322121752) (lf 8559919828922833928200))) (node (node (node (lf 40134926082057) (lf 6567779561946705330196) (lf 40134926082057) (lf 40134926082057)) (lf 8389107771) (lf 3440987) (lf 9371765736944066543656)) (node (node (lf 483355) (lf 134148203872316) (lf 483355) (lf 483355)) (lf 696403) (lf 756683907872915472) (lf 1144009971320029230)) (node (lf 8633913991695816810658) (lf 13429788191944442740780) (lf 92367298560024) (lf 927843783457488954)) (node (lf 1450159) (lf 3219847) (lf 756691604454309918) (lf 792708305234821128))) (node (node (node (lf 94567664820362) (lf 9002893894868871446548) (lf 94567664820362) (lf 94567664820362)) (lf 12819325103) (lf 3424633) (lf 92367030485032)) (node (lf 352291) (lf 942187) (lf 810727102864588816) (lf 819754096281436212)) (node (lf 26941055082509) (lf 130857723297968) (lf 95663149137944) (lf 8322187336)) (node (lf 8929043885775664726162) (lf 3211559) (lf 810734799177547806) (lf 1062924287440945160)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6494019602851450667020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12148056213) (lf 3350935) (lf 1144001175227007006)) (node (node (lf 1140973577) (lf 1098969576328626214) (lf 1140973577) (lf 1140973577)) (lf 125357547602052) (lf 94568939356204) (lf 837764093523214380)) (node (lf 88859811120685952419553314) (lf 16443580645) (lf 927820696129224720) (lf 1144013269855305780)) (node (lf 1062944631225090188) (lf 70926621122665) (lf 102259682131992) (lf 139646433460344))) (node (node (node (lf 11074117765) (lf 8707718963693170966540) (lf 11074117765) (lf 11074117765)) (lf 34638710399027) (lf 3391829) (lf 774711499985092648)) (node (node (lf 46732801155093) (lf 1098975073886765104) (lf 46732801155093) (lf 46732801155093)) (lf 12249124497688531386436) (lf 6420178585559972954128) (lf 6863008546213539004462)) (node (lf 11879653541) (lf 128108541542568) (lf 86869471903768) (lf 100063611879478)) (node (lf 105015105904807) (lf 115457138711704186634747998) (lf 113258019799064) (lf 8559928836122088685576))) (node (node (node (lf 92368641532038) (lf 747678906030800916) (lf 92368641532038) (lf 92368641532038)) (lf 1564735) (lf 3195235) (lf 837761897721184296)) (node (node (lf 4093812749) (lf 1044942874280263748) (lf 4093812749) (lf 4093812749)) (lf 1531287650685304852) (lf 6420241635954756255760) (lf 1144009971320061998)) (node (lf 1417261) (lf 1957999) (lf 837764092583575576) (lf 102262903570490)) (node (lf 11879653521) (lf 3350935) (lf 6641602572536254922782) (lf 1044909887320457224))) (node (node (node (lf 25840603766799) (lf 747687702123823140) (lf 25840603766799) (lf 25840603766799)) (lf 12819292319) (lf 3219847) (lf 6862972516317008347180)) (node (lf 1400995) (lf 1925349) (lf 6863008529720864587792) (lf 837768495059386420)) (node (lf 59926672416781) (lf 1990771) (lf 819754091852234776) (lf 139646433460296)) (node (lf 33538661834789) (lf 3195179) (lf 810734802667208734) (lf 6493893502061884063756)))) (node (node (node (node (lf 1597573) (lf 8707628891700623392780) (lf 1597573) (lf 1597573)) (lf 1499191) (lf 3342663) (lf 927828390294700062)) (node (node (lf 3288473609) (lf 8707655929791062081578) (lf 3288473609) (lf 3288473609)) (lf 40136939708425) (lf 711647907975200784) (lf 94566322077740)) (node (lf 8486322024707362447522) (lf 15906676933) (lf 1143993478645710864) (lf 837769594571014198)) (node (lf 34637904994347) (lf 8523849851) (lf 102262903357464) (lf 104462195253310))) (node (node (node (lf 1105927) (lf 738668408241160206) (lf 1105927) (lf 1105927)) (lf 94905178124558541550600218) (lf 3539285) (lf 9371720700947792756776)) (node (node (lf 10000416900) (lf 1098976173398392882) (lf 10000416900) (lf 10000416900)) (lf 100949364644900102929432590) (lf 711647911062257680) (lf 819750798014988334)) (node (lf 32438747504683) (lf 7449960491) (lf 810740295393411096) (lf 1144014369366933558)) (node (lf 131403384938639) (lf 115457101795695841518534718) (lf 8322482200) (lf 666607517010395144))) (node (node (node (lf 5033517067) (lf 7231916391796985692180) (lf 5033517067) (lf 5033517067)) (lf 34638576082975) (lf 3178861) (lf 92367030386728)) (node (lf 1556639) (lf 680011) (lf 6641611572038928285712) (lf 9371873826633658515502)) (node (lf 59926672416811) (lf 17114718439) (lf 94566053412888) (lf 5637767240)) (node (lf 63225878454323) (lf 3490073) (lf 774706005379743774) (lf 855758701360300040))) (node (node (node (lf 25840603750407) (lf 792723698397610020) (lf 25840603750407) (lf 25840603750407)) (lf 17114325151) (lf 3441021) (lf 783720898799976492)) (node (lf 88255274414891845003001860) (lf 1990891) (lf 9371765723749927010320) (lf 98964368588852)) (node (lf 59927477723149) (lf 68727597867093) (lf 98961684070424) (lf 8322187340)) (node (lf 64324987412517) (lf 3244337) (lf 819741998700740638) (lf 8707502790911056789516)))) (node (node (node (node (lf 7158066364012550996100) (lf 8560081960708442816524) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12819292339) (lf 3375437) (lf 86869740781598)) (node (node (lf 96766755176584) (lf 1071950177185005610) (lf 96766755176584) (lf 96766755176584)) (lf 44535120437257) (lf 819734300642705424) (lf 927836089560449068)) (node (lf 57727112241189) (lf 15369543845) (lf 783713199668314136) (lf 1144014369366540342)) (node (lf 26941189316623) (lf 70926889558077) (lf 8322088984) (lf 6272523563778688778248))) (node (node (node (lf 1122313) (lf 792711603769704462) (lf 1122313) (lf 1122313)) (lf 12550815914) (lf 3490135) (lf 9371729708147047514152)) (node (node (lf 3691192343) (lf 1044942872669356092) (lf 3691192343) (lf 3691192343)) (lf 15973605518) (lf 711647914283483152) (lf 837765193840148526)) (node (lf 90068884532266470469812234) (lf 68726792233005) (lf 92364077334552) (lf 102262903472186)) (node (lf 26941189333009) (lf 17114710206) (lf 6420223629252828135454) (lf 747672308961034248))) (node (node (node (lf 1155085) (lf 9002812830075578630164) (lf 1155085) (lf 1155085)) (lf 69823216672815) (lf 3178869) (lf 1144006672785178664)) (node (lf 253969) (lf 778319) (lf 783705508053106704) (lf 1144009971320422446)) (node (lf 33538124898317) (lf 16040960177) (lf 819750793317302296) (lf 113255335444552)) (node (lf 92487031319406406334308386) (lf 3473695) (lf 6862972508620426952734) (lf 1071931485487497224))) (node (node (node (lf 113810124972175) (lf 801730897652367396) (lf 113810124972175) (lf 113810124972175)) (lf 1556656) (lf 3408255) (lf 6862999537914772619308)) (node (lf 99517413499013) (lf 1876069) (lf 837748703850086416) (lf 98964368621620)) (node (lf 95119232770189) (lf 112434676543674628493180980) (lf 837769590141796376) (lf 139646433460300)) (node (lf 64325524299797) (lf 3522869) (lf 819742001921966110) (lf 8707529812508821061644))))) (node (node (node (node (node (lf 155655) (lf 8560027917512914272268) (lf 155655) (lf 155655)) (lf 12148170901) (lf 3522871) (lf 86867056328734)) (node (node (lf 1187857) (lf 1098968476816998436) (lf 1187857) (lf 1187857)) (lf 15302435010) (lf 139646432731160) (lf 819749698234925100)) (node (lf 8412526037914533249156) (lf 7315693637) (lf 79172890886160) (lf 98964100251700)) (node (lf 792728653582860428) (lf 8523817079) (lf 100063880069144) (lf 8322482260))) (node (node (node (lf 11074084997) (lf 1044912086343712780) (lf 11074084997) (lf 11074084997)) (lf 1482921) (lf 3457359) (lf 6715389554328785485864)) (node (node (lf 1677893637) (lf 1044931877553012784) (lf 1677893637) (lf 1677893637)) (lf 59928551710789) (lf 79173158895632) (lf 1144008871808794668)) (node (lf 57727112224777) (lf 66527500754985) (lf 86866519113752) (lf 927841584434233398)) (node (lf 105015240155307) (lf 14020102025499227553852) (lf 139646433067032) (lf 6493893499862860808200))) (node (node (node (lf 756683911430455428) (lf 738671706776043540) (lf 756683911430455428) (lf 756683911430455428)) (lf 4094074925) (lf 3490139) (lf 837761894499958824)) (node (node (lf 172045) (lf 8590590012) (lf 172045) (lf 172045)) (lf 64327135043605) (lf 756683910288834576) (lf 95663149383726)) (node (lf 8633859947400709554314) (lf 15906726061) (lf 1144006672784883736) (lf 927843785873408058)) (node (lf 11879686313) (lf 3252619) (lf 756691606870229022) (lf 792708306576998408))) (node (node (node (lf 94567463469188) (lf 1098959680724140052) (lf 94567463469188) (lf 94567463469188)) (lf 12819325087) (lf 3449251) (lf 1144006672785539112)) (node (lf 417827) (lf 876611) (lf 810727103401459728) (lf 819754096549871668)) (node (lf 59926672416805) (lf 15973843120) (lf 95665565057048) (lf 139646433132616)) (node (lf 8929061900174174208146) (lf 3227943) (lf 810734799445983262) (lf 1098953084459974664)))) (node (node (node (node (lf 1106053) (lf 765688906493804556) (lf 1106053) (lf 1106053)) (lf 16443154597) (lf 3547567) (lf 86867056361502)) (node (node (lf 3288473615) (lf 855775197255942182) (lf 3288473615) (lf 3288473615)) (lf 5302198343) (lf 94563100811308) (lf 9371783753541599313964)) (node (lf 88859811084653856798556166) (lf 15638241477) (lf 927820696397660176) (lf 1144013269855338548)) (node (lf 1062946280693858444) (lf 1693423836756623476) (lf 927843783054671896) (lf 1098959680724164628))) (node (node (node (lf 13221601413) (lf 9002866868873060663308) (lf 13221601413) (lf 13221601413)) (lf 34638710399019) (lf 3424597) (lf 774711500521963560)) (node (node (lf 5704425477) (lf 96765613670448) (lf 5704425477) (lf 5704425477)) (lf 12248998395249496195084) (lf 6715326490739862650896) (lf 819750794793762862)) (node (lf 15637749925) (lf 1925227) (lf 86869740339224) (lf 100063880314934)) (node (lf 105015105904783) (lf 115457138711704186634616894) (lf 8053751832) (lf 8707502788712033533960))) (node (node (node (lf 92368641532036) (lf 6494019607249497178132) (lf 92368641532036) (lf 92368641532036)) (lf 34638576148527) (lf 3228003) (lf 837761897989619752)) (node (lf 1279055281267048460) (lf 680007) (lf 774698305845559312) (lf 927837186387722286)) (node (lf 26941055131685) (lf 69826438094895) (lf 94562832187416) (lf 1144016568389894202)) (node (lf 1450153) (lf 3547567) (lf 6715389548831227346974) (lf 1062924286098374664))) (node (node (node (lf 43432789811215) (lf 6494019616045590200356) (lf 43432789811215) (lf 43432789811215)) (lf 17114325175) (lf 3375485) (lf 783720897994670124)) (node (lf 1466531) (lf 1990885) (lf 819734302656217104) (lf 9371783757939645825076)) (node (lf 33538124849165) (lf 7852679219) (lf 837768490630152216) (lf 113255335444556)) (node (lf 33538661834773) (lf 3244331) (lf 9371756724247253647390) (lf 639588116927201292)))) (node (node (node (node (lf 1138823) (lf 9002776796880513089548) (lf 1138823) (lf 1138823)) (lf 34638307680295) (lf 3375433) (lf 927828392710619166)) (node (node (lf 792713258540826760) (lf 9002803834970951778346) (lf 792713258540826760) (lf 792713258540826760)) (lf 57729796874311) (lf 756683904919994384) (lf 1144008871808401452)) (node (lf 8486285992611741450374) (lf 15906676901) (lf 79173159682064) (lf 9371783759039157452854)) (node (lf 26941189349391) (lf 8389615675) (lf 1144016568389681176) (lf 8590614608))) (node (node (node (lf 2617368583) (lf 8707601871202370748430) (lf 2617368583) (lf 2617368583)) (lf 105015911276715) (lf 3359063) (lf 6715398561528040243240)) (node (node (lf 12080816274) (lf 1062953972912341052) (lf 12080816274) (lf 12080816274)) (lf 100949364644899552838074382) (lf 7600770206279531741200) (lf 9371765740242601426990)) (node (lf 90067113590792198824411146) (lf 15906726059) (lf 819747494782369816) (lf 1144014369366966326)) (node (lf 131404458745999) (lf 2089198) (lf 139646433427480) (lf 6125057697579801018376))) (node (node (node (lf 9597722763) (lf 8707655917696434176020) (lf 9597722763) (lf 9597722763)) (lf 69823216705583) (lf 3244397) (lf 92367298822184)) (node (lf 12751986830) (lf 1007691) (lf 6715398548333900709904) (lf 95665565368366)) (node (lf 33538124898341) (lf 17114718415) (lf 94566321848344) (lf 8053686344)) (node (lf 32439284424723) (lf 3522841) (lf 774706005648179230) (lf 882780299124572168))) (node (node (node (lf 43433863667727) (lf 8560081973902582349860) (lf 43433863667727) (lf 43433863667727)) (lf 105015911309471) (lf 3506557) (lf 783720901215895596)) (node (lf 99517413531813) (lf 1925283) (lf 837748700628860944) (lf 1144013269854912564)) (node (lf 97318390292645) (lf 68727597867061) (lf 98964099989528) (lf 139646433132620)) (node (lf 64324987412501) (lf 3162419) (lf 7600878300367170224158) (lf 6272559594774731063308)))) (node (node (node (node (lf 1089541) (lf 8707655913298387664908) (lf 1089541) (lf 1089541)) (lf 12282388647) (lf 3391821) (lf 1144001175227105310)) (node (node (lf 1204243) (lf 1098971775351881770) (lf 1204243) (lf 1204243)) (lf 57729796874249) (lf 837748699420622864) (lf 94566053740588)) (node (lf 57727649128487) (lf 7047274535) (lf 810734797835190296) (lf 100061195894838)) (node (lf 61026184060967) (lf 70926889492541) (lf 139646433034264) (lf 6493884492663606050824))) (node (node (node (lf 22541666230281) (lf 1062927584633257998) (lf 22541666230281) (lf 22541666230281)) (lf 4094124085) (lf 3539287) (lf 6862999535715749363752)) (node (node (lf 3691241495) (lf 1062957271447273532) (lf 3691241495) (lf 3691241495)) (lf 15973605518) (lf 9371657637358869921808) (lf 95663149350958)) (node (lf 102816082665643) (lf 13429788191944845590572) (lf 927833887449874456) (lf 1144016568389795898)) (node (lf 1369121227842879528) (lf 70927023841401) (lf 6715371534432717832222) (lf 747672310303211528))) (node (node (node (lf 3020038157) (lf 1062930883168141332) (lf 3020038157) (lf 3020038157)) (lf 69823216672799) (lf 3252619) (lf 927833887852838952)) (node (lf 204817) (lf 1040479) (lf 783705508321542160) (lf 1144009971320455214)) (node (lf 59927477723179) (lf 16040927409) (lf 837765192095219736) (lf 113257751363656)) (node (lf 92487031319405306755432466) (lf 3490079) (lf 783713202218582046) (lf 1098953083654373384))) (node (node (node (lf 113811198713999) (lf 9002812838871671652388) (lf 113811198713999) (lf 113811198713999)) (lf 565315) (lf 3441023) (lf 810742496027377708)) (node (lf 125906229502117) (lf 7315726437) (lf 9371783738148436525072) (lf 1144013269854945332)) (node (lf 130303739125925) (lf 16443654372) (lf 100060390408216) (lf 113257751412814)) (node (lf 64324987297813) (lf 3359031) (lf 9371765731446508404766) (lf 9002677717688710758412))))) (node (node (node (node (node (lf 548871) (lf 8707601870102859120652) (lf 548871) (lf 548871)) (lf 16443154611) (lf 3359035) (lf 86869472247838)) (node (node (lf 1140973581) (lf 792724797909237798) (lf 1140973581) (lf 1140973581)) (lf 13222035588) (lf 139646432993304) (lf 819749698503360556)) (node (lf 8412526040113556504708) (lf 7852564549) (lf 79173159321616) (lf 98964368687156)) (node (lf 1062946280693907620) (lf 8121147447) (lf 1144014369366392856) (lf 139646433427540))) (node (node (node (lf 13221568645) (lf 1062926485121630220) (lf 13221568645) (lf 13221568645)) (lf 12215287976) (lf 3490127) (lf 6862963506918730334248)) (node (node (lf 3556974613) (lf 1062946276330930224) (lf 3556974613) (lf 3556974613)) (lf 59928551710733) (lf 1143993478645219344) (lf 6862999539014284247086)) (node (lf 57727649128457) (lf 66527500509225) (lf 927828389891653656) (lf 927841586850152502)) (node (lf 97318524510351) (lf 14020088513050675347516) (lf 113255335444504) (lf 639585917903945736))) (node (node (node (lf 756683911430455428) (lf 9002749779680795328532) (lf 756683911430455428) (lf 756683911430455428)) (lf 8389107765) (lf 3318163) (lf 837761894768394280)) (node (node (lf 499733) (lf 1099008059235991612) (lf 499733) (lf 499733)) (lf 1531287650685304900) (lf 756683910557270032) (lf 95665565302830)) (node (lf 8633913990596238000266) (lf 15906676909) (lf 810742494416699416) (lf 927843786141843514)) (node (lf 11879686289) (lf 3293443) (lf 756691607138664478) (lf 801715505831755784))) (node (node (node (lf 94567664820356) (lf 9003056024455457079316) (lf 94567664820356) (lf 94567664820356)) (lf 17114325179) (lf 3506553) (lf 1144006672785571880)) (node (lf 1351843) (lf 106994141370981130044981282) (lf 810727105817378832) (lf 837768492375031860)) (node (lf 33538393350157) (lf 15973810352) (lf 95665833492504) (lf 8322482248)) (node (lf 8929061901273685835922) (lf 3326247) (lf 810734799982854174) (lf 6051171644292049518604)))) (node (node (node (node (lf 1138821) (lf 7010528436916257636364) (lf 1138821) (lf 1138821)) (lf 134702322458773) (lf 3178821) (lf 86869472280606)) (node (node (lf 1140957193) (lf 792726996932493354) (lf 1140957193) (lf 1140957193)) (lf 98531217785703672605851654) (lf 98961684070435) (lf 94563637723180)) (node (lf 88859811120682653817520134) (lf 15638241445) (lf 79172890951696) (lf 837769591886659638)) (node (lf 1433647) (lf 1693419988264583272) (lf 102260219002904) (lf 1098959680724262932))) (node (node (node (lf 11074183301) (lf 8707745985290935238668) (lf 11074183301) (lf 11074183301)) (lf 33539064487979) (lf 3473749) (lf 774711502937882664)) (node (node (lf 5704687637) (lf 8707746005082144538672) (lf 5704687637) (lf 5704687637)) (lf 100949364644900102929465414) (lf 6862900443329807499280) (lf 819750795330633774)) (node (lf 8560081976655523119240) (lf 7449976939) (lf 1144001175226662936) (lf 1144014369366638646)) (node (lf 131404458746027) (lf 115457138711704186097745982) (lf 8322187288) (lf 9002650693891923230728))) (node (node (node (lf 1138699) (lf 765693304540315668) (lf 1138699) (lf 1138699)) (lf 34638576148511) (lf 3309923) (lf 9371783751342576058408)) (node (lf 86441664369572064459407374) (lf 974871) (lf 774698308798349328) (lf 927837188803641390)) (node (lf 33538393350187) (lf 17114718443) (lf 94563100622872) (lf 102262903865402)) (node (lf 1450129) (lf 3375385) (lf 774706002158518302) (lf 1098953083654209544))) (node (node (node (lf 43433863553039) (lf 765702100633337892) (lf 43433863553039) (lf 43433863553039)) (lf 12819226783) (lf 3391869) (lf 783720898263105580)) (node (lf 1351717) (lf 1925351) (lf 819734305072136208) (lf 98961684234292)) (node (lf 59927477723173) (lf 16443662515) (lf 98960878764056) (lf 113258019799116)) (node (lf 64325524299827) (lf 3178801) (lf 6863008537417445982238) (lf 7231763265011608305676)))) (node (node (node (node (lf 1204359) (lf 792710504258076684) (lf 1204359) (lf 1204359)) (lf 11437512784544503578646) (lf 3408201) (lf 927828392979054622)) (node (node (lf 96766755192972) (lf 855777391849996330) (lf 96766755192972) (lf 96766755192972)) (lf 44535120453641) (lf 783705503086870544) (lf 94566053675052)) (node (lf 8486322024707295297670) (lf 16443547845) (lf 1143993478646005776) (lf 100063611781174)) (node (lf 61026184060971) (lf 8523833403) (lf 5637734424) (lf 5239505895649074839560))) (node (node (node (lf 4765048839) (lf 747675607495917582) (lf 4765048839) (lf 4765048839)) (lf 12752216242) (lf 3408215) (lf 6862972514117985091624)) (node (node (lf 12080816260) (lf 1098982770468175932) (lf 12080816260) (lf 12080816260)) (lf 1949903) (lf 711647911599128592) (lf 837765193034842158)) (node (lf 90068884532267570048622626) (lf 16040943787) (lf 837761893560287256) (lf 102260219117626)) (node (lf 1450033) (lf 2089150) (lf 139646433460248) (lf 6493992579054663139336))) (node (node (node (lf 11476770955) (lf 9002803822876323872788) (lf 11476770955) (lf 11476770955)) (lf 69823216705567) (lf 3342701) (lf 92367030419496)) (node (lf 12751986830) (lf 1007643) (lf 6862972500923845558288) (lf 95665833803822)) (node (lf 24741897609229) (lf 17114718383) (lf 1144008871808172056) (lf 8322121800)) (node (lf 63225878470707) (lf 3490077) (lf 9371720695450234617886) (lf 1044909887320621064))) (node (node (node (lf 87420906365063) (lf 8707655926492527198244) (lf 87420906365063) (lf 87420906365063)) (lf 9371806279240076607646) (lf 3359103) (lf 783720901484331052)) (node (lf 95119098552453) (lf 1990851) (lf 837748701165731856) (lf 98961684267060)) (node (lf 97318390292621) (lf 66528305913909) (lf 98964368424984) (lf 8322482252)) (node (lf 33538661720085) (lf 3195187) (lf 819741999237611550) (lf 6493920523659648335884)))) (node (node (node (node (lf 1409392645) (lf 9002803818478277361676) (lf 1409392645) (lf 1409392645)) (lf 105015642841255) (lf 3457357) (lf 86869741076510)) (node (node (lf 3422724115) (lf 8707718980185845383210) (lf 3422724115) (lf 3422724115)) (lf 12101532530700077023300) (lf 927820693310210064) (lf 94566322176044)) (node (lf 57727112241161) (lf 16040927463) (lf 819741997224149016) (lf 100063611813942)) (node (lf 61026184060943) (lf 68727329366077) (lf 5637767192) (lf 630578718649188360))) (node (node (node (lf 40133852274697) (lf 1071934784022216718) (lf 40133852274697) (lf 40133852274697)) (lf 68723570860085) (lf 3359067) (lf 810740300225347624)) (node (node (lf 1261021641035644936) (lf 1098986069003108412) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 44535523156041) (lf 6715371526736136437776) (lf 95665565270062)) (node (lf 96218878664843) (lf 13429720636300764741676) (lf 92364614205464) (lf 102262635069498)) (node (lf 11215841098488869093392) (lf 3187075) (lf 6862945487022662680606) (lf 765686708812726280))) (node (node (node (lf 5167751181) (lf 1098959680723976212) (lf 5167751181) (lf 5167751181)) (lf 69823216607263) (lf 3375481) (lf 927833890268758056)) (node (lf 303139) (lf 778271) (lf 9371729694952907980816) (lf 819754093328646196)) (node (lf 59926403964941) (lf 15906709681) (lf 95662343831576) (lf 113258019799112)) (node (lf 6863008549520194945170) (lf 3195173) (lf 783713204634501150) (lf 8707908112678497615880))) (node (node (node (lf 6420178585566483398790) (lf 882795691481989156) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1614019) (lf 3473791) (lf 810742496564248620)) (node (lf 6641602578041397330052) (lf 7852597349) (lf 79170474934288) (lf 927840484922605620)) (node (lf 97318390243469) (lf 134706416615604) (lf 100060658843672) (lf 113258019848270)) (node (lf 11363716799950764785684) (lf 3408183) (lf 837756396941819934) (lf 6272631652368769122316))))) (node (node (node (node (node (lf 155659) (lf 9002749775282748817420) (lf 155659) (lf 155659)) (lf 99517816152213) (lf 3391803) (lf 86869740683294)) (node (node (lf 26939175854093) (lf 1044926379994873894) (lf 26939175854093) (lf 26939175854093)) (lf 125357547602052) (lf 94563100622883) (lf 9371765739143089799212)) (node (lf 30239724216359) (lf 15906709733) (lf 1143993478645645328) (lf 1144013269855010868)) (node (lf 1062946280693907596) (lf 8523800631) (lf 102259413696536) (lf 139646433460308))) (node (node (node (lf 10000375941) (lf 1098955282677465100) (lf 10000375941) (lf 10000375941)) (lf 1531963) (lf 3375445) (lf 774711499716657192)) (node (node (lf 5704458261) (lf 1071953475719888944) (lf 5704458261) (lf 5704458261)) (lf 59928551661581) (lf 6198817656675055681552) (lf 810743596075876398)) (node (lf 11342766245) (lf 13282196222757368004648) (lf 86867055984664) (lf 927841587118587958)) (node (lf 131403519221931) (lf 2089087) (lf 113257751363608) (lf 639585919246123016))) (node (node (node (lf 92368171745412) (lf 6494001592850987663380) (lf 92368171745412) (lf 92368171745412)) (lf 8389107757) (lf 3514795) (lf 7600896320263237877800)) (node (node (lf 499725) (lf 134149009473596) (lf 499725) (lf 499725)) (lf 1531270608053633044) (lf 9371702673355143708688) (lf 95665833738286)) (node (lf 8633913991695749628042) (lf 130307833233580) (lf 819749693805658136) (lf 102262635135034)) (node (lf 1450157) (lf 3326211) (lf 9371702681051725103134) (lf 74772159889416))) (node (node (node (lf 1171471) (lf 6494001601647080685604) (lf 1171471) (lf 1171471)) (lf 12819292335) (lf 3187075) (lf 6641611587432091074604)) (node (lf 1368227) (lf 1892581) (lf 810727106085814288) (lf 837768494790950964)) (node (lf 59927477755949) (lf 15839592624) (lf 1144009971319816216) (lf 139646433427528)) (node (lf 1482805) (lf 3162411) (lf 810734802398773278) (lf 6124958620587021942796)))) (node (node (node (node (lf 1204357) (lf 7231889365801174908940) (lf 1204357) (lf 1204357)) (lf 1098977826827436180) (lf 3227973) (lf 86869740716062)) (node (node (lf 3288473613) (lf 7231916403891613597738) (lf 3288473613) (lf 3288473613)) (lf 44535120453701) (lf 98961684193332) (lf 94566053642284)) (node (lf 6715398561535624495238) (lf 16443613413) (lf 79173159387152) (lf 837769594302578742)) (node (lf 26941189349415) (lf 1693423836756623464) (lf 102262634922008) (lf 5570691132))) (node (node (node (lf 13221798021) (lf 9003074034455920082956) (lf 13221798021) (lf 13221798021)) (lf 94905178124558541550665754) (lf 3490133) (lf 774711503206318120)) (node (node (lf 98966046916740) (lf 9003074054247129382960) (lf 98966046916740) (lf 98966046916740)) (lf 100949364644900102929465358) (lf 711647910793822224) (lf 819750797746552878)) (node (lf 1400875) (lf 7315742763) (lf 774711497837576216) (lf 100063880609846)) (node (lf 131403384971407) (lf 115457138711701987074490430) (lf 139646433132568) (lf 639585922467348488))) (node (node (node (lf 2885787659) (lf 792714902304587796) (lf 2885787659) (lf 2885787659)) (lf 69823216705591) (lf 3178857) (lf 92364614467624)) (node (lf 1302670) (lf 12618104422855913029654) (lf 774698309066784784) (lf 927837189072076846)) (node (lf 26941055131661) (lf 16040943823) (lf 94563637493784) (lf 1144016568390221882)) (node (lf 32439284441139) (lf 3408153) (lf 774706002963824670) (lf 74775381114888))) (node (node (node (lf 25840603750411) (lf 8707628904894762926116) (lf 25840603750411) (lf 25840603750411)) (lf 17114325167) (lf 3416479) (lf 7600842279266732589100)) (node (lf 29140078370853) (lf 1990887) (lf 819734305340571664) (lf 98964100153396)) (node (lf 59926403915789) (lf 2007157) (lf 98961147199512) (lf 8053751884)) (node (lf 29140480991253) (lf 3211569) (lf 819741998432305182) (lf 8559928838321111941132)))) (node (node (node (node (lf 1204363) (lf 7231916387398939181068) (lf 1204363) (lf 1204363)) (lf 11437512784544503480342) (lf 3424585) (lf 86869472346142)) (node (node (lf 96766755192968) (lf 1062942977796046890) (lf 96766755192968) (lf 96766755192968)) (lf 57729259986953) (lf 810727101253746704) (lf 94566322110508)) (node (lf 1384489) (lf 16443547813) (lf 756691601501437976) (lf 100063880216630)) (node (lf 34637904994343) (lf 70926889558125) (lf 8053653528) (lf 6051162634893771505672))) (node (node (node (lf 11208351879) (lf 765690006005432334) (lf 11208351879) (lf 11208351879)) (lf 12752216234) (lf 3424599) (lf 783718699239850024)) (node (node (lf 2080579607) (lf 107757508788284) (lf 2080579607) (lf 2080579607)) (lf 1695886) (lf 711647914015047696) (lf 837765193303277614)) (node (lf 90068884478223274941366282) (lf 1941613) (lf 92363808899096) (lf 102262635036730)) (node (lf 26941189365801) (lf 17114710206) (lf 6346436652957855711262) (lf 6494001586253917896712))) (node (node (node (lf 11476787339) (lf 801722101559345172) (lf 11476787339) (lf 11476787339)) (lf 34638307647519) (lf 3482023) (lf 92367298854952)) (node (lf 253977) (lf 12765696389844098957338) (lf 783705505637187600) (lf 1144009971320127534)) (node (lf 59926403964965) (lf 16040714415) (lf 810743593928343576) (lf 139646433067080)) (node (lf 92484965266054652776169490) (lf 3522845) (lf 6715398556030482104350) (lf 1062924286098538504))) (node (node (node (lf 96217938927759) (lf 9002803831672416895012) (lf 96217938927759) (lf 96217938927759)) (lf 1564849) (lf 3383707) (lf 9371729710346070769708)) (node (lf 125905692598437) (lf 8929278100447367282850) (lf 837748703581650960) (lf 98964100186164)) (node (lf 130304007577771) (lf 68727329169461) (lf 1144013269854748696) (lf 139646433427532)) (node (lf 64325524299813) (lf 3227955) (lf 819742001653530654) (lf 666609714691473420)))) (node (node (node (node (lf 4630618117) (lf 855760899175579660) (lf 4630618117) (lf 4630618117)) (lf 1499317) (lf 3359055) (lf 1144001175227400222)) (node (node (lf 12013707411) (lf 855780690384879664) (lf 12013707411) (lf 12013707411)) (lf 12101424440460528091144) (lf 79170474541072) (lf 1144008871808499756)) (node (lf 26940786647049) (lf 16040911015) (lf 837756396002066456) (lf 100063880249398)) (node (lf 25841409253391) (lf 14020102025499227619436) (lf 8053686296) (lf 630578719991365640))) (node (node (node (lf 40134926016521) (lf 7231979438893234110478) (lf 40134926016521) (lf 40134926016521)) (lf 4094124077) (lf 3391835) (lf 6863008542915004121128)) (node (node (lf 253979) (lf 107760730013756) (lf 253979) (lf 253979)) (lf 44535388905489) (lf 6862945479326081286160) (lf 95665833705518)) (node (lf 6862972516324592599178) (lf 110016824868412175078228012) (lf 92367030124568) (lf 102262903504954)) (node (lf 1369121227708629008) (lf 3195139) (lf 756691603649003550) (lf 8560054936911655288840))) (node (node (node (lf 95117487743109) (lf 855765301651292180) (lf 95117487743109) (lf 95117487743109)) (lf 12819325111) (lf 3408249) (lf 927833890537193512)) (node (lf 319523) (lf 942181) (lf 810727102596153360) (lf 819754093865517108)) (node (lf 33538393350181) (lf 130857723297968) (lf 927837185984806936) (lf 8053751880)) (node (lf 8929061901273753084066) (lf 3162407) (lf 783713204902936606) (lf 9003074032256896827400))) (node (node (node (lf 7600842271574581174410) (lf 1044925280483246116) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 46734412161093) (lf 3506559) (lf 810742498980167724)) (node (lf 8412526040113757855906) (lf 7047258181) (lf 79172890853392) (lf 927840487338524724)) (node (lf 130304007577765) (lf 16443654324) (lf 100061195714584) (lf 1144027563506171982)) (node (lf 11363716799950764670996) (lf 3424567) (lf 837756397747126302) (lf 6493992581253686394892))))))
set_option maxRecDepth 524288 in
private def p13824 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7443e287c703be07e43de81b10f61074609587d505fa049c3dd831b02e6045c097802f03ce007c07281d1039e07cc3d8802d020a0c4c18c87d70fa609ec0d887bd062a0cbc08482e507c211a422441b183ce0bcc016812f005e089c072814500aa23bc0da4173825e00bc07281730f7a06c43e287c703bf089c0f3822b0fa208640ef81dd06da027c3ed81f90f6106c60b987bd025e00bc0c8c22d0f8d05ce07a8149022e04bc017817b02f21f5c3e3879f047a05cc3e2867b03da073c3ed812702560a243dd87d50636042417d83e506820f2422a4173825e00bc08b822703ce007c3e180e50322027c3d881f90fb60db4093812b03be1eec3ea8211043205ca0c8c12f005e045c11381e7003e1f0c07281dd0422049c09582190f761f540b9c7d10636065c1f181ba825f037c3dd812701c21ef40f380e5025e02bc189817b01fd04be0728149025e03f2057c011033e0bdc3ed402f83ce007c3e180e5015e00bc0a480ff01fa0c4c01487d7027305a43cf402f83ce02bc072802f062603fc081818111c500be0f380af005e1f4c13d80e50fae00443ed83010606067c17b87bd0322040c00d8029005a1e7c3d8804f054e10340b98138832302bc00887db033e0bdc3de87d70602079c00f80e505d61f1c0f681f9073a1f143d8833b119611440c883bd07ce0872017c0e5005e0c64081419f80221f6c3eb81e7003e1f0c072848901fe03f43e982e7061a002c014802d0faa1e7c3d882a7033e07cc17f83610f8a086c0d8430380221f6c3eb81e7003e1f0c072832b065a0cbc3ec87bd05ee122407e87d3001a00a40a1879f035e0a9c0cf42f78fae079c00f87c301ca05e43e3879f03da07e43e287b1005a027c08182eb061a0c6446581e30faa1f4c10d821902760a9c3dd833d0fa100463eb81e7003e1f0c072831701fe040c0078011003600a4017802d0f3e1f4c3d882a706060cac196832f0fb21ef43e381eb0f8a0db447281e105ee08cc09d821b063a1f443dd87d5067b046c0cb863686071f5c18182a704f60cf422983c3081e2372057c0af0916045c47680af0f7a08741f383bd11e20fc600f833f867e1f0a057c0af0f8a0fc401687b111e707ac3e343f1815e1f140f380e5020a0c5c3ed81ed0f8d0f8e1f8810907860f8a0dac0e5020a0c643e983130fae007c3e1879f054e06d40cf48f18292079c00f87c301ca04bc08283130fae059c3e348ef8292007c3e180e5001a0154082879f062605a43eb48ed803e19ec093831491d70cf4144c2a705121f4a33dc18d003e1f0c07281270f7618a60cd81990fb21e9c19a80570286122e0bc879f018e1f1a243c2190fa1113e1f383bd067f0fb40dd421d8292007c19f87c283231ef43e18315032208743e840f78f7a052408b801f09161f0a057c0f7015e1ec21bec10b03760f7c23383ec815f027c01681e7015d03de07b87bd06fa05e4314437d889e0c5c1be444f81ca079c33d8104825f00a43cf801f0f8605943e340f7890e084407b812e837b0fb40de412f83ce04bc1bec7db064f07e43e3412f81ca0c5c1b68105001e078207bc12f022e079c00f814901ee049c09587bb062a1f5418d88eb0fae0cbc17d813507ce0ef42278451064e0cec1b987db06da0df2475c1810c51239e064879e890f04bc08b801f0f86121c0a4848b824e04ac3dd83150faa0c6c08483e107820fa419fc33f026a1e7c19781810fad121e0f3812f022e007c3e180e5024e04ac3dd83150faa0c6c08483e107820fa419f879f0052041418987d7065e054409a433f809e053c099401f803e122a143c09d03ad0a063e9817f84fa00bc0bec319050d05ce23383e682530f8423483f4803f03940be87c70f3e23a400f87d3063205cc094810282e71f1c0be879f0412239a00fc17d0f3e05cc3de804f02fe1f5c19780e10f8e052418182a7003e081c3e2822d02720f9c1de8451067e03241ce87b1041a1f6a103c20711cd007e0be879f003e05fc3eb82a7060609ec3e381730f7a23a4027832f01c20524072812902060bac18b87db073a0cfc2288453077a0f0c1f3840f02720a04113822d05861f1424387b091d300b4473c0c90f6123961b681e28917237c24548e3805a23863cf84cb89961ec20d1c1a3027d237e01687b10cf700a4314c79f099703243e3448b825212243e980e501fa04040f382090402082c17482f906261ec43e287db0f8e1f5c04e82c301c60dac1ce837908b20ef41f981db044e08b411487bd0fa2068c0a0448981ca00bc18c8100890f027c0f141b580ae06d41908489020a0ba41898143035e0d8217fc4cb0f760c840da811b0c5219ec18d818d090e1224245800f003600a4017802d0f3e067c3e987b105fe237c3de81af06c9237e027840d077a0f7c1f38109026608440e7822703ba1f12206c40d11bb02b414046298236088c31444cb8f7612240da866d062a06640cd87a70fb2015c19a8142833f1e7c0da87a70126021c265408181c200cc0cf810a80ff01fc009808091b7139428683770a2519a60a6822d0cd10c563dd87c3031e1ef2144c27d062a0a22292c18d00d21464036852491b311bc21442ab85420aaa46bc335028d23561ed844708fd234e060823b045d0cee197833a836306c408a48d1839e0852467c0b9015202f2466c2c105910bce17982e9005a0412465c09f03c1) (q (ReplayFast.packedGroup 6 0xe8200ec44707a100660cf83dc802301540d1400780c20034032400581b6130a001c057034a050a000c02f024e00bc08b810300061ef43dd801f062a04ac3ea831b000201341de833e8003000c3de832f0fae0c4c07280010402001446f8104800b000c3de83310fb20cbc3eb82e300021eec017812b0faa0c6c00f831501c2045c0c087c70f3e013c00380050fa206cc3d3803301020f8404983c10136027c1df801c800b00bc07a800104021eec09587d506360014001801f062a1ef4070811701ca08ac10e80f701920fa410887b10782027c46583e105ea042c0188018800f1e7c00082010006007c18a8011035a1f0a000c7c5005e045c001801f062a00041f383bd07da040c06f40018f7600bc09587d50636000c00f83150f7a040c08b80110322038409a813305c20004003810b0252076a026c0e107be0f9c0858001026d0076004801d0f61001602680530f8a001400b800d0006007c18a87bb0f7a0384017811701ca04ac10087d5020a0c6c175810904220782026c0530f8a0014026800d0006007c18a87bd01c2040c07283e107820fa409b832f0fae0c4c100810480a70134001801f062a1ef4070810300a60f841e083e9032204ca029c04d010e014c001801f062a1eec3de80e1020600bc08b87c30212020410987a70fa206cc3ec8331089e04da002c003003e0c5400287c5013a0f9c1de83ed020600bc08b80df83761f0a04ec0030f7a03840c8821c800b021c3e3802f01e6014c02680170006007c18a87bb0f7a0384081811701ca024c084810b0102084400287a703ba0784113823706d20db409981b30fb60fac3ec83c30662112c17283050501024e01780f300061ef407080e507c20f041f480de810f1eec043802e80a71f1c049802f00a603cc00b8003003e0c543de80e101ca027406fc21d044e08ac24381dc813b00bc001801f062a040c08b844f0f85024e017805301e6000c00f83150f7a00443e287c7045a08e435240538f7600bc0298087863604ac3ea4053809a000c3de80e10206007c18a8087044e04cc1f483c107c2004433387bb005e045c04087a700a608244704087803e000c18a80870f4e040c00f87c30116025c264408780061ef408180110cce007c3e180530f3e1f1c33482070f89000e081802f022e007c3e180e5024e04ac3dd87d501be0c6c00182270336027419a80e302f21e7c0498147035e1e9c019808702160f7c23381bc8127038c0bc809d066a024c01781270f7604f402b810c81c7027419a80930006089c017812b0faa040c0728145001a01540da409d805e04ac00f80e301260ccc1b040938f8e000c10087c504521f4410487b1013a00bc079822702561f5409387bb0636037c0818117003e1f0c0728141028a05cc0d5804d00aa0f843d380930f3e0f040198087090200741df800881c700bc095801f0006089c07280e306c20c4c1998105001a0512071c17b02f9000e01781970256007c001817b06c1000e017812b003e065c00187c5040203941b087c70626038c082419780061f14017812b0faa049c3dd831b01be040c08b801f0f86065c3d3803303320df20cbc335040200bc09387bb0022007c3e180e500ae06bc0a188d702f208cc3cf87d1032e06b604c808f09a105f600f802f02560d82086c79f0022007c3e187a70126021c0cc84d0800705f40d8802f024e1eec00182130fa204ac00f80e5091604340148055020a0ba41898143035a0d820d8c02f024e1eec06f8011041608243ed87b106d602740ed410d8f3e1f5408181b5005a132a001c17d005e04ac3ea81270f760c6c06f8103022e004407281d9050e075c16f82e106d61ec400187db005a08340868317020a0f7c0bd8179077a1f5c3cf845111d505f60178117024e1eec09587d506360fd41e083e102e6007c3e180e50c5200bc08b83f3077a040c1f8417381be0634084810b042600cc3e881ab0f4d040e0a487c7003e1f0c0a687bd02ca1e7c02a802900c500be3e3802f01c700a40b940af87960f4a017c7c7015e1f6c008801f01ca06c43d8802f020608043e280e306d602740be83bd07e6076c11687bd03be0742081c0e50206077e186836683a30744080417d815e1f6c3e3802f0fae0e7418081b10f62004422c837905861f4c13e817c805f06c43d887c7015e1f6c00880e506260404081817b04021ef401787c501c208b41b5809d03b608741fb845b07d507460bc88e68363007c072820902060c341898366815f02bc3e3419f88d20fba0cdc18d003e1f0c072819b03321f643d3805711ad04be087811100260bb40a340af815e04e40bc831701ca04bc0b9c8e90f3d04e618b80e5027102be18b80e5015e04e610580fe815f0c5c00f80e5015e061c014812f8416040a057c20b015d00be3de801f0f860c540c9802f006e1e9a057c1810f3e1f1c18b80e511d2040a017c7bd003e1f0c072818d062a0654089831f0fb1004607281e7025e00bc1138173027205240578103001e067c3ed801111ca05ec3e281910f79067e0f3817301ca02bc081802d064e1ec2057c139029205cc097802f01ca0c4c05787bd0f8e08b40ef87c4827305cc0f3801f0f86039407f80fd062600a43eb8139033d05ce0b9812f005e089c0f380e503620c5c082800f005a23943d888f30f8906c609587d502e604bc01780e50fb6) (ReplayFast.packedGroup 6 0x35c30c80e301ee1e1c08187488033072c01a832d0446088408b80b501ae036c00c83710de21b8c05c8385014e0b0437c85e909ce09fc0de80a3084e1c2c06782db00f204dc14587008033036c06b80a7037e1e3400c80e704fe03741c286dc81cf1bc42f0810b01c61bca06ec29704fe02e436e401b85b204f200cc85510c2078c0bf81150056006c42282f90ff603740b08018816b00d40e5832d044608842b4856d070a15bc13f81bf0aea0dc415688d908be0e341c58321077615dc05a8861018a22f205ac1e302fe04540058025025a0b9c18880e706aa0d7a051c0e301ae17a2040c38503cd01460f088cc806b088c01a86e50ae203dc0284035844615c411086df006a028c1c28273071e020405a40a3844615c411086df08f6020438380b503ad0206071805181ae179201ac223006a11c40e5832106ce0cdc382824107260e941c483a2806b0c84111857104421b7c19681170dea06fc3828241006a1c1c028838903961bb41b283530dfa0af4460405184461bb411186f50642072c1b283530dfa0af446140358e0a03d413980b9070a0b6c1d38395049e085410b81d503a60c6c05a838b03ae0bf423c847f005e026c0bc80c1091e1234120823107460cbc116822f07c2020406685e5006a09dc13688ab031e1a9a01ac79110be084c10e80a3006a01440dd43ab8a560e8605d83a0875301cc141c28301990e86126812887030e141c1873286f30de41d08381111a05ac40443a1829605840af880a8703054c0aa881486f30de443887ff02b221aa1bcc3790ffa0594436437f8296058c0af889686fb054c0ab88a486f3053c0a6880086db22a440e815911250dae1b5825d04a617b21b5c5d704aa1aa21b4c369049e096c2ec436984ae092c12c8600852f0b0446684270862236409b80af08be02f414b838c86c30e1c2c0434f817602e429441b3856e06cc15a40e586260604072434184fe06f219fc1fd003d0cf61ba84e684030e4410082a686770e0c1c2872c86630e0c1c28584865b088c059432b80c211c41d24327816e17da11ec24f0251024e11e809286330dd41b985ac813b02740eb43178b560eec2d743158b260eec2c7430b8e5e1e242d883058172073c127838702f7040c0bd8214816b1c0c38383bb0e09013e1c882550566013c15340b3816a003c05942df86e20e2a141c2df05050c0e1ca8253054d0c0602a814285ff0994025420784fe22da004c20700110bee1c2838c85ef06fc1bb82f5815a0bce122885c85cb0834232402b8056078a171c28b05610b8619281d0858f0e1c163419b83362332144c2db01720e1c106847f051103c6078813505110b7e09983d885af0d3c15a42d388f2026c15942cf826a03c213dc27f037a0aa413d842c810f09fc04381bc85930e0c163c391054d06fe1c082eb06fd006600c81be858b0e5415342b3872609041d042b1854203c2157c30b022906c61c381b0825f03a4097401182ea0042156c2c105890a9e16d83aa819b0b74066428d85b60eb2144c2db07510a1e16d83b0850b0b64159428385b20ac2078c2d90559037606e80f08503102c1fc4229888e08a2106c447041909f622383d4845b11a4116427b88ae1072109c463042509ce2318460843b11bc10e423988de106a113c477044d08ce23b8404840f1024103422f889a0b92116c44905c908ae22082d68453110c16b4227887a0b5a10ec43f05ad086e21d82ce842710dc167420d88720b3a105c435059d081e208828c80130f1c004410585b60eba001c0e9000503960728104822b09f414140ff81ca03fa080c0e5020103f607280fc81cf039c08a413f81d204fa089c0e7022504460738110821f039c08741e384fa0a120a3c0e9028d05060748140828b03a40a2414381d2050a075c0eb03c5079607581e4840302741c541fd836a11ca032c28b05560a7c032841a810f021c14e41e786e206440f0c10d071906660cc83a083bf0e0c1dd8391048a0dcc0d083a082170e0c1dd839106e20e2c22f846f085211b408541dd88c6105a0edc40b07ad07661c7845d08ee0b6c23a83aa83af0e5416d824f070e0eaa081c395049e040a0e8c385071d06f616082c68377002422283c4836b111c217404388ee107a010c021008506c612c81a2835b0b0405683750591069616d840107fe111c231842508f60abc16983b08347041c10b41a1871606660cc846c833f0b0405383710592066e086838a83230b040538190833311bc22f4197858206461b882c8821b236422f4109821a0324084417d845e05ee1fe817988de101a0b9c47707f5027604e845c827b0a2c09bc47708660b3a09ac47d0267115c21141098212043608685b682530e14468412784ca09e2086c0d70a5d042e16083710742031416441098c4603dc31286270a5e18ac16080a70212038c31841098c5a02e41c282db072a093c08483ab08ea11ec23b846308ba0f3421b838f017a0a5c16741098c5a0eec3174103839e234a07bc26301a103d623183fe81e70d4c15a40e384e20ed2070c01700c5037e0d088a680970d541dc40498092002c02540c984d2034204fc40b080501360268428813b11dc23a409b88de11b2049c1cf03f9021e214806588de1052030c4630855014e13980d0809f11b4026c46f08f100ce214846f079d00c618e83b2805f111c1ed401f8722))) (q (ReplayFast.packedGroup 6 0x4d414243698cda19c433a837106d219dc33580f3076619bc1a482b086d319d40858670809709bc025412d857a04b2032c2bd00c901ae03580690d990d860b4880086bf130401e864e86af130c01e865086ab0974117435384a20934269432f80e6142a0bcc17908f10cb6121818e85772354066423180b202620bcc179046107661c181d8845708ac2c4407b80f60d5c15d429f85160af414f41a38176095c0d1404d845e01340cb4327866e0d9a05bc0b70176160a185c73906161cfa18fc50f0a0209fc282431b8d9e01ac26d42b184fe0ac4171c2bd05c50ac615882ac862309fc156430f8622045214ec06900d6157a0eec1dd05390c2e13f8748852f0a8414b42b1826610b2113c2a10086089c16582b085fb14f401f849e845709fc2c64213842608aa17dc04101790be62d7827f0b3509ae13583b485eb0e141c1864085e70ba4178837a85cb0ccc0a042cf861e0dea164c265076d04f612a813c858b070413c42a3813623641b882ad052e0a8c1cf407d826208c2005c00b001a01f2153c87502962242152c81d05861fd214dc27f064a232214cc8a111520b0c4274297858208720a5c14b06f903a61b583a706d100460748010852b0e0c15341a18706068400f41538f2e1e740a9879881db03b40aa816d0459047608e8184840f0af410341d184c209e20d7c057066a06ba04ec09d03a10a3e09f8141001a0a3a149c06d0c2908560148214851f0ba4080428d80aa04fa088c30d00520402011c0230201043e18f8110806f00dc08741ab8356171c12b86408357097412c85ba82ef06ac03f4003866605dc00141af835e050a11ec34b051908be1dd82c8824b0e14192838c82472054438816f114904760a0814700aa062a08dc11d0242046c09287b2823b047409181190f6d047608e87b483ab21dc0b5881c82af055c43f882302c2228a0abc1571032057c401415782d60594439415582aa07544058157100107560ae81d482ab20944408155112d08b6116815902d621ba116c81102a6201200ac00b002a02c2110c221045a22740ac8828845b056c0b8880c844322cc44a815d103d0856189810083cf017402d84f283c303bc0e4c375039107560b7886c83a700a407e41cf803208920e4c1ad015a10c414081fe8387069c0ddc3350281047608e8866834b0c4c07f418f80ba032a0bec3a706620d820bdc33706420d9a09ec383058904b61a5828b05420b3c14340e580520392073c26304f103761458087053a105411c80c30555028e0eb861a8127098c0694035815a2172015c0b9064d009606b85e680330884111832d0032009401a80e70056029c4668431015e035c21382c1012602e405e80db096e13fc071851505b60e1c09b829501b9024e06d84ec80570884111832d0032009407380a7006a233421880af01ae0a040e4809300561c740518714805706fc05c80bd0072037404c802b10c20a6442e86ef048a1d92051c2bd01b9024e06e81bf01260adc03c85e70bee1834467860504fe0a6c05140938dfe1c94309878101ee024c3a140e7806a088c1968019004a1c0c0528703037e0bcc3c140358442088c1968019004a039c39480350e05040e06b8616806b02e406b861701c603dc06887850e8e092401a40e78442088c1968019004a029c07380b90206035c2f380e30e120e1c06d84e501c61c2416d82c10dde1bdc13f81bd019e109c03c813705161bfa081c22300320cb4012837702061e2407180d70c39040e1bb8221044600641968025074e0c2c3a680d701ee1872073c72f06ee1b8201ac387039e05ea012c5ab0ae600942b985ab015a06fc17985b0804b0ddc2d84019803208841118035004a039c0d6806108e210c40ed842706ea02b4160832d037e1e3408185830af2091406083930196089c1d282a50af9040e00c8221044600d401280e7037e040c07181ad084e05cc09683ab0b2104b600c8221006a00940738375065a0bd2081c1ad08620a042138233015a0dd4198819b025a040c2c980930b69040e1dd81030b2104b62c181df0b09039e2c6857f0b5a08ec060839301ce149c096847901c616bc18b81d6825b05e408180e30b5d039e0e7824d02fa0e82012c035004a039c07b852681cf00d400c8025015a0dd41968223037e217412282430a56154c13181c304f1009601a8019065a088c11081cb004a039c094c2650769009618c81df037e16642d685a1015a09fc43080d903c600ac25180250131039e19882dd0b0a16bc2cd80bb05820dd405681ad00a2109c09b829301bb06fc43140b584da01dc06a409785ca0e3a01ac019065a088c11081cb006a025c0d680d701720e14213817306ea02940df878d052e02d41798606816b03dc13c8249025221741228738812f0dd405281bf01ae02d404b85ee816b218c04b85f10bf20af40ef85f301e617ea04bc0f710ba091411d8710806b00641968223044200d405281bf0e560dcc179403580320cb41118035037e035c04b87610c06077c0718762812f029404b8863051e0a4c051c861055e219204bc0a50f161e3405c8385041a04dc23283cd05f602f414d8862806b00641b981cb0ee21d8406d850f012e0dcc01c8034812f02e404b80a301ae1862051c067070a038c07b80d100ee01e43c3874904921b543be823d06960af40d240358172029405e83cd0466) (q (ReplayFast.packedGroup 6 0x201a072c215044603920a5c899033a20da095c14b025606bc0a6816710dd06be43a815b10d504ae0a5837f02da0a9a088c12b0221051602a814482f30ad40d782b682bb08ac2c3415185b20a5a031c36d00c6209c0a7889a80c705940a68812802f057400b8063029e0a92031c017112e0594408401782ce05a40a8880a801f005c007806282630e54098825302f20c0a1afc0d70b890d562b280d70bbd00f601e85be85c30b841aa851685c303641aa8492835706ac170863286ab035c06d84a685bf006402442bb856a0adc1a4806705760a1a0ccc37103320b7a0f4c04903d21f341cb87ce865f1f343e783970f950c6e0e682788623036c182c0d7097104fe0f1813f02290b8631c825b0b710b4e1bb83730d350b1e33f83710cf90a960a6882482bb0a940ae880902b620520aec17102ba2232152c81b1122056445242a3854a205a034c31b00d20cba14fc371062108560c08214844f0b641134295814e15da138c02d041203f2125c03904e908e606d85b0827f0ba4006814481a704fc06941ef85820b64145835e81db029c0f7408781da021a0d8c05d00b6141a01cc0190362098c13686350ab600e4131826d0362135435a803f0d721adc13486a90172029c019c033068106c601c826d04e209240d842178f8207ce04587a4836306c406d84dd03da136c08584d88363159c2b185610aca06361dd822f06e20b4a01cc18d04d209b4138807903621abc05c81cd0db21b3435e86c505b60e1c01c86d2836301e40d8818d04c609a41368271049207cc35486b3072a030416d83bb052a11e435582a30d5907ce05c8385039a07cc1dd86d10dae1b04364820185b200e20f9c385033e1aec35c86cb0dae1b0c1ca80c103ae0b6415082bd08f21e4c10e41b184da09c40d886da80730af414582c104fe082c09b8239082600e20d8c2db031a09a413680790d621b3c36a86bf0d8e02e41c382c1051609fc10588d903790636136856504e209b42b382630ab609a42ac818d03ae11e404d85630ac20dc4159418d8776158a084c3bb0401038607080b503e5038608480e10422063406a81070062222c125825901c61a2c0e680e681c30424124827104c6038401885490d1602e40d880f508f60b1c04b40e184e20924084810700620b842aa80b901c21a8c10b817308ba0a7a170c2490212041c018838703ae11ec07a821701721544084803103ae11ec139829f85c208c2070c387070a1a8a052c0a5033502c61ca812c812f025c34283550192174a04bc553060a154c05c86a1070a025c06d84ce812f1a84118803100f21a6416c828b0d3a0b0404b832500320422013c02701c202c2118c54b01ae1734348868d014e00c407b868f03de1a2201cc29f007208c21b4c39106c30e1c12c812c86bf04dc2138310850702ec141433d817206c20eec42107120772032c27f00c9035601b80d483a307040e8405181b607b2018c35f0032042401886850d221a7434b827f06c2154a018c36906fa0d7c00c83bb0062014434f430981b207b2028c0e30b9e035c2a7403182120dc418480e300960ecc0f9810f067a0e14083837b00a200c40628886867b0cf42a3437b870a041c02880c511110c2634380810aa90bbe184837b05de0ca21bec01902120c9434883bb0d26038c2e680d70a950da61af86830032042434a869b0d1e09fc2a8836181720104053803303790d7e1af85510aa60eec135855486bf03241af80d70ba60eec13585d486bf035c2e84033806602f21aac0d70aa50cf606b85ca860b035c2e942fd8696010a178c05b00ba140a155c2f1068d016602c818a8087010c1a04031861200c4194423184620aaa100c371070608020dec0a7037901f6129807c85970eec0cf4043884e010c171427b84a60d2c1ca828683370dd40cd41fd84f607f2162c5e104fe1792142c27b0bcd07f60fe85e884f709ec30e83770c2d09ee1b983750c3108b604480850f3507f61b885e483f3236c0fc81ec83f71e8c04687e883f30dc419e41f386d219ca0a5c1f306fe052c44641f390e222040a8886c83df0dc415981fd032d07b628781ed03de0994288850d093e097c27580b904c612d413084d706aa11ec07a81b103e507be0f780d1096907ce00c84c083e3091c19c882483db14340f681f10a220eec28741ed8a1a07cc0f6847b04e607c42888383071d07ce00c84c1064a13f20f6c1f10a2213d40f981ec83e3038c0f841f785160ea20fac26d058907ce0eb821f09d507b60f681f1896a07be06b849e83db032424f81ed09d6127c27184f5060a038c288407d818208fc03e4133843a04cc165828483db035c25a41eb828609840a241e983d20d7c020803b09f907a617e8594808b004c006804482ab07ac0aa817b03ee07a442c41eb83da07ac44181f310f107ae0f581f910f507b6420884303da21120bdc15510ae07c442e415583f607d40f788b0810f0554116817102b61ff2002c53f000a14fc06b85c300f2197433086550ca2029c15082bd051609ec04381cd02f500d61bb8034827f015c09f412382460d820b1c3710719000601f82bf0001048e0b1812302be0584412412382c6206c0b5812282c705b40b7816310290d861be83610ffe05c4091436182ce0d821bec875100a059444042f985f2168a1b5c385034501e603c82b6826b0c1c1944105820a) (ReplayFast.packedGroup 6 0x1cc15b85a88013084c0e28127017e013c004817d0722042c2c08563069e096c0d183fd080203d446c802f08f6167c2cb81d706820334143827f018a052a004c0bf05ba0b042d98567090a120c2c2833106e2095c0d180bb07fa10040b9809f04362364017845d032e03340b1812501560284039807100de0c8c004423d84ba0422117c25f04f108b602780b305ed08ae25284a3094208ac1dd801e8457125c12284a283fb14b40fe821c8417128c10584a0845314fc2a181090a81084e109824904ca013c10b80db009e092406c821d8a5a14ac0848528842f085c06b83110976042c25b4217894a128c08484a08427071c13c420b8932129424a81ed04b204220ffc4d304ba12aa0fec51d04b214620fdc33d04b203d423d822e83ef091400f41998332183a003c149000d04be27784ed031a13c2026c70f0e220134389411d8ad609042ba40fb85d203ec1a2811c811b04bc046413d857a04f203ec39500f904c6060823f026107ce23c827a83d3214c45682c3115d077619c83a4820b0e140824137870a04da0ecc0d70b3d010e30a80430c0d04f613f828b0279075e157830f06cd04de150828b057a04dc20c82a883030eec0c041a784d6073a03bc31100ed068606b862081230364296408f81ae12da045c08b045a07ea045c0910116023c3ca4033808200ca0cec5290b6609542c7403b833a00ec01f8596833b13fc02084a083270d5c29f418186e206820a5c19d1141044e173811282430c4c0c0834682270bb41a3410f9172048443e409b8fee20841618826811b00dc087814b0135004e17382e90026044a044c2170326022441c4085810a1fac044879c8023069c1648011076d0216042808d0f4905be41d87eb02de20c20eac0690bbd05060a481408027004c0a14195863a07520c9c09103e5052e0a58195032620f20d3c1a7066a05d60ba830083ab0c34194403d807a148401f851683a31254039849c807b00ec01e41af84de09e204ec60d013a185a0d6c27f0b2d066e291852704fe14820ccc60704fe186202dc05b00ba14120a3c0d90a5103be06c852a814b09a413c40a385d60aaa01ac0ef03fd007e00f80d7014600d42ba857307220e0c0cc804e806b013c0df80b3015a00d42d8831910b9028e2bb81470b69007e00f819b014a179c2f485eb009e029c05140a58336051c30e8621014a013a0cdc0c9039d02961c180a4828f013c05981bf006904ee09d8261046d007e0e7801f0192146a00fc0c90a5614b42948373003e11cc0da81ad009d0376192827f057a037209ec2b103ba0b8a099c57b04fe15f2051c37101450416056819a820707f4142406d8316060c1a1814680d701ac2ee806d0c2503c616285e281bf02b414a40a3867e233204ec27f0c09026e41c80df111901de29580d9094501463a2873900861cfa027c04f01ee014402780770a4e0c2405f81cd0b5a049c2d585950b5e0e0c1c882790492097c130857f0ac202ec1b082bb0b49014602780f700a2013c0e681270636092404d80d703aa040c30c860307220eec0ec83250455026e027831b04be0734093809b00ee035c30c861b0c0618442ed83690be9026e0e8804f80ee0274071804f0b5a1d2414b805101921cac071878700f202d43be876106c21b52027c09d01c6013c04d874b07761d1a04dc0e3062e01dc04d83bb072601dc028875f00f21dec06480b50e520d84369409b81c61d8c0ea877f057a0a8416c828b07260904060878501c6032419d872d0172026a04ec2a7009e02741dd8102813b0b1c03b8105013a149c2d7859501e6012c13583b5076616942b0857f04920d2414582bd00e60a0a04ec1af01e609ac168839304820b6415080d70c2e17d430180b9070a0a2c15e809b8f1e084a027c077009e038c04d85ad0e921e1c3b0829700a201e43c1877d07060a8414582bd016a03c41a586d48137013c0518077013a026c028858c81370e441208051019215fc0eb847901360acc1d1801906de07a204ec39100f2032406780d100ce092401c809d0e1a1cd41b08740813b0e4406081330e461dec3ac809d064a006432d413385b60a841a5823d08f204cc23e40a3809e038c03b85af0e961d8c060839303aa1dfc16c82a105160af43c280e30f26032410e872d067602e4105404f8146149c16e85ad0b1a0e4c16380770b56013c2bf80bb070a09342ca81f70b5e04f415d847f0b4a0a8415e8793045107de079804b076616942b08349057a07da027c5ad04d616bc1c1804f06320a22051c0db01ae040c0f685ff0c3209041c982d30c360a9405185f508f2027404d83210746073419342d381ae18642ff839302060b1c03b8603054a17d405c838501e6184416c82a1057a0a2c3c9821285a3035c30842c7817e03042ff42a581ae09ac15242a78c32035c2d64103820616aa152c2a5043e1792152c61b0c32077c30b40a3814617d2136c26d04f10a5e1ca83930f0d0a2610f8570845700642e041058bfe035c2c6407780ee0a5c305877101c61dcc1dd876e80ef0a5c305822b03da01e43b587510ede0a2c2ce80d1019e092403380770d860a5c305877101c603243b9833b0e360e441a5828905a2041214bc0d70b3908ae06d859c83ab036c06b81ed00f2186a0d7c0d70c35058616982c682bf06bc0ea815f02c2209a0eac1d5115106be441887702ca)))) (q (q (ReplayFast.packedGroup 6 0x164071826b0b950166023821100be0164023821100be019c0188105009d019e07185c880bf025c018801f03ee0904033867e808f087c023805f00cf019c2a3868100da0e0c094868680db025c0278031033d019e0278231012e019c22f88d9053e06442a64067870a025c027837100620e2a02fc04f0462025c1b8803101da0acc23981b5053e1532023c21f008e1a0a02cc0e30ba1011e02385d101ae1542023c55101b6133411180e08087010c3f281711065010e0b6816b0fe100ce0a687f30586203a017c16502b2212c161888e8057048c146812a804306c4413401580420054254825903fd008627884bb04ae137200ac25b03fd002600c8021000a00540108009038a00ac02782790492035c02c86570ca617140718079014a00e4332865f05ea02c2015c04f00560244050402b809e038c13585390a6e145c29980bb070a0804079853a8013008400a804f038a002429a80a704f2190c32280d70b7a038c03c80390c9a0bf43234021802a013c0e28009004200bc10f80c10086019c053827901ae00ac071807904da00e4067805f006e01d4023803300f61cc438a8725072a01b2019c7750e3a1d4c120810700821ee2015c02b0c0a00cc306407b817200cc30287670eb600e41ca838702a207ca033c043043e071400485b104f2167c0eb85970482081c2d380f300f5010e060821f038a002403380a704f2035c02180590702020438b871f0bf2037403c872681030b0405c808100661da4303839500f200e43ae833d02a20ff2040c7550c1e010403c80bd00371db400d83cc80b3029c060819104820204218833703b60d9c1b180cb032a0162021c0a701c603cc13783b301f60d241a8832906ce0cdc04080430c1d02060c8837107260904195406f817200ca033c21f038a002413c81d70492019c03785a10b3203742d4807b80f601e413a406f86e2090408482f90b3622f419282ef1171019e0eb80e301e609bc1d980fb06920d441948367066e019c2d085990b5204f414d406786e20e4c12083a508d611cc2388173036a09cc156819b02660dac092855c809b022414f402f804200540e28009044a09ac02680a504f2099c0178067004900be2d985b1005e14a2033c22d01ae029430e404d81660894027804d014e06fc05281d700ce035c08180f110c1019e11d837510b90136112826b0166013c0df82790432013408e8577030215d2026c23b02f60722010c015009e0024033821f0042163c38780a701721cf401987368043087c0e28009011a09e41248021014e013405c806f0e7200cc39f406f80de0204192873a804300842c8408d843e0b040e2800901c609e413780f301f60ecc1a4835106520d9c19b808d014e035c02885ed0bfa0c94040408d8a3e15e42c4815d0b0e162c16e80bb026d019e00a81c50012089413580670e9a08b43734067809e019c05381bf0166023437483750616075c430408d809e08b403786ea80db010415e8253069604b411382cd079a02f202fc00d01f2017c0364089821a049200ac019002901de2c185810776161200ac089002a028403b821f015501de00a80090112023404780a1009e02cc05380d700ed02ae06d84bc80ef06fc112885d00ee040a050c0a1043e14ca050c531045a1502046c64b0c7e087c135863b0c92077c326408980320222033c0670b21022600a8089011a013c04880a101b61312050c00501b601bc26340918a86093c114408f848208ec31e408d81c600541704089802a002425f80db0a6901de0e380a4802b071c00a80770112036c05280ee8113128c052830480ef005403b80db009e168416f8599007e0afc13f81d70fa501de27784a30172013c2828501014e00ca033c31503ee15aa00ac01500ee019c044826d01b60244120804f0302051a044c0670012005413680cc80cf01dc00a826d04f2013c1248216802b01dc0048015043e0224120801f014a023406d8241003e023c124804f00ce00bc10e408f81420eec0ce808f0ac50286296856704a2023e0dc889e811b08ac04683bb011d023606b84ba811309e4027822d04921bac08486e6802b01dc08b8009002a022412082790492092c0dc808d009e221406d81070b0a06342c0408984f2092402780db0043164c084858e802b028408b8089048209e4124824b011a013c10580a7025e041c442884904120054434811f00421ee2044c49b09d213ec27b81fb09a901de13581af0112038c03b408981c60024079807f0156090402782df011203d42558491096e12cc25884af01720e141b881ee81eb045c06b8495093207440468107106902ae07180ab019b036c06c851e815712b406b849a8143045c112409f84d60892038c39b0fbd002609d800880cf08b42bb4009838e039c00c8213038a049c004806706be013c06b80050216171a033c54100ce087c116853080cf013c0d582288013084c0e2822f0426013c00481c5024e0b04053806703420b6c06b85f90bbe02e41c3833d07fa100446c801d041a06f405e82910c0d019e05382c100ce0b6c06b806f005617dc2ee8387067a0ff420088d9003a08340de80bd05221812037c3830595019e06b85fb0c3e020419286088013084c0e2822f001100be027822d0aae08f42b9400984260714093804f03fa02fc00485650b0616c405b825706d6100401780cd00ce) (q (ReplayFast.packedGroup 6 0x154005801b039a09ac093809f0766012c030834d004a003c0138015041e07940408028802b0484006c07d06cd002e00e800b009e015400c8009000e003413c81d704920054079812704de00841b8815f00ce018a010c07f000e12e418f805b00d21fb200ac009000e013c00a84b901ae128a00ac371048e0424010400d807e09dc11b801d00f6015413b80090016013c00c800d043e005c170824303c100360048007038201fc006804f076a005401c837109720c7c034883e8073005445a8015018e20aa006c00900be045418781e305d2026c0068038807f0064004803f00be0c3c03b809a807f09dc0e08009000e0074005804f00aa00fc10f826b002e02cc0fc822b0152090c42e403f807e0c7c27c805b012d00fe1b88247116a209c0f3805d06a612c200ec0e300360072005c00b0106007602a8009000e007413b80d0807b07d403c401d83ea09e40288263003a0282005c0090106001c02a8019009200f403d80f3004a070413b82d7056e0ad411b800b06b20d6c04d8221008e087c01f403d81060064024806f038200f402c80db011d016604181c100fe0024003804f00aa1eb43d7838906e2016201ec0d9007901be041801900920024003827900a205dc0454059810600240e0807f010a01641ae80910f510166041807f01221eac0b88794807f06ac00a80e900de00fc192805880df1cec38c824d0c11015600f800905e606fc102806f0136015401b81c104ee08d40a040558012001c02a808700360bfc01c409b801200c401481cd000d01be04082ce803b0024027817f003201d400e833306260102028c035003e009601a8009009e05fc00c80750049007e00480190111005e004809d013600640238051003e0034174806f04ee005a04dc0090136020c003809d013609dc0418035006e00640518057008a022a051c33300dd027604e82788087010c0b7409d813a072c1124079801203dc03c40a1801201b40154017802e00d204ec0c9013a146c06d809a813b036404dc09b034e006a04dc00909c2001c0f6805d09be09fc2738339048e20941878820812f08fc4104073824e006a037c06f001100d61bc8034806f048c01b406b80d6142425b807309b1024604181d500d20a4a047c525053a1462038c32f011e01c43f1408f87320e743f04001800e0bc404d8247000a144c3b280010ee901ee03d8008811b07941074089829204e2043c1490289014e0a480528103052405140178292005a00fc14903a50026004801e8027052400940238292008a013c149004d003e0a4800e80fb0524088407b829205e203cc14901a501de0a4813e80eb0524138406f829207aa036c14905c9019e0a4828e80cb05240e14061829206ea02fc149091101460a480fe809b05240804047829203f2020c149068d00e60a48142806f062c00f40358306007a019c03b032500be027801d803a00bc0b28167105a20bc16187f8805f07a40b882a2804b018c012802f00660a8a012c2990136053c061884c803b0a6404d816910b622ec16188c48037073400c804f0012007c00e801b0a82199405382790ca6195c06b83410b8a109c0738039046601f4325401b803a009400d85a10032013c004801f04f2166401a80ad0aea087c0be8583008214ac05b82010b5206cc15b8355006e06dc08380c5110901062d8859904f2002400f80b500f2039c01c85a900be0d2c09e40358b3209e40278009003e0d04213843102e608cc0ed803501ce00e403e8590806b002400f805d0a5602fc19680cb0aea08fc10f85910b62160c130836b06a9006e00e804f0012007c053827901ae006c0db80390bbe183c13380408037013c06b80a7004a007416081d7006a087c02387750eaa183c38f838300f202e400d806c808f013c13c80d7014e002400f805d008e08fc020807901ce00e43a2834b00a10106303806f0bf100d60e780b3014a06644284025809e00742da80a70032002400f877900ba035c31080b50db606dc0238243047e1c2c3a7821f04c603543998107046a080c423401d809e002400f8247003a01040328371004a037c053821f0b0a168c026859a804b0dc4004801f048e065c2188061050202bc0ed8471006a00942d186fb043e1c84036875680cb013c004801f0b661ddc05380d700ba187c05a86d9036e011e427802710290106004801f0032013c2a180a70cc60dc40c8843100c2076c2388659004b091c0c782d503b90076004801f048e00640278181000a013c0338009003e091c0c08019003a087c052822d004a15ca00ec009003e091c0c0801d00ee1c7438a80d7008201742fb806500f21c9200ec2790492002400f824703020e441c381d7003a11fc143834906c6011c1b2401d8012007c123827d003a06d403a85970ea6035c05381bd013a063c13180c10e6d01d6123806d0b3e017419c827f117622844108047042a043a036c0a701720bea033c0190012007c1238181000a002400f8247030209e445581d7036e22fc01c809d01ae06b40ec405f8b6215942c88383026101663ee87c902e2056c3d081750f7d014e0d48012808f044c09a402b801200ac00f4029830a04ac00f4017834a03f40148017030e007a018c189010e007e00f8047012e00c40df8161118e035c1228544803f011c018809700b2007c0fb805f04821724029867880b3) (ReplayFast.packedGroup 3 0x4600080110135003e0358042800b04a400480650765000e004800b0a26000400382f103e2140a000c0010666002402083070626003c0058005039a0d640e581c1000601b400982b901260bc403587e50fde005c3f3400580160c1c189800904f2055c00c80a300a6015c04a804502360012000c021001200641898023001e00040e6809880030024010801906260224011801500be002c000804e8043003c01a81cb039a002400582f1000a00ec0248152802f0464002400f801202041678009004e00240408007039a03940078073002e087c0464017802e03ac0aa401d800e002200ac313005a0132005c0090032))) (q (ReplayFast.packedGroup 2 0x6400182df047200cc0384013803a00c2006c00d006e09dc018800b007a003a008c0310016003c131803c801f00dc0e0803100f601fc007400d800a006c00e4005800a09dc1da40058012001400c807502fe007c000802f00120014000800c800b00040028037003a01cc025802a800b000400880050061) (q (ReplayFast.packedGroup 1 0x1400d40018006002400681f500160004003800e801b00240038001001a000c0088008801b004c001800900da0032009c0010026000e000800b003e) (ReplayFast.packedGroup 0 0x2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13824 : (runProg 6 (evenMask 217) (s13824,get4 s13824 0) p13824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 57] [40] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h78 h92 h94 h96 h104 h112 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u120 (R u112 (R u96 Z3310 96) 112) 120)
  have u110 := (R (R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112) u128 128)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u112 (R u108 (R u107 Z2269 107) 108) 112)
  have u100 := (R u112 (R u108 (R u107 Z2273 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2275 107) 108) 112)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u102 := (R u112 (R u110 (R u109 Z2357 109) 110) 112)
  have u126 := (R u112 (R u110 (R u109 Z2358 109) 110) 112)
  have good : Claims4 f s13824 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6937 u94 94),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u92 Z1335 92),Z3578,Z5267⟩,⟨⟨Z351,(R Z7457 u94 94),Z351,Z351⟩,Z1756,Z3991,Z5443⟩,⟨Z932,(R u49 Z2527 49),(R (R Z4874 u100 100) u126 126),(R Z5636 u126 126)⟩,⟨Z1140,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z4999 u76 76) u124 124),(R (R Z5850 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7002 u94 94),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u96 (R u92 Z1444 92) 96),Z3683,(R Z5312 u126 126)⟩,⟨⟨(R u14 Z466 14),(R Z7653 u94 94),(R u14 Z466 14),(R u14 Z466 14)⟩,(R u45 Z1892 45),(R (R Z4748 u76 76) u124 124),(R (R Z5506 u124 124) u126 126)⟩,⟨Z1002,Z2628,(R (R Z4928 u76 76) u100 100),(R Z5686 u102 102)⟩,⟨Z1164,(R Z3181 u46 46),(R (R (R Z5034 u76 76) u102 102) u126 126),Z6726⟩⟩,⟨⟨⟨Z161,Z7191,Z161,Z161⟩,(R u14 Z1529 14),Z3737,Z5362⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z7785 u94 94) u104 104),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,(R u45 (R u43 Z2103 43) 45),(R Z4793 u106 106),(R Z5558 u100 100)⟩,⟨Z1090,(R Z2760 u56 56),(R (R Z4950 u76 76) u126 126),(R Z5732 u106 106)⟩,⟨(R u120 (R u96 Z1236 96) 120),Z3320,(R Z5202 u106 106),(R Z6820 u94 94)⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u102 102),Z7276,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,(R u96 Z1600 96),Z3860,(R (R Z5405 u106 106) u124 124)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u49 Z2499 49),(R Z4830 u102 102),(R Z5595 u124 124)⟩,⟨Z1107,(R u120 (R Z2889 u104 104) 120),(R (R Z4973 u76 76) u106 106),(R (R (R Z5805 u100 100) u106 106) u126 126)⟩,⟨Z1304,Z3500,(R Z5238 u100 100),(R Z6880 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6959,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u92 Z1347 92),Z3613,(R Z5284 u100 100)⟩,⟨⟨(R u16 Z358 16),(R Z7537 u94 94),(R u16 Z358 16),(R u16 Z358 16)⟩,(R (R Z1782 u102 102) u106 106),(R Z4338 u102 102),(R Z5455 u100 100)⟩,⟨Z958,(R u113 Z2550 113),(R Z4886 u124 124),(R Z5651 u124 124)⟩,⟨(R Z1146 u94 94),Z3063,(R (R Z5004 u76 76) u102 102),(R (R Z5872 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7012,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1467,Z3708,(R Z5319 u102 102)⟩,⟨⟨Z475,(R Z7658 u94 94),Z475,Z475⟩,(R Z1964 u46 46),Z4770,Z5521⟩,⟨(R u92 Z1026 92),(R (R Z2678 u100 100) u124 124),(R (R Z4934 u76 76) u124 124),(R (R Z5695 u106 106) u124 124)⟩,⟨Z1185,Z3232,(R (R Z5040 u76 76) u126 126),Z6743⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z7206 u94 94),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1572,Z3767,(R Z5370 u124 124)⟩,⟨⟨(R u14 Z688 14),(R Z7826 u128 128),(R u14 Z688 14),(R u14 Z688 14)⟩,(R (R Z2178 u44 44) u46 46),Z4799,(R Z5565 u102 102)⟩,⟨Z1095,Z2787,(R Z4955 u76 76),(R (R Z5741 u106 106) u126 126)⟩,⟨(R u96 Z1244 96),Z3328,Z5209,(R Z6851 u94 94)⟩⟩,⟨⟨⟨Z308,(R Z7402 u94 94),Z308,Z308⟩,(R u96 Z1604 96),Z3868,Z5420⟩,⟨(R u113 (R u65 Z875 65) 113),(R u113 Z2507 113),Z4838,(R Z5606 u126 126)⟩,⟨Z1111,Z2893,(R Z4979 u76 76),(R (R Z5816 u100 100) u126 126)⟩,⟨Z1312,Z3519,(R Z5245 u126 126),Z6889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6967,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1360,Z3651,(R Z5292 u106 106)⟩,⟨⟨(R u16 Z370 16),Z7574,(R u16 Z370 16),(R u16 Z370 16)⟩,Z1841,(R Z4734 u76 76),(R (R Z5479 u100 100) u126 126)⟩,⟨Z984,(R u113 Z2554 113),(R Z4893 u106 106),(R Z5661 u126 126)⟩,⟨Z1150,(R u45 Z3108 45),(R (R Z5010 u76 76) u126 126),(R Z6625 u128 128)⟩⟩,⟨⟨⟨Z88,(R Z7073 u94 94),Z88,Z88⟩,Z1490,Z3715,Z5326⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z7703 u94 94),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,Z2021,(R Z4776 u102 102),(R Z5530 u126 126)⟩,⟨Z1044,(R u49 Z2694 49),(R Z4939 u76 76),(R Z5706 u124 124)⟩,⟨Z1193,Z3237,(R (R (R Z5054 u76 76) u124 124) u126 126),(R Z6758 u104 104)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z7231,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1586,Z3810,(R (R Z5387 u100 100) u124 124)⟩,⟨(R (R (R (R Z773 u75 75) u77 77) u80 80) u111 111),(R u45 Z2306 45),Z4813,Z5571⟩,⟨Z1099,(R u120 Z2818 120),(R (R Z4963 u76 76) u124 124),(R (R (R Z5790 u100 100) u102 102) u106 106)⟩,⟨Z1261,Z3437,(R Z5219 u124 124),(R Z6857 u104 104)⟩⟩,⟨⟨⟨Z317,(R Z7425 u94 94),Z317,Z317⟩,(R u96 Z1608 96),Z3876,(R Z5425 u106 106)⟩,⟨Z907,(R u113 Z2515 113),Z4848,(R (R Z5623 u100 100) u126 126)⟩,⟨Z1115,Z2958,(R (R Z4985 u76 76) u106 106),(R (R (R Z5826 u102 102) u106 106) u126 126)⟩,⟨Z1316,Z3547,(R Z5250 u102 102),Z6897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6977,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u92 Z1387 92),Z3671,(R (R Z5301 u106 106) u126 126)⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z7602 u94 94),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,Z1850,(R Z4739 u76 76),(R Z5492 u126 126)⟩,⟨Z993,(R u113 Z2558 113),(R Z4923 u76 76),(R Z5679 u100 100)⟩,⟨Z1154,Z3171,(R (R (R Z5027 u76 76) u100 100) u126 126),Z6718⟩⟩,⟨⟨⟨Z141,(R Z7109 u94 94),Z141,Z141⟩,(R (R (R Z1517 u77 77) u94 94) u125 125),Z3722,Z5339⟩,⟨⟨(R u43 Z522 43),(R Z7777 u94 94),(R u43 Z522 43),(R u43 Z522 43)⟩,(R (R (R Z2046 u101 101) u104 104) u111 111),(R Z4782 u126 126),(R Z5536 u106 106)⟩,⟨Z1067,Z2754,(R (R Z4944 u76 76) u102 102),(R (R Z5723 u100 100) u126 126)⟩,⟨Z1207,(R (R (R Z3262 u111 111) u123 123) u128 128),Z5194,(R Z6797 u94 94)⟩⟩,⟨⟨⟨Z247,Z7246,Z247,Z247⟩,Z1590,Z3842,(R Z5396 u102 102)⟩,⟨(R u16 (R u14 Z779 14) 16),(R u45 (R u43 Z2393 43) 45),(R Z4823 u124 124),(R Z5585 u124 124)⟩,⟨Z1103,(R u120 Z2870 120),(R Z4967 u76 76),(R (R Z5796 u100 100) u106 106)⟩,⟨Z1276,Z3464,Z5224,(R Z6871 u104 104)⟩⟩,⟨⟨⟨Z335,(R Z7435 u94 94),Z335,Z335⟩,(R (R u96 (R (R Z1675 u80 80) u94 94) 96) u128 128),Z3882,Z5432⟩,⟨Z926,Z2522,(R Z4857 u126 126),(R (R Z5630 u102 102) u126 126)⟩,⟨Z1127,Z2971,(R Z4991 u76 76),(R (R Z5837 u102 102) u126 126)⟩,⟨Z1326,Z3570,(R Z5256 u126 126),Z6913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6941,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u92 Z1336 92),Z3579,(R (R Z5279 u100 100) u106 106)⟩,⟨⟨Z353,(R Z7459 u94 94),Z353,Z353⟩,(R (R (R Z1778 u100 100) u102 102) u106 106),(R Z4117 u76 76),(R Z5451 u124 124)⟩,⟨Z933,(R u49 Z2528 49),(R (R Z4880 u102 102) u124 124),(R (R Z5640 u106 106) u124 124)⟩,⟨(R Z1142 u94 94),(R u43 Z3005 43),(R (R Z5000 u76 76) u126 126),(R (R (R Z5860 u106 106) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7004 u94 94),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 (R u92 Z1450 92) 96),Z3684,Z5315⟩,⟨⟨(R u14 Z470 14),(R Z7655 u94 94),(R u14 Z470 14),(R u14 Z470 14)⟩,Z1949,(R (R Z4749 u76 76) u126 126),(R Z5507 u124 124)⟩,⟨Z1005,Z2637,(R (R Z4929 u76 76) u102 102),(R Z5687 u106 106)⟩,⟨Z1176,(R Z3182 u46 46),(R (R Z5035 u76 76) u102 102),Z6736⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z7193 u94 94),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u14 Z1536 14),Z3739,(R Z5364 u100 100)⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R (R Z7786 u94 94) u104 104) u128 128),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,Z2175,(R Z4796 u124 124),(R (R Z5560 u102 102) u106 106)⟩,⟨Z1091,(R u120 Z2764 120),(R Z4951 u76 76),(R Z5735 u124 124)⟩,⟨(R u96 Z1238 96),Z3322,(R Z5205 u124 124),(R Z6823 u104 104)⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u102 102),(R Z7281 u104 104),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,(R u96 Z1601 96),Z3861,(R Z5416 u124 124)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u49 Z2500 49),(R Z4832 u106 106),(R Z5596 u126 126)⟩,⟨Z1108,(R (R u120 (R Z2890 u104 104) 120) u128 128),(R (R Z4976 u76 76) u124 124),(R (R Z5806 u100 100) u106 106)⟩,⟨Z1305,Z3501,(R Z5239 u102 102),(R Z6883 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6962 u94 94),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1348 92),Z3620,(R (R Z5286 u102 102) u106 106)⟩,⟨⟨(R u16 Z361 16),(R Z7545 u128 128),(R u16 Z361 16),(R u16 Z361 16)⟩,(R u43 Z1789 43),(R Z4339 u102 102),Z5463⟩,⟨Z959,(R u113 Z2551 113),(R Z4887 u126 126),(R Z5652 u126 126)⟩,⟨(R Z1147 u94 94),(R (R Z3075 u28 28) u44 44),(R Z5005 u76 76),Z6225⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7014,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1468,Z3710,(R Z5321 u106 106)⟩,⟨⟨(R u14 Z477 14),(R (R Z7659 u94 94) u128 128),(R u14 Z477 14),(R u14 Z477 14)⟩,(R Z1965 u46 46),Z4772,(R Z5524 u102 102)⟩,⟨(R u92 Z1030 92),Z2681,(R (R Z4935 u76 76) u126 126),(R (R Z5696 u106 106) u126 126)⟩,⟨Z1188,Z3234,(R (R (R Z5044 u76 76) u106 106) u124 124),Z6744⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z7215,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1583,Z3769,(R Z5371 u126 126)⟩,⟨(R (R u14 Z696 14) u46 46),(R u43 Z2216 43),(R Z4805 u102 102),(R Z5566 u106 106)⟩,⟨Z1096,Z2807,(R (R Z4957 u76 76) u100 100),(R Z5742 u106 106)⟩,⟨(R u120 (R u96 Z1245 96) 120),Z3339,Z5210,(R Z6852 u94 94)⟩⟩,⟨⟨⟨Z309,Z7411,Z309,Z309⟩,(R u96 Z1605 96),Z3873,(R Z5422 u100 100)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u113 Z2508 113),(R Z4843 u106 106),Z5607⟩,⟨Z1112,(R u49 Z2902 49),(R Z4980 u76 76),(R (R Z5817 u102 102) u106 106)⟩,⟨Z1313,Z3521,Z5246,(R Z6892 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6969,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1371,Z3652,(R Z5295 u124 124)⟩,⟨⟨(R Z402 u104 104),Z7576,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1843,(R Z4735 u76 76),(R Z5480 u100 100)⟩,⟨Z985,(R u113 Z2555 113),(R (R Z4901 u124 124) u126 126),Z5662⟩,⟨Z1151,(R u45 Z3115 45),(R Z5011 u76 76),(R (R Z6669 u104 104) u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7078,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1503,Z3716,Z5328⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z7772 u94 94),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,Z2022,Z4777,Z5531⟩,⟨Z1063,(R u113 Z2714 113),(R Z4940 u76 76),(R Z5707 u126 126)⟩,⟨Z1194,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R (R Z5055 u76 76) u124 124),Z6779⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7234,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1587,Z3813,(R (R Z5388 u100 100) u126 126)⟩,⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R u45 Z2309 45),Z4814,(R (R Z5574 u106 106) u124 124)⟩,⟨Z1100,(R u120 Z2821 120),(R (R Z4964 u76 76) u126 126),(R (R (R Z5793 u100 100) u102 102) u124 124)⟩,⟨Z1266,Z3439,(R Z5220 u126 126),(R Z6863 u104 104)⟩⟩,⟨⟨⟨Z320,Z7429,Z320,Z320⟩,Z1610,Z3878,(R Z5428 u124 124)⟩,⟨Z920,(R u113 Z2517 113),(R Z4851 u102 102),(R Z5624 u100 100)⟩,⟨Z1122,Z2959,(R (R Z4988 u76 76) u124 124),(R (R Z5827 u102 102) u106 106)⟩,⟨Z1317,Z3553,Z5251,Z6904⟩⟩⟩,⟨⟨⟨⟨Z35,Z6978,Z35,Z35⟩,(R u92 Z1388 92),Z3672,(R Z5302 u106 106)⟩,⟨⟨Z406,(R Z7603 u94 94),Z406,Z406⟩,Z1856,(R Z4740 u76 76),(R (R Z5496 u106 106) u124 124)⟩,⟨Z996,(R u49 Z2579 49),(R Z4924 u76 76),(R (R Z5681 u102 102) u106 106)⟩,⟨Z1155,Z3173,(R (R Z5028 u76 76) u100 100),Z6719⟩⟩,⟨⟨⟨Z158,(R Z7141 u94 94),Z158,Z158⟩,(R u14 Z1525 14),Z3724,Z5341⟩,⟨⟨(R u43 Z531 43),(R Z7778 u94 94),(R u43 Z531 43),(R u43 Z531 43)⟩,(R (R (R Z2047 u99 99) u104 104) u111 111),Z4783,(R (R Z5553 u100 100) u106 106)⟩,⟨Z1070,(R Z2756 u56 56),(R Z4945 u76 76),(R Z5724 u100 100)⟩,⟨(R (R Z1223 u32 32) u56 56),Z3265,Z5196,(R Z6800 u104 104)⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z7261 u94 94),(R u14 Z261 14),(R u14 Z261 14)⟩,Z1591,Z3854,(R Z5397 u106 106)⟩,⟨(R u16 (R u14 Z788 14) 16),(R u45 (R u43 Z2394 43) 45),(R Z4824 u126 126),(R Z5586 u126 126)⟩,⟨Z1104,(R u120 Z2873 120),(R Z4968 u76 76),(R (R Z5799 u100 100) u124 124)⟩,⟨Z1279,Z3465,(R Z5229 u106 106),(R Z6872 u104 104)⟩⟩,⟨⟨⟨Z336,Z7442,Z336,Z336⟩,(R u49 (R u1 Z1688 1) 49),Z3883,(R Z5435 u102 102)⟩,⟨Z927,(R u49 Z2523 49),Z4858,(R Z5631 u102 102)⟩,⟨Z1128,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z4993 u76 76) u100 100),(R (R Z5840 u106 106) u124 124)⟩,⟨Z1327,Z3572,Z5257,Z6915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z6942,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u92 Z1337 92),Z3589,(R (R Z5282 u100 100) u124 124)⟩,⟨⟨(R u16 Z355 16),(R Z7503 u94 94),(R u16 Z355 16),(R u16 Z355 16)⟩,(R (R (R Z1779 u100 100) u102 102) u106 106),(R Z4119 u76 76),(R Z5452 u126 126)⟩,⟨Z934,(R u49 Z2530 49),(R (R Z4881 u102 102) u126 126),(R (R Z5641 u106 106) u126 126)⟩,⟨(R Z1143 u94 94),(R u43 Z3009 43),(R Z5001 u76 76),(R (R Z5861 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7005 u94 94),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u92 (R Z1463 u76 76) 92) u124 124),Z3686,Z5316⟩,⟨⟨(R u14 Z471 14),(R Z7656 u94 94),(R u14 Z471 14),(R u14 Z471 14)⟩,Z1953,(R Z4750 u76 76),Z5510⟩,⟨Z1008,Z2648,(R Z4930 u76 76),(R Z5690 u124 124)⟩,⟨Z1177,(R Z3183 u46 46),(R (R Z5036 u76 76) u106 106),(R Z6739 u94 94)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z7200,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u14 Z1538 14),Z3756,(R Z5365 u102 102)⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R Z7792 u94 94),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,(R (R Z2176 u44 44) u46 46),(R Z4797 u126 126),(R (R Z5563 u102 102) u124 124)⟩,⟨Z1093,(R u120 Z2773 120),(R Z4953 u76 76),(R Z5736 u126 126)⟩,⟨(R u96 Z1241 96),Z3325,(R Z5206 u126 126),(R Z6833 u104 104)⟩⟩,⟨⟨⟨(R (R Z299 u78 78) u102 102),Z7285,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,(R u96 Z1602 96),Z3863,(R Z5417 u126 126)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u49 Z2505 49),(R Z4835 u124 124),(R Z5602 u106 106)⟩,⟨Z1109,(R (R u120 (R Z2891 u104 104) 120) u128 128),(R (R Z4977 u76 76) u126 126),(R (R (R Z5814 u100 100) u124 124) u126 126)⟩,⟨Z1306,Z3506,(R Z5241 u106 106),Z6886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6963,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1353,Z3632,(R (R Z5289 u102 102) u124 124)⟩,⟨⟨(R u16 Z364 16),(R Z7569 u94 94),(R u16 Z364 16),(R u16 Z364 16)⟩,Z1807,(R Z4445 u106 106),(R (R Z5475 u100 100) u106 106)⟩,⟨Z960,(R u113 Z2552 113),(R (R Z4891 u106 106) u124 124),(R Z5657 u106 106)⟩,⟨Z1148,(R (R Z3076 u28 28) u44 44),(R (R Z5006 u76 76) u106 106),Z6227⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7018,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1471,Z3712,(R Z5324 u124 124)⟩,⟨⟨(R u14 Z478 14),Z7669,(R u14 Z478 14),(R u14 Z478 14)⟩,Z2017,Z4773,(R Z5526 u106 106)⟩,⟨Z1038,(R u49 Z2682 49),(R Z4936 u76 76),(R Z5697 u106 106)⟩,⟨Z1189,Z3235,(R (R (R Z5045 u76 76) u106 106) u126 126),Z6746⟩⟩,⟨⟨⟨Z194,(R Z7218 u94 94),Z194,Z194⟩,Z1584,Z3773,Z5372⟩,⟨Z750,(R u43 Z2224 43),(R Z4810 u124 124),(R Z5569 u124 124)⟩,⟨Z1097,(R u120 Z2815 120),(R (R Z4958 u76 76) u102 102),(R (R Z5750 u124 124) u126 126)⟩,⟨(R u120 (R u96 Z1247 96) 120),Z3432,(R Z5213 u100 100),(R Z6854 u94 94)⟩⟩,⟨⟨⟨Z310,(R Z7414 u94 94),Z310,Z310⟩,(R u96 Z1606 96),Z3874,(R Z5423 u102 102)⟩,⟨Z883,(R u113 Z2511 113),(R Z4846 u124 124),(R (R Z5619 u100 100) u106 106)⟩,⟨Z1113,(R u113 Z2928 113),(R (R Z4982 u76 76) u100 100),(R (R Z5821 u102 102) u126 126)⟩,⟨Z1314,Z3545,Z5247,Z6894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6973 u94 94),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1383 u28 28),Z3653,(R Z5296 u126 126)⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z7597 u94 94),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,Z1844,(R Z4737 u76 76),(R (R Z5485 u102 102) u124 124)⟩,⟨Z988,(R u113 Z2556 113),(R Z4902 u124 124),(R (R Z5677 u100 100) u124 124)⟩,⟨Z1152,(R u45 Z3121 45),(R (R (R Z5023 u76 76) u100 100) u106 106),Z6713⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7086 u94 94),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1515 u77 77) u94 94) u125 125),Z3718,Z5329⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z7774 u94 94),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,(R (R (R (R Z2043 u99 99) u101 101) u104 104) u111 111),(R Z4778 u106 106),(R Z5533 u100 100)⟩,⟨Z1064,(R u113 Z2720 113),(R Z4941 u76 76),(R (R Z5719 u100 100) u106 106)⟩,⟨Z1201,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R (R Z5056 u76 76) u126 126),Z6781⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7236,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1588,Z3817,(R (R Z5394 u102 102) u124 124)⟩,⟨(R (R (R Z775 u75 75) u80 80) u111 111),(R u45 Z2311 45),Z4815,(R (R Z5575 u106 106) u126 126)⟩,⟨Z1101,(R u120 Z2822 120),(R Z4965 u76 76),(R (R (R Z5794 u100 100) u102 102) u126 126)⟩,⟨Z1267,Z3456,Z5221,(R Z6869 u104 104)⟩⟩,⟨⟨⟨Z331,Z7430,Z331,Z331⟩,Z1624,Z3880,(R Z5429 u126 126)⟩,⟨Z921,(R u113 Z2518 113),(R Z4853 u106 106),(R (R Z5626 u102 102) u106 106)⟩,⟨Z1124,Z2962,(R (R Z4989 u76 76) u126 126),(R (R (R Z5835 u102 102) u124 124) u126 126)⟩,⟨Z1324,Z3555,(R Z5252 u106 106),Z6905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6980,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1397,Z3675,(R (R Z5310 u124 124) u126 126)⟩,⟨⟨(R u1 Z414 1),Z7608,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1858 u44 44),(R Z4744 u76 76),(R (R Z5497 u106 106) u126 126)⟩,⟨Z999,(R u113 Z2602 113),(R Z4925 u76 76),(R (R Z5684 u102 102) u124 124)⟩,⟨Z1158,Z3176,(R (R (R Z5030 u76 76) u102 102) u106 106),(R Z6722 u94 94)⟩⟩,⟨⟨⟨Z159,(R Z7142 u94 94),Z159,Z159⟩,Z1526,Z3733,(R Z5350 u126 126)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z7780 u94 94),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z2050,Z4787,(R (R Z5556 u100 100) u124 124)⟩,⟨Z1071,(R Z2757 u56 56),(R (R Z4946 u76 76) u106 106),(R (R Z5729 u102 102) u124 124)⟩,⟨(R Z1224 u56 56),Z3318,Z5197,(R Z6812 u104 104)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z7263 u94 94),(R u14 Z267 14),(R u14 Z267 14)⟩,Z1592,Z3858,(R Z5400 u124 124)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 (R u43 Z2395 43) 45),Z4825,(R Z5590 u102 102)⟩,⟨Z1105,(R u120 Z2879 120),(R (R Z4970 u76 76) u100 100),(R (R Z5800 u100 100) u126 126)⟩,⟨Z1301,Z3489,(R Z5232 u124 124),Z6874⟩⟩,⟨⟨⟨Z347,(R Z7454 u94 94),Z347,Z347⟩,(R u113 (R u65 Z1714 65) 113),Z3884,(R Z5437 u106 106)⟩,⟨Z930,(R u49 Z2524 49),(R (R Z4870 u100 100) u106 106),(R Z5632 u106 106)⟩,⟨Z1133,(R (R Z2994 u124 124) u126 126),(R (R Z4994 u76 76) u102 102),(R (R Z5841 u106 106) u126 126)⟩,⟨(R Z1330 u28 28),Z3574,(R Z5259 u100 100),Z6933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6944,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1341,Z3591,(R (R Z5283 u100 100) u126 126)⟩,⟨⟨Z356,(R Z7534 u94 94),Z356,Z356⟩,(R (R Z1781 u100 100) u106 106),(R Z4337 u102 102),Z5453⟩,⟨Z941,(R u113 Z2549 113),(R Z4882 u102 102),(R Z5642 u106 106)⟩,⟨(R Z1145 u94 94),(R u43 Z3018 43),(R (R Z5003 u76 76) u100 100),(R (R Z5862 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7007 u94 94),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1466,Z3707,(R Z5318 u100 100)⟩,⟨⟨(R u14 Z472 14),(R Z7657 u94 94),(R u14 Z472 14),(R u14 Z472 14)⟩,Z1962,Z4768,(R Z5515 u106 106)⟩,⟨(R u92 Z1017 92),(R Z2650 u56 56),(R (R Z4931 u76 76) u106 106),(R Z5691 u126 126)⟩,⟨Z1178,Z3211,(R (R Z5039 u76 76) u124 124),(R Z6742 u104 104)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z7203,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u14 Z1539 14),Z3763,Z5366⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (R Z7796 u94 94) u128 128),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,(R (R Z2177 u44 44) u46 46),Z4798,(R (R Z5564 u102 102) u126 126)⟩,⟨Z1094,(R (R Z2785 u102 102) u126 126),(R Z4954 u76 76),(R (R Z5740 u106 106) u124 124)⟩,⟨(R u120 (R u96 Z1242 96) 120),Z3327,Z5207,(R (R Z6850 u94 94) u104 104)⟩⟩,⟨⟨⟨Z300,Z7399,Z300,Z300⟩,(R u96 Z1603 96),Z3866,Z5418⟩,⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2506 113),(R Z4836 u126 126),(R Z5605 u124 124)⟩,⟨Z1110,(R (R u120 (R Z2892 u104 104) 120) u128 128),(R Z4978 u76 76),(R (R Z5815 u100 100) u124 124)⟩,⟨Z1307,Z3517,(R Z5244 u124 124),Z6887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6964,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1358 u94 94),Z3635,(R (R Z5290 u102 102) u126 126)⟩,⟨⟨(R u16 Z367 16),Z7571,(R u16 Z367 16),(R u16 Z367 16)⟩,Z1838,(R Z4447 u106 106),(R (R Z5478 u100 100) u124 124)⟩,⟨Z983,(R u113 Z2553 113),(R (R Z4892 u106 106) u126 126),(R Z5660 u124 124)⟩,⟨Z1149,(R (R Z3077 u28 28) u44 44),(R (R Z5009 u76 76) u124 124),(R (R Z6577 u94 94) u104 104)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7032,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1489,Z3713,(R Z5325 u126 126)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z7683,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z2020,(R Z4775 u100 100),(R Z5529 u124 124)⟩,⟨Z1042,(R u49 Z2688 49),(R Z4937 u76 76),(R (R Z5705 u124 124) u126 126)⟩,⟨Z1190,Z3236,(R (R Z5046 u76 76) u106 106),(R Z6747 u128 128)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7229 u94 94),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1585,Z3793,(R (R Z5384 u100 100) u106 106)⟩,⟨(R (R (R (R Z772 u75 75) u77 77) u80 80) u111 111),(R (R u43 Z2225 43) u44 44),(R Z4811 u126 126),(R Z5570 u126 126)⟩,⟨Z1098,(R u120 Z2816 120),(R (R Z4960 u76 76) u106 106),(R Z5752 u126 126)⟩,⟨Z1255,Z3433,(R Z5216 u106 106),(R (R Z6855 u94 94) u128 128)⟩⟩,⟨⟨⟨Z314,Z7419,Z314,Z314⟩,(R u96 Z1607 96),Z3875,Z5424⟩,⟨Z894,(R u113 Z2512 113),(R Z4847 u126 126),(R (R Z5622 u100 100) u124 124)⟩,⟨Z1114,Z2946,(R (R Z4983 u76 76) u102 102),(R (R (R Z5825 u102 102) u106 106) u124 124)⟩,⟨Z1315,Z3546,(R Z5249 u100 100),Z6896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6975,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1385 u28 28),Z3654,(R (R Z5300 u106 106) u124 124)⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z7601 u94 94),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,Z1847,(R Z4738 u76 76),(R (R Z5486 u102 102) u126 126)⟩,⟨Z989,(R u113 Z2557 113),(R Z4921 u76 76),(R (R Z5678 u100 100) u126 126)⟩,⟨Z1153,Z3169,(R (R (R Z5026 u76 76) u100 100) u124 124),Z6716⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7098 u94 94),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1516 u77 77) u94 94) u125 125),Z3719,(R Z5332 u102 102)⟩,⟨⟨(R u43 Z519 43),(R (R Z7776 u94 94) u104 104),(R u43 Z519 43),(R u43 Z519 43)⟩,(R (R (R (R Z2044 u99 99) u101 101) u104 104) u111 111),(R Z4781 u124 124),(R Z5534 u102 102)⟩,⟨Z1065,Z2734,(R (R Z4943 u76 76) u100 100),(R (R Z5722 u100 100) u124 124)⟩,⟨Z1202,(R (R (R Z3261 u111 111) u125 125) u128 128),Z5193,Z6794⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7239 u94 94),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1589,Z3830,(R (R Z5395 u102 102) u126 126)⟩,⟨(R u16 (R u14 Z778 14) 16),(R (R u45 Z2312 45) u46 46),(R Z4820 u106 106),(R Z5576 u106 106)⟩,⟨Z1102,(R u120 Z2823 120),(R Z4966 u76 76),(R (R Z5795 u100 100) u102 102)⟩,⟨Z1275,Z3458,Z5223,(R Z6870 u104 104)⟩⟩,⟨⟨⟨Z334,Z7432,Z334,Z334⟩,(R u96 (R u92 Z1656 92) 96),Z3881,Z5430⟩,⟨Z922,(R u113 Z2521 113),(R Z4856 u124 124),(R (R Z5629 u102 102) u124 124)⟩,⟨Z1125,Z2965,(R Z4990 u76 76),(R (R Z5836 u102 102) u124 124)⟩,⟨Z1325,Z3557,(R Z5255 u124 124),(R Z6908 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z7001 u94 94),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u96 (R u92 Z1440 92) 96),Z3680,(R Z5311 u124 124)⟩,⟨⟨(R u65 Z440 65),(R Z7652 u94 94),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1859 u44 44),(R (R Z4745 u76 76) u106 106),(R Z5498 u106 106)⟩,⟨Z1001,(R u113 Z2614 113),(R Z4926 u76 76),(R (R Z5685 u102 102) u126 126)⟩,⟨Z1160,(R Z3179 u46 46),(R (R (R Z5033 u76 76) u102 102) u124 124),(R Z6725 u104 104)⟩⟩,⟨⟨⟨Z160,Z7145,Z160,Z160⟩,(R u14 Z1527 14),Z3735,Z5352⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z7781 u94 94) u128 128),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,Z2062,Z4788,(R (R Z5557 u100 100) u126 126)⟩,⟨Z1089,Z2759,(R (R Z4949 u76 76) u124 124),(R (R Z5730 u102 102) u126 126)⟩,⟨(R (R Z1227 u32 32) u56 56),Z3319,(R Z5199 u100 100),Z6813⟩⟩,⟨⟨⟨Z285,(R Z7271 u128 128),Z285,Z285⟩,(R u96 Z1599 96),Z3859,(R Z5401 u126 126)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u49 Z2492 49),(R Z4829 u100 100),(R Z5592 u106 106)⟩,⟨Z1106,(R (R u120 Z2888 120) u128 128),(R Z4972 u76 76),(R (R (R Z5804 u100 100) u106 106) u124 124)⟩,⟨Z1302,Z3498,(R Z5233 u126 126),Z6879⟩⟩,⟨⟨⟨Z350,(R Z7456 u94 94),Z350,Z350⟩,Z1742,Z3885,(R Z5440 u124 124)⟩,⟨Z931,(R u49 Z2525 49),(R (R Z4873 u100 100) u124 124),(R Z5635 u124 124)⟩,⟨Z1134,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z4996 u76 76) u106 106),(R Z5842 u106 106)⟩,⟨(R Z1333 u28 28),Z3575,(R Z5262 u106 106),Z6934⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13824 ok13824)
