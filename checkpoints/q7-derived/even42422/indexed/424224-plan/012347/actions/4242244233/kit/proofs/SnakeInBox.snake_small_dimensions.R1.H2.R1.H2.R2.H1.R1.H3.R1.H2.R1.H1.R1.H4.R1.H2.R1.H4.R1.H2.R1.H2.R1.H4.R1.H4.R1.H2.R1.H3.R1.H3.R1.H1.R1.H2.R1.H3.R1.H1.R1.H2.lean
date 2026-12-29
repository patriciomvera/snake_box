import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s33423 : Store4 := (node (node (node (node (node (node (lf 9739) (lf 214325) (lf 9739) (lf 9739)) (node (lf 13838868007) (lf 27421874206) (lf 13838868007) (lf 13838868007)) (node (lf 5840189336398889988) (lf 17611010109452) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 60657319)) (node (node (lf 22720877189) (lf 207221) (lf 22720877189) (lf 22720877189)) (node (lf 25681546895) (lf 33333243956) (lf 25681546895) (lf 25681546895)) (node (lf 31863442061) (lf 9020275853130772) (lf 31863442061) (lf 31863442061)) (lf 32409243343)) (node (node (lf 74257) (lf 65111672) (lf 74257) (lf 74257)) (node (lf 8470687271) (lf 16246153205772) (lf 8470687271) (lf 8470687271)) (node (lf 29181184661) (lf 26351274026) (lf 29181184661) (lf 29181184661)) (lf 33484548789)) (node (node (lf 7656974857) (lf 12390725860380) (lf 7656974857) (lf 7656974857)) (node (lf 16794286621) (lf 8313150821636104) (lf 16794286621) (lf 16794286621)) (node (lf 114379) (lf 14319173532728) (lf 114379) (lf 114379)) (lf 8989227831901374))) (node (node (node (lf 6836920372497540) (lf 222127) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 7661178405) (lf 7472303592996904) (lf 7661178405) (lf 7661178405)) (node (lf 60661447) (lf 27954552846) (lf 60661447) (lf 60661447)) (lf 65376937)) (node (node (lf 44898955) (lf 221565) (lf 44898955) (lf 44898955)) (node (lf 32662973107) (lf 27430787136) (lf 32662973107) (lf 32662973107)) (node (lf 28105870991) (lf 26349701156) (lf 28105870991) (lf 28105870991)) (lf 8953355323415726)) (node (node (lf 14313150027912) (lf 25807585296) (lf 14313150027912) (lf 14313150027912)) (node (lf 16255315509) (lf 15349719267364) (lf 16255315509) (lf 16255315509)) (node (lf 60999) (lf 9023439901874218) (lf 60999) (lf 60999)) (lf 66973427)) (node (node (lf 81563) (lf 13218315528220) (lf 81563) (lf 81563)) (node (lf 17062194719) (lf 12937530994696) (lf 17062194719) (lf 17062194719)) (node (lf 58043085) (lf 8601229849581628) (lf 58043085) (lf 58043085)) (lf 34560667888))) (node (node (node (lf 43326085) (lf 210255) (lf 43326085) (lf 43326085)) (node (lf 61691531) (lf 17477328762920) (lf 61691531) (lf 61691531)) (node (lf 54891145) (lf 8596276678510612) (lf 54891145) (lf 54891145)) (lf 65918635)) (node (node (lf 14038137640068) (lf 51195928) (lf 14038137640068) (lf 14038137640068)) (node (lf 7126927893) (lf 52492360) (lf 7126927893) (lf 7126927893)) (node (lf 15187876425) (lf 16789594468388) (lf 15187876425) (lf 15187876425)) (lf 63299281)) (node (node (lf 4973805503337735172) (lf 21246262296) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 16255308313) (lf 55412804) (lf 16255308313) (lf 16255308313)) (node (lf 102039) (lf 27966611516) (lf 102039) (lf 102039)) (lf 67498741)) (node (node (lf 15281266961550) (lf 52465692) (lf 15281266961550) (lf 15281266961550)) (node (lf 66944695) (lf 22048425996) (lf 66944695) (lf 66944695)) (lf 124647) (lf 205077))) (node (node (node (lf 52240007) (lf 210267) (lf 52240007) (lf 52240007)) (node (lf 89647) (lf 7190143030029364) (lf 89647) (lf 89647)) (node (lf 5984586550283113484) (lf 6626913899537428) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 16524545476812)) (node (node (lf 23529857679) (lf 51210292) (lf 23529857679) (lf 23529857679)) (node (lf 25414690453) (lf 33348972656) (lf 25414690453) (lf 25414690453)) (node (lf 14390073069712) (lf 31718955046) (lf 14390073069712) (lf 14390073069712)) (lf 125557)) (node (node (lf 8139287) (lf 8738938850148376) (lf 8139287) (lf 8139287)) (node (lf 50157211) (lf 34418262072) (lf 50157211) (lf 50157211)) (node (lf 17071611154584) (lf 34422194286) (lf 17071611154584) (lf 17071611154584)) (lf 6849983639568037948)) (node (node (lf 84643) (lf 23395327006) (lf 84643) (lf 84643)) (node (lf 11267803901884472) (lf 25269663756) (lf 11267803901884472) (lf 11267803901884472)) (lf 117445) (lf 207141)))) (node (node (node (node (lf 75397) (lf 214327) (lf 75397) (lf 75397)) (node (lf 23532490375) (lf 14589768017950) (lf 23532490375) (lf 23532490375)) (node (lf 30791799493) (lf 8316587332369420) (lf 30791799493) (lf 30791799493)) (lf 65392329)) (node (node (lf 22722978441) (lf 214393) (lf 22722978441) (lf 22722978441)) (node (lf 16380782793894) (lf 8738942876680246) (lf 16380782793894) (lf 16380782793894)) (node (lf 8317833031813260) (lf 22323153956) (lf 8317833031813260) (lf 8317833031813260)) (lf 32409231023)) (node (node (lf 4464137) (lf 66668158) (lf 4464137) (lf 4464137)) (node (lf 25683650215) (lf 58530830) (lf 25683650215) (lf 25683650215)) (node (lf 32939281045) (lf 32793749546) (lf 32939281045) (lf 32939281045)) (lf 17075377121460)) (node (node (lf 29165431433) (lf 21238922268) (lf 29165431433) (lf 29165431433)) (node (lf 32799261) (lf 8313700577454088) (lf 32799261) (lf 32799261)) (node (lf 128723) (lf 17617720998968) (lf 128723) (lf 128723)) (lf 17347443265))) (node (node (node (lf 9703941) (lf 206149) (lf 9703941) (lf 9703941)) (node (lf 20346478020616) (lf 8950047231737896) (lf 20346478020616) (lf 20346478020616)) (node (lf 10890807817) (lf 8386131711779854) (lf 10890807817) (lf 10890807817)) (lf 17073360179368)) (node (node (lf 53288587) (lf 215423) (lf 53288587) (lf 53288587)) (node (lf 48064147) (lf 8740318608402496) (lf 48064147) (lf 48064147)) (node (lf 8389164252632262) (lf 32792176676) (lf 8389164252632262) (lf 8389164252632262)) (lf 15195757137)) (node (node (lf 27955370120) (lf 27686640656) (lf 27955370120) (lf 27955370120)) (node (lf 7664849433) (lf 55397414) (lf 7664849433) (lf 7664849433)) (node (lf 111315) (lf 32795846706) (lf 111315) (lf 111315)) (lf 64868023)) (node (node (lf 7612941) (lf 13218583964700) (lf 7612941) (lf 7612941)) (node (lf 50691767) (lf 8316449356544008) (lf 50691767) (lf 50691767)) (node (lf 48671) (lf 9023445002147920) (lf 48671) (lf 48671)) (lf 34559090880))) (node (node (node (lf 51726981) (lf 203089) (lf 51726981) (lf 51726981)) (node (lf 28595749) (lf 7261198164197422) (lf 28595749) (lf 28595749)) (node (lf 5948486421909898250) (lf 6274520420209684) (lf 5948486421909898250) (lf 5948486421909898250)) (lf 16806894187)) (node (node (lf 27418237572) (lf 83484) (lf 27418237572) (lf 27418237572)) (node (lf 8202250773) (lf 33339535436) (lf 8202250773) (lf 8202250773)) (node (lf 11829656495364112) (lf 9020140561659940) (lf 11829656495364112) (lf 11829656495364112)) (lf 34557254353)) (node (node (lf 28628560531) (lf 23393754136) (lf 28628560531) (lf 28628560531)) (node (lf 50166451) (lf 61980268) (lf 50166451) (lf 50166451)) (node (lf 23374409) (lf 34409087036) (lf 23374409) (lf 23374409)) (lf 33356411)) (node (node (lf 17055261) (lf 17482429013020) (lf 17055261) (lf 17055261)) (node (lf 25683648159) (lf 6907425731921932) (lf 25683648159) (lf 25683648159)) (lf 120515) (lf 211229))) (node (node (node (lf 70153) (lf 197987) (lf 70153) (lf 70153)) (node (lf 14914706987) (lf 7261198969503796) (lf 14914706987) (lf 14914706987)) (node (lf 28105348749) (lf 9019451219403796) (lf 28105348749) (lf 28105348749)) (lf 122479)) (node (node (lf 27824823947) (lf 50415168) (lf 27824823947) (lf 27824823947)) (node (lf 25414683285) (lf 34156379256) (lf 25414683285) (lf 25414683285)) (node (lf 43603) (lf 13078997004326) (lf 43603) (lf 43603)) (lf 16808995381)) (node (node (lf 41759383) (lf 8458288505067544) (lf 41759383) (lf 41759383)) (node (lf 13081980261530) (lf 16795921606716) (lf 13081980261530) (lf 13081980261530)) (node (lf 47643) (lf 14317562916914) (lf 47643) (lf 47643)) (lf 6886012574028586078)) (node (node (lf 84517) (lf 12390744746014) (lf 84517) (lf 84517)) (node (lf 34410429628) (lf 31712139276) (lf 34410429628) (lf 34410429628)) (lf 62245541) (lf 208167)))) (node (node (node (node (lf 75399) (lf 197951) (lf 75399) (lf 75399)) (node (lf 24607805063) (lf 34132786206) (lf 24607805063) (lf 24607805063)) (node (lf 8036082504795268) (lf 9023985631160332) (lf 8036082504795268) (lf 8036082504795268)) (lf 63294153)) (node (node (lf 5921439234722948) (lf 199555) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 91699) (lf 27696602166) (lf 91699) (lf 91699)) (node (lf 106063) (lf 6626366291203108) (lf 106063) (lf 106063)) (lf 34288291535)) (node (node (lf 10876099081) (lf 37763088) (lf 10876099081) (lf 10876099081)) (node (lf 13081309170838) (lf 14525081352212) (lf 13081309170838) (lf 13081309170838)) (node (lf 8599858840176788) (lf 9019454172193834) (lf 8599858840176788) (lf 8599858840176788)) (lf 126583)) (node (node (lf 14863981684872) (lf 44060700) (lf 14863981684872) (lf 14863981684872)) (node (lf 8740695599) (lf 22315813896) (lf 8740695599) (lf 8740695599)) (node (lf 128667) (lf 17624163474488) (lf 128667) (lf 128667)) (lf 17346916977))) (node (node (node (lf 18094597) (lf 214345) (lf 18094597) (lf 18094597)) (node (lf 44388005) (lf 8458428091505704) (lf 44388005) (lf 44388005)) (node (lf 11546532115679240) (lf 22050523156) (lf 11546532115679240) (lf 11546532115679240)) (lf 29152811)) (node (node (lf 72205) (lf 13420736819216) (lf 72205) (lf 72205)) (node (lf 92725) (lf 50395200) (lf 92725) (lf 92725)) (node (lf 8389164117101710) (lf 7330603494040612) (lf 8389164117101710) (lf 8389164117101710)) (lf 25305976986732)) (node (node (lf 40708755) (lf 37812240) (lf 40708755) (lf 40708755)) (node (lf 8739121689) (lf 55403570) (lf 8739121689) (lf 8739121689)) (node (lf 111255) (lf 51415096) (lf 111255) (lf 111255)) (lf 13238136269760600)) (node (node (lf 5119330265992800268) (lf 24460160028) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 25954184879) (lf 6624438924614668) (lf 25954184879) (lf 25954184879)) (lf 58983) (lf 220075))) (node (node (node (lf 10231303) (lf 217429) (lf 10231303) (lf 10231303)) (node (lf 16009741) (lf 28499814446) (lf 16009741) (lf 16009741)) (node (lf 61710027) (lf 23929578516) (lf 61710027) (lf 61710027)) (lf 16806894157)) (node (node (lf 6316367371) (lf 42810398) (lf 6316367371) (lf 6316367371)) (node (lf 15718443541) (lf 32266313806) (lf 15718443541) (lf 15718443541)) (node (lf 32401366729) (lf 9023439096567844) (lf 32401366729) (lf 32401366729)) (lf 30729779)) (node (node (lf 28635902613) (lf 24199063576) (lf 28635902613) (lf 28635902613)) (node (lf 49637035) (lf 67217024) (lf 49637035) (lf 49637035)) (node (lf 23368217) (lf 34411184196) (lf 23368217) (lf 23368217)) (lf 128755)) (node (node (lf 7614993) (lf 65073180) (lf 7614993) (lf 7614993)) (node (lf 8950050333482142) (lf 8314938064915468) (lf 8950050333482142) (lf 8950050333482142)) (lf 100003) (lf 218397))) (node (node (node (lf 4758337232222555140) (lf 209263) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 10633247847109646) (lf 13218331263028) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 29717011141) (lf 16237689073684) (lf 29717011141) (lf 29717011141)) (lf 15195741743)) (node (node (lf 27829018247) (lf 53577292) (lf 27829018247) (lf 27829018247)) (node (lf 12943601780884) (lf 58527752) (lf 12943601780884) (lf 12943601780884)) (node (lf 108179) (lf 6697972254930982) (lf 108179) (lf 108179)) (lf 16807930421)) (node (node (lf 48049811) (lf 14588962711576) (lf 48049811) (lf 48049811)) (node (lf 17205148865690) (lf 16795923703876) (lf 17205148865690) (lf 17205148865690)) (node (lf 38427) (lf 8316454993688626) (lf 38427) (lf 38427)) (lf 6885977045520137278)) (node (node (lf 30783394469) (lf 8949358694788126) (lf 30783394469) (lf 30783394469)) (node (lf 35395) (lf 6626912825795596) (lf 35395) (lf 35395)) (lf 29150759) (lf 212269)))) (node (node (node (node (lf 83595) (lf 213313) (lf 83595) (lf 83595)) (node (lf 8104385361822854) (lf 8456229068233768) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 20746823) (lf 8385307078052878) (lf 20746823) (lf 20746823)) (lf 60134057)) (node (node (lf 7048439728771716) (lf 213919) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 10774258872239122) (lf 47773750) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 6020685853485732878) (lf 23933772836) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 8953355324476622)) (node (node (lf 28089589389) (lf 22586347536) (lf 28089589389) (lf 28089589389)) (node (lf 16930540702870) (lf 58542116) (lf 16930540702870) (lf 16930540702870)) (node (lf 61017) (lf 8316453919946794) (lf 61017) (lf 61017)) (lf 65400563)) (node (node (lf 8141339) (lf 14179586563100) (lf 8141339) (lf 8141339)) (node (lf 17062723119) (lf 25268615176) (lf 17062723119) (lf 17062723119)) (node (lf 24422941) (lf 8598068753628220) (lf 24422941) (lf 24422941)) (lf 34560930545))) (node (node (node (lf 39129733) (lf 212301) (lf 39129733) (lf 39129733)) (node (lf 87595) (lf 33330098216) (lf 87595) (lf 87595)) (node (lf 54891205) (lf 6696320571557908) (lf 54891205) (lf 54891205)) (lf 62248619)) (node (node (lf 4830534739116168196) (lf 51191824) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 15718443571) (lf 27432884296) (lf 15718443571) (lf 15718443571)) (node (lf 10892384785) (lf 12941289091108) (lf 10892384785) (lf 10892384785)) (lf 63299309)) (node (node (lf 7121154581) (lf 13214557419544) (lf 7121154581) (lf 7121154581)) (node (lf 16255314457) (lf 55408700) (lf 16255314457) (lf 16255314457)) (node (lf 114375) (lf 64022584) (lf 114375) (lf 114375)) (lf 13238136269746232)) (node (node (lf 25677346447) (lf 16518473613340) (lf 25677346447) (lf 25677346447)) (node (lf 34276212399) (lf 8595176093132812) (lf 34276212399) (lf 34276212399)) (lf 124645) (lf 206089))) (node (node (node (lf 43848327) (lf 213335) (lf 43848327) (lf 43848327)) (node (lf 20623907112972) (lf 34136980526) (lf 20623907112972) (lf 20623907112972)) (node (lf 105037) (lf 31982672916) (lf 105037) (lf 105037)) (lf 32408721101)) (node (node (lf 27821153931) (lf 51204136) (lf 27821153931) (lf 27821153931)) (node (lf 15717386773) (lf 32267886676) (lf 15717386773) (lf 15717386773)) (node (lf 28105347729) (lf 43544614) (lf 28105347729) (lf 28105347729)) (lf 65924851)) (node (node (lf 14592728181394) (lf 8738251655375896) (lf 14592728181394) (lf 14592728181394)) (node (lf 65895083) (lf 16797529598002) (lf 65895083) (lf 65895083)) (node (lf 56994457) (lf 32005741676) (lf 56994457) (lf 56994457)) (lf 16807942717)) (node (node (lf 18979) (lf 17486992433180) (lf 18979) (lf 18979)) (node (lf 17070649) (lf 6696731814679564) (lf 17070649) (lf 17070649)) (lf 30722629) (lf 215327))) (node (node (node (lf 27015844487) (lf 216433) (lf 27015844487) (lf 27015844487)) (node (lf 32123999911) (lf 27696077876) (lf 32123999911) (lf 32123999911)) (node (lf 29717011085) (lf 8316450967156756) (lf 29717011085) (lf 29717011085)) (lf 34288819947)) (node (node (lf 7259957204161670) (lf 55674452) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 16792832788628) (lf 55384076) (lf 16792832788628) (lf 16792832788628)) (node (lf 6128138514200037396) (lf 23935345706) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 33484564149)) (node (node (lf 6414433838244998) (lf 34131213336) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8740170269) (lf 5990982246471688) (lf 8740170269) (lf 8740170269)) (node (lf 113363) (lf 9023990731434034) (lf 113363) (lf 113363)) (lf 9024756340350174)) (node (node (lf 8034428933981316) (lf 8738939655454750) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 104131) (lf 12938067865612) (lf 104131) (lf 104131)) (lf 118439) (lf 219439))))) (node (node (node (node (node (lf 4650039322884967428) (lf 220469) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 5299825134215644166) (lf 27690310686) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 5840189336935760900) (lf 8316449893414924) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 65397479)) (node (node (lf 27015844485) (lf 203659) (lf 27015844485) (lf 27015844485)) (node (lf 32128196263) (lf 47249460) (lf 32128196263) (lf 32128196263)) (node (lf 31867640461) (lf 8317825356701716) (lf 31867640461) (lf 31867640461)) (lf 32409243311)) (node (node (lf 2285640201) (lf 83580) (lf 2285640201) (lf 2285640201)) (node (lf 8470160935) (lf 16795909023756) (lf 8470160935) (lf 8470160935)) (node (lf 32940337813) (lf 27961892906) (lf 32940337813) (lf 32940337813)) (lf 32943483573)) (node (node (lf 14955017) (lf 13215362726940) (lf 14955017) (lf 14955017)) (node (lf 16017949) (lf 19094576136) (lf 16017949) (lf 16017949)) (node (lf 128735) (lf 16243326221368) (lf 128735) (lf 128735)) (lf 131713))) (node (node (node (lf 68101) (lf 198981) (lf 68101) (lf 68101)) (node (lf 5513169417) (lf 25813876776) (lf 5513169417) (lf 5513169417)) (node (lf 54365831) (lf 31712663566) (lf 54365831) (lf 54365831)) (lf 17074702895304)) (node (node (lf 53287563) (lf 210303) (lf 53287563) (lf 53287563)) (node (lf 47539859) (lf 27699223616) (lf 47539859) (lf 47539859)) (node (lf 32132931215) (lf 27960320036) (lf 32132931215) (lf 32132931215)) (lf 8953285932850350)) (node (node (lf 14313150027912) (lf 26881331216) (lf 14313150027912) (lf 14313150027912)) (node (lf 8739122729) (lf 16247770109988) (lf 8739122729) (lf 8739122729)) (node (lf 36375) (lf 46690354) (lf 36375) (lf 36375)) (lf 64874167)) (node (node (lf 79507) (lf 14592710305820) (lf 79507) (lf 79507)) (node (lf 17062190623) (lf 16236078460936) (lf 17062190623) (lf 17062190623)) (node (lf 58042572) (lf 9023442317793340) (lf 58042572) (lf 58042572)) (lf 34560667840))) (node (node (node (lf 51714693) (lf 215375) (lf 51714693) (lf 51714693)) (node (lf 16103756350602) (lf 7471479764576302) (lf 16103756350602) (lf 16103756350602)) (node (lf 7614145052117128) (lf 9018489146722324) (lf 7614145052117128) (lf 7614145052117128)) (lf 61707947)) (node (node (lf 14038137640068) (lf 20433634840) (lf 14038137640068) (lf 14038137640068)) (node (lf 15717393957) (lf 34143796296) (lf 15717393957) (lf 15717393957)) (node (lf 10891858449) (lf 17614231334948) (lf 10891858449) (lf 10891858449)) (lf 34557255377)) (node (node (lf 4974933052512019460) (lf 22588444696) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 5622748059043647512) (lf 55418960) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 126615) (lf 31724722236) (lf 126615) (lf 126615)) (lf 65399513)) (node (node (lf 7824008685366414) (lf 53516316) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 50159263) (lf 11288799365132) (lf 50159263) (lf 50159263)) (lf 118467) (lf 206101))) (node (node (node (lf 43855495) (lf 212315) (lf 43855495) (lf 43855495)) (node (lf 8468059687) (lf 24474840116) (lf 8468059687) (lf 8468059687)) (node (lf 5984586550283110412) (lf 7330601346556948) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 32274502860)) (node (node (lf 27824824975) (lf 47793718) (lf 27824824975) (lf 27824824975)) (node (lf 24340417173) (lf 62978160) (lf 24340417173) (lf 24340417173)) (node (lf 16520780028048) (lf 31987391526) (lf 16520780028048) (lf 16520780028048)) (lf 16271074901)) (node (node (lf 14430743) (lf 13214573166616) (lf 14430743) (lf 14430743)) (node (lf 65896107) (lf 13081955302460) (lf 65896107) (lf 65896107)) (node (lf 47699) (lf 34423767156) (lf 47699) (lf 47699)) (lf 6849983638762731580)) (node (node (lf 85667) (lf 7471477617092638) (lf 85667) (lf 85667)) (node (lf 34544647869) (lf 25538100236) (lf 34544647869) (lf 34544647869)) (lf 117413) (lf 197927)))) (node (node (node (node (lf 83589) (lf 219447) (lf 83589) (lf 83589)) (node (lf 31050257063) (lf 32253730846) (lf 31050257063) (lf 31050257063)) (node (lf 28641168005) (lf 9021511729979404) (lf 28641168005) (lf 28641168005)) (lf 65392297)) (node (node (lf 27017945737) (lf 215971) (lf 27017945737) (lf 27017945737)) (node (lf 16378768215182) (lf 13218599698486) (lf 16378768215182) (lf 16378768215182)) (node (lf 8318658068976780) (lf 6626091413294116) (lf 8318658068976780) (lf 8318658068976780)) (lf 34288293583)) (node (node (lf 10876100105) (lf 66684542) (lf 10876100105) (lf 10876100105)) (node (lf 24608853655) (lf 16247764342798) (lf 24608853655) (lf 24608853655)) (node (lf 8600134121530564) (lf 34404368426) (lf 8600134121530564) (lf 8600134121530564)) (lf 8742593090398388)) (node (node (lf 20574709896) (lf 17475986537500) (lf 20574709896) (lf 20574709896)) (node (lf 50690741) (lf 22047377416) (lf 50690741) (lf 50690741)) (node (lf 108187) (lf 16245742149688) (lf 108187) (lf 108187)) (lf 17347441265))) (node (node (node (lf 18092549) (lf 209221) (lf 18092549) (lf 18092549)) (node (lf 20348492073992) (lf 26887622696) (lf 20348492073992) (lf 20348492073992)) (node (lf 11546532115680324) (lf 16374323245070) (lf 11546532115680324) (lf 11546532115680324)) (lf 17074702880936)) (node (node (lf 44906123) (lf 217471) (lf 44906123) (lf 44906123)) (node (lf 63794867) (lf 14594331420736) (lf 63794867) (lf 63794867)) (node (lf 7825252091006094) (lf 34402795556) (lf 7825252091006094) (lf 7825252091006094)) (lf 17343766097)) (node (node (lf 75283) (lf 28491950096) (lf 75283) (lf 75283)) (node (lf 16255315497) (lf 58543142) (lf 16255315497) (lf 16255315497)) (node (lf 114393) (lf 34406465586) (lf 114393) (lf 114393)) (lf 8953906156129462)) (node (node (lf 16005653) (lf 14592978742300) (lf 16005653) (lf 16005653)) (node (lf 50691759) (lf 9020136803563528) (lf 50691759) (lf 50691759)) (node (lf 114383) (lf 9023994757965904) (lf 114383) (lf 114383)) (lf 197891))) (node (node (node (lf 6907426824589445) (lf 211285) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 16012813) (lf 25815449646) (lf 16012813) (lf 16012813)) (node (lf 54368971) (lf 11702189970452) (lf 54368971) (lf 54368971)) (lf 32823915)) (node (node (lf 73231) (lf 34332) (lf 73231) (lf 73231)) (node (lf 15719494197) (lf 53540940) (lf 15719494197) (lf 15719494197)) (node (lf 28105874121) (lf 8316590553594916) (lf 28105874121) (lf 28105874121)) (lf 67494609)) (node (node (lf 28635900563) (lf 11977622576152) (lf 28635900563) (lf 28635900563)) (node (lf 50166443) (lf 62498414) (lf 50166443) (lf 50166443)) (node (lf 31765077) (lf 31725246526) (lf 31765077) (lf 31765077)) (lf 66975475)) (node (node (lf 8139281) (lf 55617564) (lf 8139281) (lf 8139281)) (node (lf 34275684015) (lf 8314800625960972) (lf 34275684015) (lf 34275684015)) (lf 120483) (lf 212253))) (node (node (node (lf 9808650761) (lf 202083) (lf 9808650761) (lf 9808650761)) (node (lf 14910510607) (lf 7472305203609652) (lf 14910510607) (lf 14910510607)) (node (lf 31863445189) (lf 12939141607444) (lf 31863445189) (lf 31863445189)) (lf 17075330667)) (node (node (lf 27829018251) (lf 51216448) (lf 27829018251) (lf 27829018251)) (node (lf 32932981413) (lf 66649212) (lf 32932981413) (lf 32932981413)) (node (lf 109267) (lf 14315952304166) (lf 109267) (lf 109267)) (lf 16271067733)) (node (node (lf 40185479) (lf 14039206893592) (lf 40185479) (lf 40185479)) (node (lf 17205419926698) (lf 17622165946428) (lf 17205419926698) (lf 17205419926698)) (node (lf 42571) (lf 16241715605554) (lf 42571) (lf 42571)) (lf 6886012574028577854)) (node (node (lf 13914661) (lf 6767927609027614) (lf 13914661) (lf 13914661)) (node (lf 34410429628) (lf 31980575756) (lf 34410429628) (lf 34410429628)) (lf 64342725) (lf 214313)))) (node (node (node (node (lf 83591) (lf 201023) (lf 83591) (lf 83591)) (node (lf 31052357287) (lf 17063669198878) (lf 31052357287) (lf 31052357287)) (node (lf 8036632260609156) (lf 22048950286) (lf 8036632260609156) (lf 8036632260609156)) (lf 63294121)) (node (node (lf 7048438653193348) (lf 201607) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 15449483827) (lf 28501911606) (lf 15449483827) (lf 15449483827)) (node (lf 14919441935) (lf 6696735035905060) (lf 14919441935) (lf 14919441935)) (lf 34288291503)) (node (node (lf 21242381) (lf 17061789054992) (lf 21242381) (lf 21242381)) (node (lf 16930540709030) (lf 16246155302932) (lf 16930540709030) (lf 16930540709030)) (node (lf 8600133718083732) (lf 16790399774762) (lf 8600133718083732) (lf 8600133718083732)) (lf 33354359)) (node (node (lf 29031214216) (lf 17065010286620) (lf 29031214216) (lf 29031214216)) (node (lf 8740695583) (lf 6626087655197704) (lf 8740695583) (lf 8740695583)) (node (lf 8811378329097370) (lf 17624968783928) (lf 8811378329097370) (lf 8811378329097370)) (lf 17346916929))) (node (node (node (lf 18098693) (lf 216393) (lf 18098693) (lf 18098693)) (node (lf 44387977) (lf 8951009304419368) (lf 44387977) (lf 44387977)) (node (lf 52793029) (lf 6274108103346196) (lf 52793029) (lf 52793029)) (lf 62773995)) (node (node (lf 7610893) (lf 26210220048) (lf 7610893) (lf 7610893)) (node (lf 8202250803) (lf 34141699136) (lf 8202250803) (lf 8202250803)) (node (lf 107089) (lf 8315765919867940) (lf 107089) (lf 107089)) (lf 12956660217206864)) (node (node (lf 47000211) (lf 34129116176) (lf 47000211) (lf 47000211)) (node (lf 16257413685) (lf 58549298) (lf 16257413685) (lf 16257413685)) (node (lf 108231) (lf 54566968) (lf 108231) (lf 108231)) (lf 13238136269760568)) (node (node (lf 81439) (lf 14182002491420) (lf 81439) (lf 81439)) (node (lf 25954184863) (lf 19900934156) (lf 25954184863) (lf 25954184863)) (lf 6381115388755739682) (lf 198921))) (node (node (node (lf 18632199) (lf 218453) (lf 18632199) (lf 18632199)) (node (lf 28604965) (lf 32257925166) (lf 28604965) (lf 28604965)) (node (lf 54367883) (lf 38826004) (lf 54367883) (lf 54367883)) (lf 32825965)) (node (node (lf 10615537167) (lf 51199006) (lf 10615537167) (lf 10615537167)) (node (lf 8201194005) (lf 33340059726) (lf 8201194005) (lf 8201194005)) (node (lf 28105872017) (lf 9023988852385828) (lf 28105872017) (lf 28105872017)) (lf 64875251)) (node (node (lf 28635900549) (lf 8738114216421400) (lf 28635900549) (lf 28635900549)) (node (lf 49637019) (lf 67223168) (lf 49637019) (lf 49637019)) (node (lf 31765017) (lf 31729965136) (lf 31765017) (lf 31765017)) (lf 128747)) (node (node (lf 17054233) (lf 63516) (lf 17054233) (lf 17054233)) (node (lf 98881) (lf 8385306809617420) (lf 98881) (lf 98881)) (lf 8530729332999330) (lf 220445))) (node (node (node (lf 4758337233296296964) (lf 211313) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 10633247847107598) (lf 26890768436) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 31864494789) (lf 16787446984724) (lf 31864494789) (lf 31864494789)) (lf 17074804303)) (node (node (lf 27829026447) (lf 54085198) (lf 27829026447) (lf 27829026447)) (node (lf 16792832795812) (lf 14525078206472) (lf 16792832795812) (lf 16792832795812)) (node (lf 109141) (lf 8316453383075878) (lf 109141) (lf 109141)) (lf 6705586425683814452)) (node (node (lf 41758343) (lf 32252157976) (lf 41758343) (lf 41758343)) (node (lf 17205417301146) (lf 16799283079276) (lf 17205417301146) (lf 17205417301146)) (node (lf 63003) (lf 8597929972496434) (lf 63003) (lf 63003)) (lf 34560929471)) (node (node (lf 12392097727620) (lf 7190827272011806) (lf 12392097727620) (lf 12392097727620)) (node (lf 38467) (lf 6697281570497548) (lf 38467) (lf 38467)) (lf 122599) (lf 216365)))) (node (node (node (node (lf 99979) (lf 215361) (lf 99979) (lf 99979)) (node (lf 8104935117636742) (lf 8948810281147432) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 27038279) (lf 22854259726) (lf 27038279) (lf 27038279)) (lf 65397449)) (node (node (lf 71179) (lf 215421) (lf 71179) (lf 71179)) (node (lf 10774259140674578) (lf 34139077686) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 6020685853485730830) (lf 43020324) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 8953355324476590)) (node (node (lf 28089589385) (lf 23391656976) (lf 28089589385) (lf 28089589385)) (node (lf 8739122741) (lf 15348377084964) (lf 8739122741) (lf 8739122741)) (node (lf 45591) (lf 8386822664648746) (lf 45591) (lf 45591)) (lf 66974455)) (node (node (lf 7616011) (lf 45636636) (lf 7616011) (lf 7616011)) (node (lf 17062723103) (lf 27952979976) (lf 17062723103) (lf 17062723103)) (node (lf 32815693) (lf 9020693538703420) (lf 32815693) (lf 32815693)) (lf 34560930497))) (node (node (node (lf 43324037) (lf 215373) (lf 43324037) (lf 43324037)) (node (lf 10492233332311050) (lf 44103720) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 56988357) (lf 7329639273875476) (lf 56988357) (lf 56988357)) (lf 65920747)) (node (node (lf 27552717451) (lf 26212317208) (lf 27552717451) (lf 27552717451)) (node (lf 8201201189) (lf 27701320776) (lf 8201201189) (lf 8201201189)) (node (lf 15187877449) (lf 13078728568868) (lf 15187877449) (lf 15187877449)) (lf 34557255405)) (node (node (lf 11416121877) (lf 14588952197144) (lf 11416121877) (lf 11416121877)) (node (lf 8739115545) (lf 58554428) (lf 8739115545) (lf 8739115545)) (node (lf 126687) (lf 67174456) (lf 126687) (lf 126687)) (lf 13238136269221944)) (node (node (lf 15277104901262) (lf 17068231524380) (lf 15277104901262) (lf 15277104901262)) (node (lf 34276212383) (lf 9017388561344524) (lf 34276212383) (lf 34276212383)) (lf 117443) (lf 208137))) (node (node (node (lf 52236935) (lf 214359) (lf 52236935) (lf 52236935)) (node (lf 20630354285580) (lf 16516060864558) (lf 20630354285580) (lf 20630354285580)) (node (lf 14649952781) (lf 32787982356) (lf 14649952781) (lf 14649952781)) (lf 32408718029)) (node (node (lf 21378702983) (lf 45696558) (lf 21378702983) (lf 21378702983)) (node (lf 5552520258781471764) (lf 33341632596) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 32401365649) (lf 25276479526) (lf 32401365649) (lf 32401365649)) (lf 64874163)) (node (node (lf 7471476828873860) (lf 12527378394136) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 50161323) (lf 17622163324978) (lf 50161323) (lf 50161323)) (node (lf 65385161) (lf 32811051116) (lf 65385161) (lf 65385161)) (lf 6849983639570143324)) (node (node (lf 20003) (lf 6415121812836382) (lf 20003) (lf 20003)) (node (lf 17331157561) (lf 8315212942824460) (lf 17331157561) (lf 17331157561)) (lf 26511909) (lf 217375))) (node (node (node (lf 22722974343) (lf 218023) (lf 22722974343) (lf 22722974343)) (node (lf 25681548943) (lf 14180403944500) (lf 25681548943) (lf 25681548943)) (node (lf 31864494733) (lf 8597925945964564) (lf 31864494733) (lf 31864494733)) (lf 32409245391)) (node (node (lf 7259959083474570) (lf 62998128) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 93751) (lf 58529804) (lf 93751) (lf 93751)) (node (lf 6128983214411523092) (lf 44593194) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 32947153589)) (node (node (lf 78361) (lf 16513108074520) (lf 78361) (lf 78361)) (node (lf 16794286645) (lf 18826139656) (lf 16794286645) (lf 16794286645)) (node (lf 113355) (lf 16243057784888) (lf 113355) (lf 113355)) (lf 9024756340341950)) (node (node (lf 15692243223684) (lf 13215378472990) (lf 15692243223684) (lf 15692243223684)) (node (lf 100933) (lf 13075507343372) (lf 100933) (lf 100933)) (lf 62770887) (lf 197939))))) (node (node (node (node (node (lf 69253) (lf 210231) (lf 69253) (lf 69253)) (node (lf 5299825683971458054) (lf 28495620126) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 28642218693) (lf 8597924872222732) (lf 28642218693) (lf 28642218693)) (lf 63295177)) (node (node (lf 22722974341) (lf 211321) (lf 22722974341) (lf 22722974341)) (node (lf 32123997839) (lf 34138553396) (lf 32123997839) (lf 32123997839)) (node (lf 8318658068976836) (lf 8601224480872468) (lf 8318658068976836) (lf 8318658068976836)) (lf 34288819919)) (node (node (lf 4464141) (lf 99964) (lf 4464141) (lf 4464141)) (node (lf 5588619561984091158) (lf 17622153363468) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 29718055573) (lf 31720003626) (lf 29718055573) (lf 29718055573)) (lf 17075377129684)) (node (node (lf 5047131659050690568) (lf 14039999593500) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 32799285) (lf 6624438387743752) (lf 32799285) (lf 32799285)) (node (lf 114331) (lf 16380765699128) (lf 114331) (lf 114331)) (lf 17347443321))) (node (node (node (lf 3412485) (lf 200005) (lf 3412485) (lf 3412485)) (node (lf 7661178377) (lf 8738940997632040) (lf 7661178377) (lf 7661178377)) (node (lf 8106588688450694) (lf 31981100046) (lf 8106588688450694) (lf 8106588688450694)) (lf 17074702895272)) (node (node (lf 40705675) (lf 211867) (lf 40705675) (lf 40705675)) (node (lf 63793843) (lf 14182014557248) (lf 63793843) (lf 63793843)) (node (lf 27836386959) (lf 31718430756) (lf 27836386959) (lf 27836386959)) (lf 123505)) (node (node (lf 27955371148) (lf 27418204176) (lf 27955371148) (lf 27955371148)) (node (lf 8739122713) (lf 16797525927972) (lf 8739122713) (lf 8739122713)) (node (lf 60951) (lf 25279625266) (lf 60951) (lf 60951)) (lf 66973415)) (node (node (lf 79499) (lf 47212572) (lf 79499) (lf 79499)) (node (lf 11193036840655902) (lf 17610473238536) (lf 11193036840655902) (lf 11193036840655902)) (node (lf 48719) (lf 9023579756747836) (lf 48719) (lf 48719)) (lf 34560663744))) (node (node (node (lf 43330181) (lf 216399) (lf 43330181) (lf 43330181)) (node (lf 16012837) (lf 24204830766) (lf 16012837) (lf 16012837)) (node (lf 104011) (lf 22318959636) (lf 104011) (lf 104011)) (lf 8812479994762410)) (node (node (lf 27418237578) (lf 26222821404) (lf 27418237578) (lf 27418237578)) (node (lf 15717393941) (lf 28507678796) (lf 15717393941) (lf 15717393941)) (node (lf 15187876369) (lf 8316453114640420) (lf 15187876369) (lf 15187876369)) (lf 67494637)) (node (node (lf 4974933053049678340) (lf 6345164579691544) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 5624718865320142872) (lf 58564688) (lf 5624718865320142872) (lf 5624718865320142872)) (node (lf 8670640303869078) (lf 31993158716) (lf 8670640303869078) (lf 8670640303869078)) (lf 67498713)) (node (node (lf 8141337) (lf 17069842143260) (lf 8141337) (lf 8141337)) (node (lf 66944687) (lf 6625950753114124) (lf 66944687) (lf 66944687)) (lf 118435) (lf 214297))) (node (node (node (lf 52252295) (lf 207763) (lf 52252295) (lf 52252295)) (node (lf 6319525391) (lf 8738255413472308) (lf 6319525391) (lf 6319525391)) (node (lf 28105348805) (lf 8315763772384276) (lf 28105348805) (lf 28105348805)) (lf 31871060172)) (node (node (lf 27829019279) (lf 51211318) (lf 27829019279) (lf 27829019279)) (node (lf 32930883237) (lf 34154282096) (lf 32930883237) (lf 32930883237)) (node (lf 16520780026000) (lf 34403319846) (lf 16520780026000) (lf 16520780026000)) (lf 16807945813)) (node (node (lf 14433815) (lf 26883428376) (lf 14433815) (lf 14433815)) (node (lf 47011483) (lf 14526165583932) (lf 47011483) (lf 47011483)) (node (lf 47691) (lf 12943168139314) (lf 47691) (lf 47691)) (lf 130687)) (node (node (lf 87715) (lf 24200636446) (lf 87715) (lf 87715)) (node (lf 50691260) (lf 26343409676) (lf 50691260) (lf 50691260)) (lf 64346853) (lf 200999)))) (node (node (node (node (lf 99973) (lf 198969) (lf 99973) (lf 99973)) (node (lf 24606232199) (lf 33327476766) (lf 24606232199) (lf 24606232199)) (node (lf 30791801541) (lf 8390117173024780) (lf 30791801541) (lf 30791801541)) (lf 60658345)) (node (node (lf 27022140041) (lf 217465) (lf 27022140041) (lf 27022140041)) (node (lf 16380782793870) (lf 26891292726) (lf 16380782793870) (lf 16380782793870)) (node (lf 8318657665534092) (lf 8596416264948772) (lf 8318657665534092) (lf 8318657665534092)) (lf 34288293551)) (node (node (lf 21242383) (lf 20438855696) (lf 21242383) (lf 21242383)) (node (lf 25683644055) (lf 16385203297294) (lf 25683644055) (lf 25683644055)) (node (lf 7755433910044820) (lf 12254898578474) (lf 7755433910044820) (lf 7755433910044820)) (lf 16868812368052)) (node (node (lf 14863981684872) (lf 12529507520540) (lf 14863981684872) (lf 14863981684872)) (node (lf 50428596) (lf 6625950216243208) (lf 50428596) (lf 50428596)) (node (lf 128715) (lf 16799258171448) (lf 128715) (lf 128715)) (lf 17347441217))) (node (node (node (lf 5511685) (lf 211273) (lf 5511685) (lf 5511685)) (node (lf 20348492072968) (lf 27424495656) (lf 20348492072968) (lf 20348492072968)) (node (lf 5911824443228325896) (lf 8316450161850382) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 17074702356648)) (node (node (lf 53302923) (lf 219519) (lf 53302923) (lf 53302923)) (node (lf 63792787) (lf 32262643776) (lf 63792787) (lf 63792787)) (node (lf 8389164252632206) (lf 12254093272100) (lf 8389164252632206) (lf 8389164252632206)) (lf 17343765073)) (node (node (lf 13380115) (lf 32250060816) (lf 13380115) (lf 13380115)) (node (lf 16255315481) (lf 55399466) (lf 16255315481) (lf 16255315481)) (node (lf 111303) (lf 49313848) (lf 111303) (lf 111303)) (lf 127609)) (node (node (lf 16005645) (lf 47737884) (lf 16005645) (lf 16005645)) (node (lf 50691743) (lf 9021511193108488) (lf 50691743) (lf 50691743)) (node (lf 130783) (lf 9023586199198828) (lf 130783) (lf 130783)) (lf 203659))) (node (node (node (lf 3936775) (lf 212309) (lf 3936775) (lf 3936775)) (node (lf 28604971) (lf 26889195566) (lf 28604971) (lf 28604971)) (node (lf 61709003) (lf 8315214016566292) (lf 61709003) (lf 61709003)) (lf 16806894181)) (node (node (lf 10611335695) (lf 99868) (lf 10611335695) (lf 10611335695)) (node (lf 7664323093) (lf 34144844876) (lf 7664323093) (lf 7664323093)) (node (lf 32401366733) (lf 8317827504185380) (lf 32401366733) (lf 32401366733)) (lf 17624595028176)) (node (node (lf 24333593221) (lf 6415945641256984) (lf 24333593221) (lf 24333593221)) (node (lf 50166427) (lf 62504558) (lf 50166427) (lf 50166427)) (node (lf 23374361) (lf 32798992446) (lf 23374361) (lf 23374361)) (lf 66975467)) (node (node (lf 17055257) (lf 28486707228) (lf 17055257) (lf 17055257)) (node (lf 34275683999) (lf 9018488072980492) (lf 34275683999) (lf 34275683999)) (lf 124611) (lf 215325))) (node (node (node (lf 9808654857) (lf 207203) (lf 9808654857) (lf 9808654857)) (node (lf 14914706983) (lf 25817022516) (lf 14914706983) (lf 14914706983)) (node (lf 27567950477) (lf 13076581085204) (lf 27567950477) (lf 27567950477)) (lf 17075330639)) (node (node (lf 23529856647) (lf 16518897262656) (lf 23529856647) (lf 23529856647)) (node (lf 32932981397) (lf 17488066181240) (lf 32932981397) (lf 32932981397)) (node (lf 108227) (lf 16377544470566) (lf 108227) (lf 108227)) (lf 16271059509)) (node (node (lf 48050839) (lf 27688737816) (lf 48050839) (lf 48050839)) (node (lf 17205419926682) (lf 16385215880254) (lf 17205419926682) (lf 17205419926682)) (node (lf 63059) (lf 16791473516594) (lf 63059) (lf 63059)) (lf 6886012574026480702)) (node (node (lf 5263726380768838660) (lf 24469072926) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 67207870) (lf 32785885196) (lf 67207870) (lf 67207870)) (lf 64342693) (lf 216361)))) (node (node (node (node (lf 99975) (lf 209815) (lf 99975) (lf 99975)) (node (lf 6415535501558918) (lf 7259960408300584) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8036632797480068) (lf 8314800894396430) (lf 8036632797480068) (lf 8036632797480068)) (lf 65391305)) (node (node (lf 7048439726935172) (lf 211325) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 10774259140945442) (lf 32260022326) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 6020685853485732934) (lf 8315216164049956) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 32138698415)) (node (node (lf 21242377) (lf 17474107488272) (lf 21242377) (lf 21242377)) (node (lf 16930540709014) (lf 16795911120916) (lf 16930540709014) (lf 16930540709014)) (node (lf 45651) (lf 17615036641322) (lf 45651) (lf 45651)) (lf 31780407)) (node (node (lf 29031213192) (lf 12392873352220) (lf 29031213192) (lf 29031213192)) (node (lf 17062723127) (lf 22852686856) (lf 17062723127) (lf 17062723127)) (node (lf 24422989) (lf 8316593774820412) (lf 24422989) (lf 24422989)) (lf 17346912833))) (node (node (node (lf 18106885) (lf 203083) (lf 18106885) (lf 18106885)) (node (lf 44386953) (lf 28498241576) (lf 44386953) (lf 44386953)) (node (lf 54891207) (lf 11289873106964) (lf 54891207) (lf 54891207)) (lf 65919723)) (node (node (lf 20193805) (lf 13426105548816) (lf 20193805) (lf 20193805)) (node (lf 7664330277) (lf 16518476783680) (lf 7664330277) (lf 7664330277)) (node (lf 10892384841) (lf 8597240898675748) (lf 10892384841) (lf 10892384841)) (lf 25305976986704)) (node (node (lf 7400970914441363) (lf 11977602119704) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 7664325145) (lf 108088) (lf 7664325145) (lf 7664325145)) (node (lf 126675) (lf 61921336) (lf 126675) (lf 126675)) (lf 6777925770117427256)) (node (node (lf 16530959) (lf 14594320924700) (lf 16530959) (lf 16530959)) (node (lf 34276212407) (lf 8313701114325004) (lf 34276212407) (lf 34276212407)) (lf 118501) (lf 200969))) (node (node (node (lf 37556871) (lf 221525) (lf 37556871) (lf 37556871)) (node (lf 28592653) (lf 33331671086) (lf 28592653) (lf 28592653)) (node (lf 61707915) (lf 25271760916) (lf 61707915) (lf 61707915)) (lf 29678157)) (node (node (lf 21378702987) (lf 13426111840296) (lf 21378702987) (lf 21378702987)) (node (lf 15719492133) (lf 54065230) (lf 15719492133) (lf 15719492133)) (node (lf 32401366673) (lf 22860551206) (lf 32401366673) (lf 32401366673)) (lf 65923827)) (node (node (lf 12389946041476) (lf 6767926803721240) (lf 12389946041476) (lf 12389946041476)) (node (lf 65895091) (lf 29977243698) (lf 65895091) (lf 65895091)) (node (lf 56994505) (lf 31998401616) (lf 56994505) (lf 56994505)) (lf 17346914925)) (node (node (lf 17054225) (lf 66649116) (lf 17054225) (lf 17054225)) (node (lf 17071677) (lf 22853735436) (lf 17071677) (lf 17071677)) (lf 28625477) (lf 210207))) (node (node (node (lf 20573393543) (lf 213361) (lf 20573393543) (lf 20573393543)) (node (lf 25681548967) (lf 27427641396) (lf 25681548967) (lf 25681548967)) (node (lf 28105345677) (lf 17612083851284) (lf 28105345677) (lf 28105345677)) (lf 17074789935)) (node (node (lf 6132957785691270) (lf 54101582) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 16792832795796) (lf 14519710525452) (lf 16792832795796) (lf 16792832795796)) (node (lf 15725791765) (lf 8386822127777830) (lf 15725791765) (lf 15725791765)) (lf 6705727163172169780)) (node (node (lf 48053911) (lf 33325903896) (lf 48053911) (lf 48053911)) (node (lf 96829) (lf 17624188387438) (lf 96829) (lf 96829)) (node (lf 6237280849675981850) (lf 9020142440708146) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 34560925375)) (node (node (lf 15692244011682) (lf 7472302250819614) (lf 15692244011682) (lf 15692244011682)) (node (lf 101059) (lf 8315762698642444) (lf 101059) (lf 101059)) (lf 126695) (lf 215343)))) (node (node (node (node (lf 83603) (lf 217409) (lf 83603) (lf 83603)) (node (lf 8104935922943110) (lf 24203257896) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 54366919) (lf 37253134) (lf 54366919) (lf 54366919)) (lf 65397417)) (node (node (lf 37558923) (lf 217469) (lf 37558923) (lf 37558923)) (node (lf 48065203) (lf 17479207811126) (lf 48065203) (lf 48065203)) (node (lf 6020685853350202382) (lf 25275955236) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 8460704723606702)) (node (node (lf 28089588361) (lf 24196966416) (lf 28089588361) (lf 28089588361)) (node (lf 7664855593) (lf 28362960932) (lf 7664855593) (lf 7664855593)) (node (lf 42567) (lf 9020141366966314) (lf 42567) (lf 42567)) (lf 65400551)) (node (node (lf 41760403) (lf 17478134029340) (lf 41760403) (lf 41760403)) (node (lf 8470158879) (lf 31711090696) (lf 8470158879) (lf 8470158879)) (node (lf 24418845) (lf 8317830725410876) (lf 24418845) (lf 24418845)) (lf 34560926401))) (node (node (node (lf 51712645) (lf 216397) (lf 51712645) (lf 51712645)) (node (lf 45962891) (lf 34135407656) (lf 45962891) (lf 45962891)) (node (lf 52791945) (lf 8314801699702804) (lf 52791945) (lf 52791945)) (lf 62772939)) (node (node (lf 27552717445) (lf 13426107645976) (lf 27552717445) (lf 27552717445)) (node (lf 8201201173) (lf 28506630216) (lf 8201201173) (lf 8201201173)) (node (lf 10892382737) (lf 14315683868708) (lf 10892382737) (lf 10892382737)) (lf 32409246417)) (node (node (lf 11422413333) (lf 39860248) (lf 11422413333) (lf 11422413333)) (node (lf 16257413673) (lf 55409726) (lf 16257413673) (lf 16257413673)) (node (lf 114327) (lf 25550683196) (lf 114327) (lf 114327)) (lf 65400565)) (node (node (lf 15281266963606) (lf 25802342428) (lf 15281266963606) (lf 15281266963606)) (node (lf 50163375) (lf 5851894561392652) (lf 50163375) (lf 50163375)) (lf 117411) (lf 208141))) (node (node (node (lf 39657095) (lf 217431) (lf 39657095) (lf 39657095)) (node (lf 10562741394229260) (lf 8953346571952174) (lf 10562741394229260) (lf 10562741394229260)) (node (lf 5984586550283113540) (lf 34398601236) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 16524545476812)) (node (node (lf 23526186631) (lf 51207214) (lf 23526186631) (lf 23526186631)) (node (lf 5552520258781464596) (lf 55638100) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 32401363601) (lf 25544916006) (lf 32401363601) (lf 32401363601)) (lf 65922739)) (node (node (lf 14592727393412) (lf 7472301445513240) (lf 14592727393412) (lf 14592727393412)) (node (lf 50161307) (lf 28369254456) (lf 50161307) (lf 50161307)) (node (lf 56988313) (lf 34421669996) (lf 56988313) (lf 56988313)) (lf 6849983639570143292)) (node (node (lf 22051) (lf 6766965536346142) (lf 22051) (lf 22051)) (node (lf 33849917) (lf 23927481356) (lf 33849917) (lf 33849917)) (lf 121573) (lf 218399))) (node (node (node (lf 27017941639) (lf 219505) (lf 27017941639) (lf 27017941639)) (node (lf 32128196267) (lf 28501387316) (lf 32128196267) (lf 32128196267)) (node (lf 31867640517) (lf 9020138414176276) (lf 31867640517) (lf 31867640517)) (lf 32409245359)) (node (node (lf 7259959083474566) (lf 63014512) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 8470687283) (lf 14525079255052) (lf 8470687283) (lf 8470687283)) (node (lf 6128983214008076308) (lf 25277528106) (lf 6128983214008076308) (lf 6128983214008076308)) (lf 33484557013)) (node (node (lf 6564361) (lf 17062863892504) (lf 6564361) (lf 6564361)) (node (lf 17070621) (lf 6624300948789256) (lf 17070621) (lf 17070621)) (node (lf 128733) (lf 16792815695928) (lf 128733) (lf 128733)) (lf 9024756338244798)) (node (node (lf 85543) (lf 8950045889560606) (lf 85543) (lf 85543)) (node (lf 11428729413) (lf 16236615331852) (lf 11428729413) (lf 11428729413)) (lf 62770855) (lf 202035))))) (node (node (node (node (node (lf 71301) (lf 213303) (lf 71301) (lf 71301)) (node (lf 24607806119) (lf 8740314044999710) (lf 24607806119) (lf 24607806119)) (node (lf 27567426181) (lf 9020137340434444) (lf 27567426181) (lf 27567426181)) (lf 63295145)) (node (node (lf 27017941637) (lf 213369) (lf 27017941637) (lf 27017941637)) (node (lf 13080233331854) (lf 25817546806) (lf 13080233331854) (lf 13080233331854)) (node (lf 7754883078391948) (lf 9023986704902164) (lf 7754883078391948) (lf 7754883078391948)) (lf 34288819887)) (node (node (lf 10876100109) (lf 66649123) (lf 10876100109) (lf 10876100109)) (node (lf 5588619561984085014) (lf 55385102) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 32941386389) (lf 31988440106) (lf 32941386389) (lf 32941386389)) (lf 17075377129652)) (node (node (lf 20574972553) (lf 41434140) (lf 20574972553) (lf 20574972553)) (node (lf 16793233949) (lf 6624850704607240) (lf 16793233949) (lf 16793233949)) (node (lf 108235) (lf 16793084132408) (lf 108235) (lf 108235)) (lf 17347443313))) (node (node (node (lf 5509637) (lf 204101) (lf 5509637) (lf 5509637)) (node (lf 7661177353) (lf 13216720650280) (lf 7661177353) (lf 7661177353)) (node (lf 102985) (lf 34397028366) (lf 102985) (lf 102985)) (lf 16523604365480)) (node (node (lf 44899979) (lf 213375) (lf 44899979) (lf 44899979)) (node (lf 32662447763) (lf 28504533056) (lf 32662447763) (lf 32662447763)) (node (lf 32132404879) (lf 31986867236) (lf 32132404879) (lf 32132404879)) (lf 17343766125)) (node (node (lf 27955371144) (lf 8739762410133520) (lf 27955371144) (lf 27955371144)) (node (lf 16257413687) (lf 17622159654948) (lf 16257413687) (lf 16257413687)) (node (lf 6165082517612825622) (lf 31722100786) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 66973367)) (node (node (lf 7616021) (lf 17066620905500) (lf 7616021) (lf 7616021)) (node (lf 11197297584794670) (lf 6909074462504968) (lf 11197297584794670) (lf 11197297584794670)) (node (lf 65119) (lf 9023992073611324) (lf 65119) (lf 65119)) (lf 17695061958848))) (node (node (node (lf 51718789) (lf 218447) (lf 51718789) (lf 51718789)) (node (lf 11291149) (lf 24473267246) (lf 11291149) (lf 11291149)) (node (lf 20748875) (lf 22855832596) (lf 20748875) (lf 20748875)) (lf 121453)) (node (node (lf 27417449604) (lf 17948) (lf 27417449604) (lf 27417449604)) (node (lf 8202250789) (lf 32265789516) (lf 8202250789) (lf 8202250789)) (node (lf 15187874321) (lf 8597928093448228) (lf 15187874321) (lf 15187874321)) (lf 63298257)) (node (node (lf 24333593235) (lf 6415533324393496) (lf 24333593235) (lf 24333593235)) (node (lf 5624718383880622104) (lf 61974124) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 111193) (lf 32798468156) (lf 111193) (lf 111193)) (lf 17625670871256)) (node (node (lf 8141329) (lf 54041628) (lf 8141329) (lf 8141329)) (node (lf 66944671) (lf 6696319497816076) (lf 66944671) (lf 66944671)) (lf 124651) (lf 218393))) (node (node (node (lf 6977933276680327) (lf 220075) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14910510631) (lf 12531136490548) (lf 14910510631) (lf 14910510631)) (node (lf 31864494795) (lf 8597238751192084) (lf 31864494795) (lf 31864494795)) (lf 32274499788)) (node (node (lf 23529856651) (lf 50364451) (lf 23529856651) (lf 23529856651)) (node (lf 32930883221) (lf 65075320) (lf 32930883221) (lf 32930883221)) (node (lf 16520779501712) (lf 12941557526566) (lf 16520779501712) (lf 16520779501712)) (lf 16808995413)) (node (node (lf 40185491) (lf 27420301336) (lf 40185491) (lf 40185491)) (node (lf 65889963) (lf 16246165788732) (lf 65889963) (lf 65889963)) (node (lf 63069) (lf 13080607617074) (lf 63069) (lf 63069)) (lf 17347436095)) (node (node (lf 91811) (lf 8738115021727774) (lf 91811) (lf 91811)) (node (lf 34410429628) (lf 27954028556) (lf 34410429628) (lf 34410429628)) (lf 62245573) (lf 207143)))) (node (node (node (node (lf 71303) (lf 205113) (lf 71303) (lf 71303)) (node (lf 31052354215) (lf 41482270) (lf 31052354215) (lf 31052354215)) (node (lf 28642216581) (lf 9023435875342348) (lf 28642216581) (lf 28642216581)) (lf 65397477)) (node (node (lf 27022144137) (lf 219513) (lf 27022144137) (lf 27022144137)) (node (lf 16380782791822) (lf 27428165686) (lf 16380782791822) (lf 16380782791822)) (node (lf 8318658068973708) (lf 22860026916) (lf 8318658068973708) (lf 8318658068973708)) (lf 32139746991)) (node (node (lf 4463113) (lf 11976528377872) (lf 4463113) (lf 4463113)) (node (lf 33201942183) (lf 55388180) (lf 33201942183) (lf 33201942183)) (node (lf 8600134121530516) (lf 8597241703982122) (lf 8600134121530516) (lf 8600134121530516)) (lf 17075373451444)) (node (node (lf 29031214228) (lf 13216704909340) (lf 29031214228) (lf 29031214228)) (node (lf 97855) (lf 6907425195051016) (lf 97855) (lf 97855)) (node (lf 104091) (lf 17623895038008) (lf 104091) (lf 104091)) (lf 17347437121))) (node (node (node (lf 9705989) (lf 213321) (lf 9705989) (lf 9705989)) (node (lf 22726658697) (lf 27692932136) (lf 22726658697) (lf 22726658697)) (node (lf 11546532115680264) (lf 5992633124538388) (lf 11546532115680264) (lf 11546532115680264)) (lf 120427)) (node (node (lf 7118946179815563) (lf 221567) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 8527149196461202) (lf 33336389696) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 8389164252630158) (lf 6626916047021092) (lf 8389164252630158) (lf 8389164252630158)) (lf 12956660217206864)) (node (node (lf 39660179) (lf 33323806736) (lf 39660179) (lf 39660179)) (node (lf 8739121705) (lf 58545194) (lf 8739121705) (lf 8739121705)) (node (lf 126681) (lf 49839160) (lf 126681) (lf 126681)) (lf 17345866297)) (node (node (lf 8194894349) (lf 17066889341980) (lf 8194894349) (lf 8194894349)) (node (lf 66945727) (lf 19095624716) (lf 66945727) (lf 66945727)) (lf 114335) (lf 207763))) (node (node (node (lf 10228231) (lf 214357) (lf 10228231) (lf 10228231)) (node (lf 28595725) (lf 27694505006) (lf 28595725) (lf 28595725)) (node (lf 53843595) (lf 8596688995374100) (lf 53843595) (lf 53843595)) (lf 29678181)) (node (node (lf 10615529999) (lf 41436702) (lf 10615529999) (lf 10615529999)) (node (lf 15718443557) (lf 28508203086) (lf 15718443557) (lf 15718443557)) (node (lf 28105874065) (lf 8601226628356132) (lf 28105874065) (lf 28105874065)) (lf 124531)) (node (node (lf 28628560517) (lf 6767789364766744) (lf 28628560517) (lf 28628560517)) (node (lf 65896125) (lf 64071284) (lf 65896125) (lf 65896125)) (node (lf 31765065) (lf 31726819396) (lf 31765065) (lf 31765065)) (lf 130811)) (node (node (lf 17055249) (lf 62971932) (lf 17055249) (lf 17055249)) (node (lf 34275679903) (lf 22316862476) (lf 34275679903) (lf 34275679903)) (lf 124579) (lf 217373))) (node (node (node (lf 4757210232804084740) (lf 205711) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14910508559) (lf 8738942608244788) (lf 14910508559) (lf 14910508559)) (node (lf 31863445133) (lf 14313536385044) (lf 31863445133) (lf 31863445133)) (lf 17075330607)) (node (node (lf 27824823943) (lf 52528712) (lf 27824823943) (lf 27824823943)) (node (lf 32930876053) (lf 55382024) (lf 32930876053) (lf 32930876053)) (node (lf 124627) (lf 17614499770406) (lf 124627) (lf 124627)) (lf 16807938645)) (node (node (lf 41758355) (lf 28494047256) (lf 41758355) (lf 41758355)) (node (lf 17205419922586) (lf 16246167885892) (lf 17205419922586) (lf 17205419922586)) (node (lf 63051) (lf 17616110383154) (lf 63051) (lf 63051)) (lf 6886012573489609790)) (node (node (lf 24337795717) (lf 12528183700510) (lf 24337795717) (lf 24337795717)) (node (lf 67207868) (lf 34396504076) (lf 67207868) (lf 67207868)) (lf 60132005) (lf 199979)))) (node (node (node (node (lf 75403) (lf 211265) (lf 75403) (lf 75403)) (node (lf 8104935923207842) (lf 23397948456) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 101959) (lf 22317386766) (lf 101959) (lf 101959)) (lf 65391273)) (node (node (lf 7048439728771718) (lf 212349) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 5516420680164066322) (lf 33333768246) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 6020121941324106766) (lf 9018903611069476) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 34288279215)) (node (node (lf 19499129481) (lf 21244165136) (lf 19499129481) (lf 19499129481)) (node (lf 16929599868054) (lf 55396388) (lf 16929599868054) (lf 16929599868054)) (node (lf 45639) (lf 6697972791801898) (lf 45639) (lf 45639)) (lf 33353271)) (node (node (lf 79387) (lf 13217510218780) (lf 79387) (lf 79387)) (node (lf 8740691487) (lf 35680264) (lf 8740691487) (lf 8740691487)) (node (lf 32815701) (lf 8386962519522364) (lf 32815701) (lf 32815701)) (lf 17345864257))) (node (node (node (lf 37032581) (lf 211277) (lf 37032581) (lf 37032581)) (node (lf 22726396040) (lf 32256352296) (lf 22726396040) (lf 22726396040)) (node (lf 52792969) (lf 6625951826855956) (lf 52792969) (lf 52792969)) (lf 62248651)) (node (node (lf 20199949) (lf 42803216) (lf 20199949) (lf 20199949)) (node (lf 7664330261) (lf 17068232601664) (lf 7664330261) (lf 7664330261)) (node (lf 15187877453) (lf 9019453366887460) (lf 15187877453) (lf 15187877453)) (lf 25305976985680)) (node (node (lf 76309) (lf 12389920552984) (lf 76309) (lf 76309)) (node (lf 16255314473) (lf 114232) (lf 16255314473) (lf 16255314473)) (node (lf 108183) (lf 62446648) (lf 108183) (lf 108183)) (lf 13237654830231608)) (node (node (lf 5155429569463331854) (lf 50364444) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25954180767) (lf 8384069859026956) (lf 25954180767) (lf 25954180767)) (lf 120549) (lf 204041))) (node (node (node (lf 39654023) (lf 210263) (lf 39654023) (lf 39654023)) (node (lf 28604941) (lf 45676590) (lf 28604941) (lf 28604941)) (node (lf 8247326714725514) (lf 31714236436) (lf 8247326714725514) (lf 8247326714725514)) (lf 32823885)) (node (node (lf 23526186635) (lf 44123688) (lf 23526186635) (lf 23526186635)) (node (lf 15719492117) (lf 34145369166) (lf 15719492117) (lf 15719492117)) (node (lf 32401365705) (lf 6626366559638566) (lf 32401365705) (lf 32401365705)) (lf 64349875)) (node (node (lf 14588969297028) (lf 24467500056) (lf 14588969297028) (lf 14588969297028)) (node (lf 49632923) (lf 16247773780018) (lf 49632923) (lf 49632923)) (node (lf 65385173) (lf 34414329936) (lf 65385173) (lf 65385173)) (lf 17346914877)) (node (node (lf 17052177) (lf 32244817948) (lf 17052177) (lf 17052177)) (node (lf 17071673) (lf 6626363069977612) (lf 17071673) (lf 17071673)) (lf 28625445) (lf 213279))) (node (node (node (lf 22720877191) (lf 215409) (lf 22720877191) (lf 22720877191)) (node (lf 23533014671) (lf 14042964990004) (lf 23533014671) (lf 23533014671)) (node (lf 31867642573) (lf 6697969839011860) (lf 31867642573) (lf 31867642573)) (lf 6597710796861000750)) (node (node (lf 7258857692533894) (lf 55658068) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8597930391455892) (lf 15346491738124) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 6128983214411523140) (lf 9023576803957798) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 33484564181)) (node (node (lf 48049799) (lf 39909400) (lf 48049799) (lf 48049799)) (node (lf 17070645) (lf 5779876012365832) (lf 17070645) (lf 17070645)) (node (lf 114397) (lf 8601228507404338) (lf 114397) (lf 114397)) (lf 34290392767)) (node (node (lf 15690632610948) (lf 25811255326) (lf 15690632610948) (lf 15690632610948)) (node (lf 102083) (lf 9019450145661964) (lf 102083) (lf 102083)) (lf 118471) (lf 216367)))) (node (node (node (node (lf 99987) (lf 220481) (lf 99987) (lf 99987)) (node (lf 86569) (lf 24471694376) (lf 86569) (lf 86569)) (node (lf 52792967) (lf 25270188046) (lf 52792967) (lf 52792967)) (lf 63279785)) (node (node (lf 40704651) (lf 219517) (lf 40704651) (lf 40704651)) (node (lf 24609384083) (lf 26893914176) (lf 24609384083) (lf 24609384083)) (node (lf 32132931275) (lf 25544391716) (lf 32132931275) (lf 32132931275)) (lf 8953355324464302)) (node (node (lf 19498866824) (lf 24465402896) (lf 19498866824) (lf 19498866824)) (node (lf 7664855577) (lf 29973573668) (lf 7664855577) (lf 7664855577)) (node (lf 61011) (lf 8316591358901290) (lf 61011) (lf 61011)) (lf 65400503)) (node (node (lf 41760395) (lf 12531118139420) (lf 41760395) (lf 41760395)) (node (lf 17062194735) (lf 34395455496) (lf 17062194735) (lf 17062194735)) (node (lf 32815645) (lf 9021518172430396) (lf 32815645) (lf 32815645)) (lf 34559353537))) (node (node (node (lf 39131781) (lf 218445) (lf 39131781) (lf 39131781)) (node (lf 61693611) (lf 8953345766645800) (lf 61693611) (lf 61693611)) (node (lf 56992457) (lf 8385170444404756) (lf 56992457) (lf 56992457)) (lf 62772907)) (node (node (lf 19364385924) (lf 42807320) (lf 19364385924) (lf 19364385924)) (node (lf 15719492147) (lf 33338486856) (lf 15719492147) (lf 15719492147)) (node (lf 15187877393) (lf 16239836557348) (lf 15187877393) (lf 15187877393)) (lf 67494639)) (node (node (lf 11422415381) (lf 20433614872) (lf 11422415381) (lf 11422415381)) (node (lf 16257413657) (lf 58555454) (lf 16257413657) (lf 16257413657)) (node (lf 126663) (lf 26355992636) (lf 126663) (lf 126663)) (lf 67498743)) (node (node (lf 15281266963598) (lf 17480549957660) (lf 15281266963598) (lf 15281266963598)) (node (lf 50163359) (lf 5992632050796556) (lf 50163359) (lf 50163359)) (lf 120551) (lf 198933))) (node (node (node (lf 43851399) (lf 218455) (lf 43851399) (lf 43851399)) (node (lf 20630354282508) (lf 6767930561817652) (lf 20630354282508) (lf 20630354282508)) (node (lf 5984022775292528652) (lf 12251945788436) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 32274502884)) (node (node (lf 27821153927) (lf 47269428) (lf 27821153927) (lf 27821153927)) (node (lf 25414690469) (lf 34146942036) (lf 25414690469) (lf 25414690469)) (node (lf 16520780028104) (lf 27960844326) (lf 16520780028104) (lf 16520780028104)) (lf 8813030826419378)) (node (node (lf 14592728181380) (lf 25809682456) (lf 14592728181380) (lf 14592728181380)) (node (lf 65896115) (lf 32807643192) (lf 65896115) (lf 65896115)) (node (lf 65385113) (lf 32811575406) (lf 65385113) (lf 65385113)) (lf 6849983639570135100)) (node (node (lf 26147) (lf 22590017566) (lf 26147) (lf 26147)) (node (lf 33849913) (lf 36728844) (lf 33849913) (lf 33849913)) (lf 125669) (lf 220447))) (node (node (node (lf 20573393541) (lf 205173) (lf 20573393541) (lf 20573393541)) (node (lf 32123999887) (lf 32259498036) (lf 32123999887) (lf 32123999887)) (node (lf 29715958413) (lf 8598063384919060) (lf 29715958413) (lf 29715958413)) (lf 34288819943)) (node (node (lf 7259959083209862) (lf 65095288) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 7664854567) (lf 14526153000972) (lf 7664854567) (lf 7664854567)) (node (lf 32940337861) (lf 25545964586) (lf 32940337861) (lf 32940337861)) (lf 33484556981)) (node (node (lf 14955029) (lf 11978407427100) (lf 14955029) (lf 14955029)) (node (lf 32801341) (lf 6905775927597064) (lf 32801341) (lf 32801341)) (node (lf 113307) (lf 17617452562488) (lf 113307) (lf 113307)) (lf 9024755801373886)) (node (node (lf 7394316839) (lf 26885001246) (lf 7394316839) (lf 7394316839)) (node (lf 5840188786643076100) (lf 16786373242892) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 64868007) (lf 212277))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93813a063808601f8886785ca820c65e1343390a5420d14a4205e0f01b817d73ac3ca73a5e0b1cf9de9781dd2e7254a3728d8a321835e032748a9609f8dda2cc89f5285c9d62854ccf2758ccd43cd0f643c5dff2988a863a35dfb14e9c8977dc7226974d433938d427485c7f1e38b5a71f5df32d79c7d4accb5e4ac59bb0ff99b977bc2d22d783760c9831e06a828e7645deb0ff860d779c4e64559de343d8fed287c9d6287512f39a8627189912d777dcc640c5b9f1bd9a59350ce9e1e0834277486de3509b9d776dd9639a5dab274827676a5dd70a982960105dd32d782ea0d08385773c8962c95dcb0a48041771cd0e3d45dc30a68041767cb2e767462744c910d188c6222a1862576fcfa2433913d767ce262748a963739d9d76ec2da76dcab20c75db32be8afe1b65daf2749dab37389f571ac78271a5da71e09cdd768c1166de5d9f27d909b4269132766d10e3985d976dd910d764c0fe03a804172ccb5e72c5c730c9831e01c9c71763ce2672b5d8b3a49cd1402d14a4025d873469d79760dce64425d7f20c90af45290ae2935d7b3908e4a2e9503f410903d75dd156422d0f64225d732a58b3e2748dce3af835627d5d6f0b49d4d75acb5e1e392b1287c2a22875d636e29d6173ecb4e1d19cf9759c9de2c95d631de86da1b785567335d5f5c78041756c9aa2575d5738f8e8d754cbc60fa5d4f2d79d4d71ccb5e1d99c7202a838171ccb5e1d99cf671c833a0105d4f1d692b16d9c1ca6d94fbf4108fbd752c5aa65b501344590113e2d1163e25d4738e8e322e95d4344c912e3b05c8f723914574fcd0a2545d3b3a68e962e95d3701f82aa74cc02e0635d2f2778e9636f5d2b2ee8c4d749c4d66a25d232d68e9e1e38f01747c9d62d08a1d746c9d62874a172028a15745cbba32f41332758a1504bc12e0028131725cc1e7255c072f98bba7015d133468d262e95d0f37c8dfe2e95d0b14e86d1741c53a1b65d0333c8cfe2e95cff2af831d73eccde3b65cf72d787660ba837973ccabe7245cef0cf81aa0dd5ca7729909973acc721215ce74529145721c7027215ce338f82ea737c53a18a5cdb2d38e2e1ca8ed5735c3422d792b21b682de0ba855d734cb4e38b87423b55ccf11f8ba5732ce2e1ca9cad731d13244b5cc344d9cb627d5cbf4278ebe4459135218c86272ed09a44c905d72dd1164275cb31df82ea4ac5caf2d38e923c49c863b59cab44b9ca744c914d728ce9e38d8b5a3cd875e3bd5c9f0b4831d726cbe63bc5c9738d8b5a3018ba63a68cf23bc5c930b6831d3eed0ce3ee4f9744c8f95723d14a40b5c8b0b68e4e18a5c873c49c833a48ebd71fc2d24ac48ab0d288aa2c95c7b3809c772ab8e8d71cc33e0de4ccf2d0880a2864c0305084f23334bff3008bfe2a25c6f31f8d3571ace9e719ce4e3bd5c030f18c027005c6301f818d3e3d0ce3e35c5f050817d716c07e5c7817d715ca822215c532f58a123875c4f2ee8c49711cbf271141932f28cc9062c18a0038191712cabe0c8491f2fe8c7e2478439711c0be10e5c432a1832170fcbd63835c3b07a9c3702e8a8970ccbe634d5c2f1f888b62015c2b2c9971e236818d709c00a07a50534329051708c8de2418b25707c266706c07e0aa5c1723f8b25704cbea2e9483f20f8041200c7e227a8801282ca0a0ae5c0f2ef8c4d702c08e28482b9701cd723135c0303284356ffcc6632f5bfb0d283460104f571da8d35001cf560015bf713b80be1218b7e10e5bf30d186d96f4cbe635f9bd16fbcbd232f5beb2418cc96f9cc822c9482b1fa890220a5be30f0808a17483f5235c8fa2358b253fdd1223fd51032c689153d7cf5e4405bdf3a28e7e2a25bdb1fa88296f5c0ca2a25bd33ba8d356f3cbe63135bcb2f98c4943fd0de43f5bc70f080820f95bc302f84313f1d1223f15bbf31a8c6e2c95bbb0bb86316edc3c22f68dae0fd80121575bb33a08e0d3f7d1263f75baf1fa80922f788213e1c7ea0248bde2094f5f3d78f856eacab20c9491f0078485244c91e2bd89116e9c89e2455ba30f080922f783ed435c08205f4f5b3d690d62d95b9f0538ccf31f8485331ccc62db8ccd3ead14a3ea41fb2f98c4507dc1f600781f96e6c46e2f18c45419c15a2c94c5b444911640d4c5743d906521dcc5a2da8c55219c8762198a896e5cc7e34e5b9332084856e3c6e26e2cea63a88ba56e1c33e0105b8331e8c762c95b7f2ae83216decaba0c95b7744c90996dcd09e4458f9922fc88e22f508f22989613d8cf624235b6f1e1877e5235b6b0a883216d9cb5620e889626589556d8ce9e3be5b5f2258909350cb5a3938e9e3c084fe1b74d3f3508b7e34f57932af83251b5cfba43391590cacc862c943170ca8a620c546d31b58b221b455130b7833a0e154cb14284394b0cbbe31152b30d083794a9caa61968e69198d2a6198951218f94dd4a9d2c24ac86364a94663198864a532571f04f81462c956ff2e58b6e02283f5017c266157404b012805e01496fd012d792012971d) (ReplayFast.packedGroup 6 0x104846d7fbcc662e950bf42f90521ff5feb31f8ba57f9c47e1b75fe36a889ea62e5fdf3488d162e95fdb2f388217f5ca863bd5fd30cf81d20dd5fcf2128a897f2c27e63e5fc742689ed7f0c2ca7628e2e42d91517efcb823835fbb36a8e0d7edc13a05f5fb31908e697ebce9e3c05fab20e89517e9c2da0c95fa373b91117e7cade2305b9713f9b957e6c88e2ba5f9738c8dbd710ca5e7105f932c789157e3c83274f5f8b06f8041076c386073c1ce076804114cc0be14c5b5f2669b5d7e1c1120c55f8338d8ef17dfc1120c95f7b1558dbd785ca5a7855f7738b9eb57dccc2e2e95bdb2f79bd97dbca860c95f6b0b483257d9c1a60db5f633198cc17d7c79a0de5f5b19c8e69218c7fa2ca886278e5f5777689f57d4c2c618f83097d3c0862085f4b79c8eb57d1c92a75d8ed17d0c13a0615f3f2a183797cece4e1e68f017c7cf223a48e267c75f371e39f2d7ccc0220aa5f2f3a78ef57cad08a3ed5f273378ed97c8ce923b45f1f3368ed17c6c07a01b89117c5c07e05f5f13391854236f5f0f2b78ed17c2c47a1b75f072e99f032288cf62545eff2a986727985efb3a48e263b45ef71b38b257bcc02e0aa5eef2ef92c27bacb82382494f34b895922bdb8225388ad790c65a7905ee7227890d7b8c83224b5edf2f28cbd7b6c89a2c95ed704e818d448c2ee4485ed33a48eb57b3dd7624a5ecb1fe9e3a22e907a42857470be97457b1c93275d8ed972ecb2a1fe9cba78e5ec324a8d5e43ecf6243e5ebf0b780417aece267adce923b55eb30d083757abcbd62085eab2258951387cce224c4e133878b723845ea70b7826979fcbc22085e33103851d782c40e18c5bbb1069bb9767c1420635d5b7568e61765c0922f783f5756ca422155d3f2238929725c53a1885c872b78ec170bc8962555bf7337873e3b75b6b1038621532ce9273e514b01c807a28640b702d8a8944cc81a04c51270228a21448c2e2010511725b8ca222e892a420906d444cab278c50f72af9d95438ce2e78250df3c59d9d436cf3272550d316b9e7d433c9a274f50cb2d59d59431cb3e72150430f29bf53b8cbaa70b491f0f2891d14dcab26da45330f194c90efc3be14d452f0ef852d14ac3be14a44770ef8531101c3b610143bb0ee84751ffc7e21ff48071f8880524bcb4a24b49f727489f527bc9d227b49fb27489f93b5cb4e3b5436f2d4836d3b6cb4e3b64ed32d38ed124ecb4e3b849372d2893924ccb4a24d492b2d289290f6cb4a24c43b30ec83d9401d04240150b343390b13e8d0ce3e8504b449904941ed0f641e4fe743d8fe53f6d0f63f650b744590b53f5d1163f550c34459111400d11640050bb44c90b941cd13241c4fff44c8ffd3f8d1323f84aeb4528ae940ad02a438505740a90553dcd0ca3dc501f437901d3e0d0de3e04b674488b65001d122001502344890212d9d0d22d950bf4368b652bad0c22ba50bb4318ae9293d0ba29350b742d8a4d42cd0be293506b42c8a4d224d06a224440b0ed84096eccbbe6ec4a172aa8b422855ea30b483793b7cb4e3b752a738a92a5726cb5a7265e4f2ae9e4d711c3c67115bc30f19bc1300c3ca3005bb71729bb56e4c3ca6e45b632d69b61423cb5642343f70f083f50fcc3c20fc48271fa882536fc9de36f426b27882690fac3c20fa43ef0f083ed0f9c3c20f944370f1843510ec3c610e44330f1843110bc3c610b442b0f18429289c9d62894a1b2758a19288c9d628848af1fc88ad208c7ea20849572d58955212c7ee21244870f28485256cb5625649532d58951257cb5625749632d589613c0cb5a3c04ef32d68ef13becb5a3be455f0f3855d017c3ce0175e9f0b697910e0cb5e0e043772d783750decb5e0de4ef72d68ef53bfcb5a3bf5dd31df9dd174bce4274b55132d795117a6c2ce0c643872d783857a5c8962455e9373b80417a3c1c27a2c3421e1837f2d7837d760dd8239a5e8726c8885726ce4a7265e832a1831d79fc5a216c997179ece8e37b9c9578cc31e0c982927645cef2d79ced730c86e2a250a727a969d427cde2730507704590630b49b7927cde3241848c72a489d22cf8ca21fe9e7a27c90a642790ce445913e41d8ec20d688c579ecb3e0d583523b088c679dd13e41fd0ce41f5cc32748b3e1c39cc179cde1244f5e6f2f18c4d79ac2da0c85cc33af827e7305d9738d8e8e37c9c9572edcba2154e6f2a98dce76a9d9639b5e6706a81b60105dab2a98b3e76a5e633898f0a3a48b3e1c38dd244b8ebd797c2a276e4c5b31687c1754c3c27545e5b0ff99b5795dc8e1f05e5344590613e9d0423e95e4f0b481160c651470ff99b1441ce72442914a2d391463b54ffb4418ff9792c2d22d781c2093837603a80fe0ce9b85791c656790ce2a39c5c672d7879a7195e3f05e804178ec9d227c5e3720c885d3fbd0f63fb84e578cd11643b5e2f0f085e578acbee2a25e1f1799e1e17a5dfb1e09df9789cbba2e95e2304589ba0935c6b2d69c69787c08a0fb5d3f20e9d3d786caba0458252)) (q (ReplayFast.packedGroup 6 0x2fc80b210d62931d487c98a3cbfa10b628b02f84298a1c54a36f62832d6a2825728b5a3ca95658a0cf0e3c4955952ed4ba3c394a589fcf1252c627b3c294a9741cb0a2c19d0589dc07204962532fca25189cd63259b8442113843e5959462578626f02c843151fc0b210a546302c94372fc843150acb562d6942a5189435519d4763c29471518cb562d6942a338946550accde336942950ccb562d6947e50c8cea51840e302680e189ace82382626721389bd898d446897936e29e8a560e3838a4909f7e4af625f2d793ed896c3aa48b62570e78392488624f2d7a24e4ef625310c802a2e9624f0e49321892c96a517624702c8bfa10c62433c78f2a575440b027840988fcf2657562272d58b5e04ea22588bc4f288b622708ba225028c0a2137a23188ec7b259b62372f98b562d68c6635c8d3188ccbe2101622f2d58b5a31f8bfa351622b3a38c0674361ff380a1fd889c0aa07b62234ef92860e59231832cbfa6f05abf164859a6635a9b6a69a121349abd7d0cab62af81296c5c14e13b84856b4c4fe12158bf6b498be16999596b4c57a15d9869666c76e832597b33a8ed9637cdae157587761d98de65e85826b4596301b822e7d058c7166856e64c587761d98c6166996161dc56a15b9875659d99a166856e659599b65f85826b55907641999a1669b15887c0ae0c39921340cd022108951886cb42225899a32d881a2425ebb3c29eb9885c87a2f0807a20961ff2af82a2747a1fe28862135599fd74fb9d6a1e39fd5883c2620528041882c0be85c62072ac80fe0a78319880d7c264e84aa6a161ff0b68322208c07a2f0887a20861fb31c8bd233061f7020818d87cc3fe1cf99d1838d41a83893a187bc63e54b5c2765584a25f75a3365484a25f64183709818164acc7e809592301c81295ebd92a64897ae1249789648c49e648592b601998a1239a315edd7b612584a264a57b75ed848a5e561eb003802e0ab61e735c9c4d878c036006818d877d93e6a584a669e61db01da1d72f483ed874c4f210b61cf2f683e9401cdda401592312a9921695da5669d857215b856a6b198ba8289955401de0209f90aa40185b9872e0d24ab61c70e393c9870c10a86fc0f601061bb0f5991186dd9f2693849264c61b300b82b986bd71e84f817d86ae1aa86b996a168986586bc59e16698cd86adada62f85b265661a75ee848e64c61a32f483e9867c07e0ae619b2ce816e0d845332fe8531865cbea39561930238041863cefa3bf8e4a74e50b71dd9e652b5cad642d41d307781d2010618b0508181861c08a28961830228092286617f2e18b9234e617b2f98c4685dcb6e34e617310e8e4a2fe8f017ffc99a7ff54ef3298caa53b616f2b7892985ac3822c78a82258603780d86d9859cdae858cbca383615304ca152746615f2d08a25856ce0e2f58a19855dd1a04c8266854c08e0aa614f2be8afe1b7614b2a082e6255a1472298041333caaa33361431218c7e31c8d9984fc07e0218a197b3ccea20c888e7b38939799e0fe799613b5ca82fa6236137104850d799de6684ce0fe0e0837e0b99b8584bdd7a3bf612b06b81ba010612704080ee0106123020a08d847c13a07c5fff34288962548c0e3098a7e7ff611b74e9d873bd9d863be61173a7875e3ce8ef5844c75a1f55cbb20c9cba215905e41c835222f610f2c68909842c75a0d086d9841c3420df610321181be25560ff0ce82de0de60fb15f860983dc9ba09460f34e98f0a4ea5ea70ce9ea583bc2de75360eb39a86263b160e73c295b9838c38a4ba60df12a98ad836c33a2c960d722383d9834c3a248f60cf0e892557afc2e67af60cb070837d231c98223160c71db81c20e05d7f2d29d7d39bce2a39b60c3079837d7cac1a67ca836d82fd7da1239a1182eccae3b0553b38a8e2654e60b73748dce53e60b382ca0b667e84a25ea60b7122848e5f060b364e9782125991d82bc48a1249a8582ac25e0bc60a76a397da1259a11828c08a827cbda0fd609b2a58aa64b7486b21f886a2a260972fb8bea2a248632608861824ca9a2a492c981ac48a6855d4b81aa0927529ae9824c57e161999181ad9a681a9b4d823cbd20fd608b0718375821d23a4f283964a860831fe9e3981fde72720607b3749d833a49d823b560773898e2a54d4db736d805d81cd5b63c295bd81bc00e121606b15d9af1819ca963738b2e7d560633768dd24b8605f04782da6de605b3438efd76cc7521c5853a76c60573429ea90afcd0e3be42b30af80120ac60533738e69813cbf210e604b26d8245811c55614e8e19810c7621f35ecb2a49ec980fccde3b74f5b0538041224cf5a2245043053904180ec1e625860370539b9180cce92427602f31f84f2121602b31c9bed7cadf2a24c60270508485808cd1226689597d6cdd27d6601f1d7a01b3439b61805c7561f360133428951803c77234b8efd802cbe674e60072a18385800c40e6ee862215480417ffdd3a3bc5ffb05384857fdc0820fd4c333068c322e95ff3) (ReplayFast.packedGroup 6 0x8e2cb861fb8b921fca389931c65653164c319095317d5ca967d564bf54d873a52c60f7045a0f56f6c0926f664bb7268c4992dcb6e2df8c490fcc08a0fc64b3022a08d92bc13a07a64ab1d4855d5bac42a10b80c62ff543350c96e97fcc0ee7fc64a71d1874252364a330ca4a15d1d7125d164a311b8bf24b0649f1f787ca1d78f41926c7de1f2876a3d05e7f21c9e7d925c2661b664932a59dad923ca5e2988629922cb6e2e38e0d048c0aa04863a33a4a3a1921cb6e2e38e095c4c2fe0c197111a0c6824a8866e4a15967108863161ed966638987a15a98c9920ce4e3bf63a38e89eb991fca562c9647b103850d91dcdae90d64732f28bce28957475d198e15d2d8ea0be974991bca962a79579807cf3a8075f8b06c9f8991acf3a1f6646732b870a3ae64630f59939917cbda0fc607b389a0791a0c6721a09439916c9aa25652a72f28e09148c65a38a90c240492a61828dc214885e9915c84625864531d79b61913d12a7399d89912cf3a71a5ed33738cae7b464471d79f2d910ccae05a88c11f3cf3a1d787cd90fc7763d05fb338a9fb190ec0b204964372f68e0d90cc95a258883a27350672d68e9e41986dd90bc3c2178642b0f885f1909ca5e298a331908c6f63748ebd777c7c27778eb9907c00a00381e97e7cec22b3cace7e7641b3748ca23ae5c971de9c95905cc0e3099d39904d94a82b9a09535e4123748dce53564135388dda555640f1fb89da2a25e9b2ac82927a6640b895930d901c54609a64032948a6e0c663ff654a3fb6ad8492684583b5f689ea5d94927699983a2499a6d8fdcb6e2df8c5109ac2ce09a63f369f99421299a9d7a0ca5e7a063ef0b580cd8fac3ce0f1862d8f9da7e6a389ea62a5a7b69d87b26a447af8f987b21eb9a798f9da5e1ea9a598f8c0aa01b81258f7c78a8ca9dc67eb4e770a89f85399ce6628c8e75835cede75da0d58f6c2da7df63d72a58dce39d5e0b1e58e4e0b69e098f4c2d603e83198f3c23a0c563cb1e192b18f1ce4e390855d820cb2a82063c30eb9221894c3c689448632a4886143dcf3243d629f0e4a29d50cd42a50c5bf738b9bf58efc2de0dd5abf1689abd532cf0e5325e432a99e418ebcb5a8eb632f2f5a32d736ce9273661e72f9a1e5874cbfa87461f7050a1f57d7c2ea7d750cf2d690cd3b8c0623b8491f13c891d828c5de8285d2f1529d2d85bccda85b8ed98eece263b56147257895a211a14578dc53a0f883de78d5ddb3928e4274e9d023be48af3739dda27b41532c9815222b5da73939da544bce2644b9c81445c88e2cd91158edc5f21788dae38263b30b4832673b9d918ebc9da1fb8abe38d8a898eacf3e1f763a70448c4d72fcde272f89f58e8d14e7318eb58e7d14e7319c818e6cb762e48cbd8e5c7ea2e68b762ac8a1a04c82a23835e7379c8eb98e4c30e2a2638f86a98e615a98818e2cd36258636b26ea3698e1c7561f26383466838e45c637f0e891998dec3d25eb84a65ed63771b08b258dcc56a8dbd9f61249a698d5ce4e8d5636b1fa87ee0458aba221636726aa3631fc87ee804635f2ab8a198d6cabe27687ee38fa3570b68a898d4c76a72263472e9a342480a3464758f1e4858e362d691d627687ee8d48abe2a282d28c5635346083a646663178c591998d3d1828d2c38a46663472e9a342480920a3c39ca248563433c8920978dc622106841e6fe9b8a1b649f325d9e3627c8d6d8cfc1b222989558cecf327e063377d88cba31a8ef17d2cb2e7d289f58ccc40e1de86318cbca122095cdb3c49cd98cac78a7cb5f733059f713b1cbe631d8ba53aeceba2b38ec58c9cca63595ad30538c7e6b46323597969a13596118a9d4828ba95e28a8a26389887c98a8d67658c848a5976263050a25f1d59ce9741c01e05f55e359d96321299691520e25e7419482578a29659555e38979482578625f59fa26120ac0862f38829741d4828ba967658c848a129965e5a4814273a877a7414cfb3418cfa2e954838a9967e8a8967e5209242897838e4db62a759f8a7a2958bc60fb808a8a9561b2c08aee220887a243419b06696198c6c00a00381fd520ca7a2959f7d519d46652062df0509ce9893c3ce0f286e159fd67e5a987be59b567f8b7967e8bfa31a893631f3228ba58c6ca7629e9656578a2728a5853a1de86298b7c7a68b763170e491a58c4c23a05f630f7238edd8c2c0160636307020a1d58c0cb6e0fb62cf8b383b18bfcbc68bec0820fb62ef0e4942188ec3a64a0567f88e95f659b87ae59fa2fa5a4849e8bb62fb1ef96a61e98b5a3628f498bdcbf210b62f336884758bbc69659762eb57da2e758c84a259d62e31768e8d8b7cb5a3d1a2db30e8f498b5cbc611aa2d301d83ed8a5c4668a562cf3dc8fc18b2cb7e33062c7365824d8b0cbf28ac62bf4e98b5e8aed41e8adc38a4bb62b33629c4d578d66e58c844e57862af22081258aac7621f262a70c7a2a3897936e8a7c38a4af629b2fc843588ee23a59d62838a09561595d66e58c84425956297))) (q (q (ReplayFast.packedGroup 6 0x8159545955c28228aa53239689b629c953e2a7a59639d82a2511950e96c9e4638a910a4029ce677a9d8a525a5565594a73333829e0a88a7194ccab20a09e5e0b6a3da881a55a53694461c3871a0f9a46129cca169398a71906c28254f63d38409bf929ccab22d089d6333880a045a5320a4888629c883e5c7889e3df5d5b950910e731a419315c66e798485b20c896a2164a2b965828228a92be95695425538b3e3738a96756955a315953e045a3d292ed50e38a831609b909a76b63d3373955a315953e7b4c2da7685d5b28a82825538a9637389d29568b3e550a5964af8b527b4950e0b28e2a8f489ba0458aba3989d5a44287f642b882e22163d338a954e373954254f87fa7565ed30a0a5964af82da7b49da254f5ed32a58dce9568b3e0cc828296592be39687fa27b90aa6dd9cb63e9910e44d9ed2536827e427870e95083623a49446058956604490fa0945ed377e9ed2559527396582828a7927128ae5960a08a2a4afa55a55094da2ac870e374a3d2556a41a44d90c295094468f6950e399c64239963d30a08a2a5368dd296592be550a3d2543a4ba4439cc691965bf02f843592ecdd27ec8a9e96f63d3374a55a1c38b3e0a0a5964af8ab22758e5a0b6a3da511a3d2442910e4209cc67208ebe5598ade2d68e4e1e0a3de2a29fae525882e3348d0a55181a624d63d319b9e173748e65710de9a0104a2b96582823969c423d4a55a8a78e767979542556a5b2511950e3288e2a28a910a446900a73990f277a9d8a52595661e29b623348d2e357896e5514a2b956a29e0a882825509c429659e5e96c8e76511950e90191d24758ab22cf83323968f522d4a5aa7918e6654f8a2a37081168f49d1a2889e162be8812205804292e95663a49d8a45390ba2239546269a33d710e5960a08e5a956a29e39d9e5e0a8a5b2511950e38aa406710910a96aa5bf96e953d710d50e51191d2475900a7399d8a5599c4277ac2ca1ce9de996ec9ba78665b72f38bca04c65b34af950e39d86565115c43525a3de343878a3929c4203a9d9210d847a1444d6b25d88320698ce235a65a301f82ad965c38a95665830348251956c2824db5c2f2679c2d952cb7e32f651f0b2836d8f5c1120945ca77ae9ca69245b433299b41819c76a1f660532e58cbd72fd7be12799f5387c8323875c371c2a581465cb2e72f518f0f599713dfc9b2202890d39ac71e1ba87c922bc0c270d460b02a80410a0c00695241372a5a051001e256001a51e4539b760e68392956927a04d82a296541379479152430914e7318e267e1932219e81364d6a5aa4e082824e18cce8f593950a0ce9294941377979c924e58a8e81440a703f8315001e552968839a0e4a55a15887a63968b520d9a40a46691924d6918e46593aa38a864e1c982ca96c93962748a962cb8dce81988ae39a826e019910a7e1900a42b9322183860a02983fe09693360a0a4068f78f7e710800604d9d9196cc726193a5b21bf87c196cc39295683669028e764c882a20b287261938e2a1e98e5a40b903640290c2183a5aa0ff93824cd8116710a3dd96bde1626e888596aca9e79165a726d8251968e5520e493aa77ea559901c346901659f042a59b0a683158c0c082050a302121659709ba4924e5659326d8911771ce4e1e59dc5963ce062068a25962cdf636f65872a08325960cca63ae5f9f046825141ec0be07a4097205914a84fa1820254f9f3e78fa641e91427e75f8f25a9f8d945dd1294565631038e4e1e58631956e55a95864932cba491956e54a1998dd2956a51e454a57f4308e65956c3924eaa5620e4a55a4e940f32028aaa20f80f2221655b95686f637486660e4935a1c98c5a399655b1998e5a956657b2aca3d995ddbfa2c965732e98cb2226847e322656f04e825194ccb1a2be8a162029fba2f2890943edc6a94c8f5135acd6a43e893195ac47a1b9656734ba51570fca1a70f9d19958c3924d24acf32b816a2b3a52522ecb363b08ade22e655f43c9139956c3921e98782393a3de4cd872e69765577a0a3dd315c98231565530e4a54f0e69279952c3924e9529b193866619f9299951c64e19f92b5950c66e3994c572ca87fa315584f5f7973e081984d94fcf466c4653b7f1a0b6541653719e864e50f65333d18d8694bce4e1e09fad315ca9e315652b0479b7d949cb361bfa0b97f1c56282d8dda56e5d5b2a59fc5428cd122564c5727b90a26dd8c564439d59948db8a2c9651f1cd9eb9806c78a806483f1fb883d52fc67219694bd725c40e725651b1a88511945ce4e1e58f01944ce4e1e5a059943c40e11b4a3b28e90b9942ce4e3bc5cbf09e9cbd39ace2a1938e69941cbba3116503343851593fc7361c9953593ecdce3af64f73928f01771cef67718f0193cc05e1b864ef393a3dd93acd0a91664e72de8b9e38364e3020a45d7efcb6a7ef64df6be85a666058bf62f99726b2858263564db2dd8b9a38364d72ff84358b2cb6a8b264d32e18b9a395a40d933e09631164cb711846d) (ReplayFast.packedGroup 6 0x21ea16d65ad4ae52a8f2652558cf7ac87a1169c17e04f8375001cf26001457b15ea2564db838e490457b15ea25a4fb457b902930515dc57a1699ae616a8576633457b9ba857a663858a657457b15e85ae65a66eb619986e15f98816b9c5a6630858663d45a716c85a61609ae59b9d41a5078f0a50857b74bc92ee3c292e95ebd2663c292615dfd7ae5ed84ae126977d9b8c00e0fb440b17f84099b7cb220e166db3c4a60985bcbc231460c31dba0c13f2c1c626a8fc97c3dce64208cda7c3836a85b5ee702aa11d3d7c2d20c9a3b208d833a0dd483f0b581b60dd40970458aba2d0880a33389b202588860a4883e05d9ee537ad21a0ea92bd0a1c25a27a8da20a18f5e37a65d70a1a5d620158d3634859a1609add634d8ea15a98d19b5c44667258fb63ea6d6621857a65b66d7169857663458fb66498fa1609ae99b4c5ce01766cf2ef8e7a38366cb3c68f2e5724b633c88b619b1c29a84a66c30f083c611b5d5b2ce8b3e5654b633749d5914bc78e0d09f2e6d88a866b48385102cfc63fd840a2d8852d9afcf0a3c895c99aec77691a620f88383799adcabe883c3260c780aa01ca20d9acc0760f966930ff9439882df860449be211b620327889d60ae4fcb0b49cee0dd824e0ce9d910fcc5de0fc47ff1ff904a3f26173880a691801c1528015e370d08e9e7489ad21b75afb85ca20a0b98385287cab2287441f1d49afa14e86d218885e2179841e1069dd63818df61208ba56bec75278d5adb6be996a6b9858e6b65afb9ac998e15a9af99acc56615d99819abce3e8cc66ab0709dd17c3d0827399f0d1f4c7661f4615b2ac8b428569d1d9a9c3fe13966a3254895a21181e99a7c01e10c669b2af8e8d9a5ce1a8d78e0d04ac0b2117812961ad86a1629981880e6965f484a2880669712984aa5f06693652978212ba2019a3cbfe7f3529b1e9929a198668b6439b2616699a59a1c2620aa668327589de386603f1cca03d99fc2d27ac667b38a865677a66773938f017c3c9320f68a427c366732a0837599bcbba314666b344a5e1999c2d20e066633a78ef1997d53e2639559996d8d663985aa61a5def77b833a8ec665728c9cad915cc861215ffb31c9ff9078c1e291563eb0b68e3e8fa651774ea5158f8cc2a3049d3982ac0ba82a513337e8aae44c63c30e9a3c10afc7720af5f7b3919f79820ca9282063bf08ba3e186bc33a8ef60031dea00178dc3c278d614b275a1ad695c5626955ecf25a9ecd0b7c2de8525fc32d39fc1735ca7273566532268c89993c5ca992cdae3864fef3fb8fb5991cd96362891134acd2a25866431e29fad98fccd2978663b2f68e1998dc70a97e66333789c3598bc966244662b2f1a62702283f5988cc7232f661f2f28e19986cea23a99f71985c7f21fa8919984ceb61658ec1983cca61c2a60b3a48ec1981c9e2277855d85bcede290a16d980ce923b6415f11e815d438c6524386457225a45597fc99e09142bf3ce82bd97ecca63b065f72ab9d1d52fe12a09152ab52f929e19092a9758c77a9709d6197cc7467ae65ef227815d97ac49668565e7246891222589c990bc3ce90b65e3072a5df267a5db2258959975cf8241365d389386de7eb9d1264a65cf3299b45972c99a88687ee7aa621b2758b56225899a340a219773cb5677365c72078a196d7cb56225899a3409b5e32d8cb27596023225a0216d4db3e3ac9b51970c42614765b3035885d265c8962659fa9948c78a761621b886a521759cba66e29d65804c896266a011965c34a2c9655b84a823d426d09a27d5c577159da194cd0aa3e9a419757ca6e0b59d5d92ec8422a2641b1c1a199901c66e39c46d71b5836d8cbc08e2215f0b6fe9f0a01060570b3828e0c6492f058892d7dbc01600e82a97abd71e0635ddb7768ef5798c89684043b30148bae0ec5daf099808a0ae467f193867e4ab5d73023a32d40aca5e7db4fd340a8fd149cca1a7ab9d19441ce2644150df02283e52b6c28e90140972ae829e025492f08f8252065896624b4a730f383ca1b44a2b0728d1243242830a095620a08a729568a2a55690de5438e2a2a58dce2cb8ad9437c28228a955a3968f529568a724379d7253650df09f90de7984a2b28a927229c8a962cb89d20a089b692ea41a94c950e38aa056442909696a9dae511a55709b9f85815c2ca2d49ce642b9d8a20b8832815956594cc28228a8a7295689b60cc92723738b2e75c94da09f9e021c390aa6dd8fa6443836295081628f5944575cc28229ca55a49c8a963739d724439dfa5598e263985d736dd9cc677e95663a49d7192ed27229c8a963738b2e0a0811692e9ed249c4adb398910e6dd9cc63299dae0d58eb929cc28249c954e28a82823968ada29ca55a2cfa53254f8a9e95594da543955a374870e1908e2a329a0e9955ce5a39d8875798dc6a5594a7326c8a712b6ca2a0a08e5a2d489b694c8a729568b3e54f8a9e95594da5438dd21c3864279882ca38a9fb2559910a4439cc63af8ada42b882e20ca057)) (q (ReplayFast.packedGroup 6 0x2d29f1e28e914e4789cc686a8ebea2ccdce47c689b0b4a0c5189c62604d63572aea3558e3e89a45d61ab2d0a395766c9da1fb8ab28d55c673af9cc6766586b1e69c660baa6dd60cc43a60c58578e3a1aa15c858661a58538d391a560cd85261585fe60c637b8e091a55dfe37a5df687fa1f993d656dadaa2b995a6b268af6b685966b268ab3528abe2e18b760b6a3da7688c4d9b5e6d6661844a672686f0068b9a2dd8e1aa1ba8a777f9cfda28cde2732689f19187c18ebc2d28eb689b0eb9165a25ce020aa640f2ab8e3e9036893380a851a23cab228668532aca8518e3e1aa8e3856e1609981a22c46a9ac68872c48b062a2688305e8106094687f5f1848e67f687b31c9b15a1dc4660c9687312a993588fe23e574664f0f5993588fe23e559607b02285d20f95e2f20c87fa44548932f6a64d20dc83220d889176dcf0a81e505b0a89db5293d79e5ef84425e0485b2d2896a20c89d22ca87fa41a90ae2939072416908a2165e1f78b9e1da1bc03e0ae58d73c29d815c3e86e63583065c3686f0bf82fa5d0686b0f283c6070876e143604f813846da19c2d29f56863967a85f2b680419bfd1564229f8d808c1e68084d43774834294b8e9e3509ad29bf8719a16cb1e2426857391855618a67273cfa725a14c2a2288684f9caa84b154a739999c79e070a6657d1c2a29ea4a3b3a48e2625b888e7c78cda7d18a3a45368470b4a3c974cce2e3b7492f01f9d320ab485b21680d224b68433a4a83f38b873e7b3683b1e6a4819a3e1828275f0729f8e327c15bd76f5a68da0de2f6a0cc3fe19199b1836c9e2836682f38ca6990cac32a1b9682b1c587dda09c7561f668232cba8099b4cdae9b4681f2be8c899c6c2da0c9a71a89b681b0b58325175c5d687359bf699994611099bd438c2c643868171db87d9a04c75a1f65ccf7338519864c11676880fa0c582ce864680f002800e094823e25181fda02ca9227d57279d29725a01c75e91a600b38da6ea8028ef5132d9b660f84ca67e68032d6a28e5ba8b127e067ff141a28d886cb4288667fb26a9f8a85167f72689fa99fccb8231467ef2ee8d7232f66a31a6869e70865d79a881f579fc8ea79f5c2b0219c292eacbc27d342873d980dd096c9ea2ea825a0a18cae97567eb2ac8131200c066200440b09684099f9cb4286162f3096a2f101ec07a7f667e338c855d4e2cb8e386524f9228cc9489d226059816a4e25227493816e48967df2e38cc927fdbe2175a7da386a69627fa1819f6c5d682767d704497919f4dba228863330b6a3319f3cf061f667cb3cf87d9861c0928615f5f0e892a17cedf5e2c89f399f1debe2a267c37268c519efce4e18c492f20c888e24b88bd9eec11208f493320c897a24c5ec733a9ec5910c88e91067132b7a711781ce367815d833738e2676067b759a966217f965182ecb3e1c4a0b975dce367cb5d3f75d9d3d9ecc1c2799a13e452823d79dde763b05ef71b29ef59ebce367cd67ab380a5f59e9c97a7b867a333a89399e7cb220dd679b7759d199e5cabe77b432304283219e4c0760c5678f37b8dfa744480f0b39cfd03cc80e2c78afe26c8cce3df8096098a68605d80f2775678b29f8885203cb1e2bf89b2203817a24343f32f683f19e1c3ce0f186219e0cf0e51d677f0d08e9e1e386dd9decf1a3898edd012c05601264f710ba28e93d67772d0880a24243871e781e63c08b1a2c889622a083859dccdda7d55d8f2cb8dce7634ad73ed908a3ec8b5220c81a62b589359dbce3e2af8e8e2efa64936ee6060178dba2c9676b0479b799d9cce213967630b3828e73f540f15a9aed4f1d40e4f162770f383ca1b954270b686320c9831e02ca2754f4c2d20dd53cf50393cd4f1d3c64f454135f4821e5ce540f5049426378940d504cdd237694119d7c21208296f54f1cdce4f163572d6a355952c2d602d556f127991d554cb6a95254df9219edd535d4d655b955237894dd9d6c3c60f285159d5d706087975d757c2ce7575ce31df9ce19d4cbea82588662098aae21d60af64ea0ae67e674f0cf83759d2c44e1129915996cbe6319a345937cf0e52b50d399690d2937595b16a99599d1c57e6b65acb6b28572167995d6b2d9721619ac99d0d3c20e292919cfcd82436673b38f86299cdc2da18a67331c5a01597ecb3e1c4a5f99cbc7168a4672b73c9e9e01c82b99c9ce3e1d482da18a8abe7558bbe8115deb18e9de97cac8327ca67231db87c99c7c7661f266b79ad83819c6c7621f65f273a49f259c5dc662c89f5d9c4ca4224d670f7b68ba5883e20e9995cdf38f9cdd9c2c0ca10c50db4368e968ce67072778a899c0c7861b640fb0b580fa6de5a3b6d199921249a399bfc53a1b966fb32d8ba59bdd14a49c66f33a48f0e3b450bf0ba83791f8c7e242f66ef1d584859bace363bf647391c8a2674689022aa9f4d6f0c4ee2fc9bc18c7c9da2778b0e2c4a31d902d55a5598f0e558625b32f8b7e31362572fc9c0370084360318a896b9d1d64828f26480598f) (ReplayFast.packedGroup 6 0x48b695f8fa91c5a56d98615b996da55c38e48e5ef30039ef17a4c2d220f9e91a38c7ee066a366a388d0a25869530f9a0b1a53cf361f643970e59221639c67209e8dda639694b2ef9dfda51cbc22ef8131a50c38a507693f0e49419a4ec0064c369377648319a4cc7a647a692f2ac9c3d137d9b61379a89a4ac3925075b9f1979b9da49de567dd69231de9cdda47dbd618c41db1e181d97f2c2b27f256e71ad87c95b7cc3a88f562758996e627a96dd789e02a59649db0f289de2769e25a46c6a218a69170f289de2768c722f48ba5789cc72789691313ca26da43c9de2758bbe89a690b3528cc5a41ca6e29483257fbcbe67fb69032f0888588fe23e6b6955d7fbc9de2768bba7fb68ff01c8325a3ec07e88068f723d89cd182c06e27689e204e8609579d6220c095e5a3cd61e0c095dd91fca5291f68efa3ba8f25ea849a5f068f312b849e67e68ef5f49a0a1259a8572fdcbe69a5f4b2a69f494edc67a19393b5a3acbca9a068e72da8b6e34d623f396a23da38c02a00d81e988fe23e6b68f0a5584eef29f8eee254494b2d58a662528b256b6e23e3c68f125735acb05381e96afd5963c99541434d0d2a389abe61b859e63d595b6569aca6b667470b6862d656e74665668e34349abe163859662063771b1a375704ce4670468df09982ad8f0cdea4af92420e8936d37ae3c237a927960ed83a5f268b35ef993612399f5a20dce67be67ef53f83d651b65233a7a52178dc78e78d623b2cda2399b6cb3e9b667bf26ca8819d6c2da9ef603f3c7a03d9b3cbb6a2c62f3162a2f1974cc669fb404b0348049200cbb22005efb3c29ef904ac07604a65cb369a6cd8e2e38a0666457056a45544ccb4244c63638d881998d9e36606664a33a7a5d1758df7292845239d69d610b1c2c614864232d0a5c9426ca9642664072a7a4057d6caa67d650670d290658e8cf0a8e85ecb3c9a4212cacb2a7b24f7f2d08f7da36c5d202282a9a2cc06a20168ab1098631a28c2d28819e65971c06e7ed5f7b3a89f79953d88e12397658c4c06e050a311936c5d69f460cb142a0c9910d2620e893a58e6d25a4b983a24e75f5f48e9f5e4d25fe32d0a5c56b1dfe26b1638335495298dacc72064538b2db93898d3c3ca0038036053a13188ec9729105f2701d9745760caba0438319503ce3e3d053f3502941e37394194fad3f64fa8dce4fc51eb47aa29e953936d47ad30e88e93ed477c75a071a10546ccf2a1cc9f250e1cd2e0e14a8f2af9f6928ec2ba01082d6444419b2a3919a0668392475419b2a3919a0cc819a39691ea8d3a8a2503a382760920a48591c22cf8e263a48dd21c38a3a3af91fa44a913e44da36a7399e1243091de7629e022a7a40647291f295e91b18e0ca8e8e0a39a066a34e1c5940e2a3919a0cc91ea1f2871e1d5999e8da82ca38a921646e91de0698cea2a78ad60db639b0668e5a8d391ca8e5c7160068b922e680362dd875276c853a8e586d238285e60fb9c96121599f3968716927540f1d7940ea2e91c1503e86e3ce91fa8e6920a1d7819a3968562374a4da158801a2dd87ca0fda3fe32986a26c6940e66768a30668f06934a86f1d787d98d3e34e2a364d34828f0a485637fa2c9209760e3822a34e6f0a085792a3d19a2a39182469819a4829d8247c9cb2472865a39b5d834668a8e4609d820e991d5760c19a2a391a6396a37d2a3e86e4699d6e0b48b5e0668e5a47592163c69cb277c91ca934871e1938a8e2ac91f27609209a1bdc7e469682b04c85de286638f17185ca289637f7538a621d6a8ba8c5c7ea006803e0aaa4da288617f1c59f3f1d687c93b7ccea1cc8edd732c78e0d09f3e8f759db6769d216d6df36676ca8675a50c71d5a8b9189cdce3c98e2618990c560cc70273251633368f1e3b741f32cb99d9066d20206692167289162475419b07c91a68d3919a4828e9245891d63b2920247a8b922e198323c18f3e47e8d32336819a472a8c26c2d14e731a5f9066c1f2469920247a803600aa8aa8d681ee066917160cd2021fa9b0a47ca89248291624758eca07c91a648091ea2e480362e1802a6d6a8c646e81fe35181a633aa8d62e6803e2e1802a472855e60c5b5b3b291ea2e48b9a2e88b862dd91fa34ca39a8d18cda3299b596c2d1624759202279a82aa1b59db1bda8a1458e31607cdb0a676916207c83aa8e3516307c91620e991656c2d1d66769d6e460a37e45c59db48091ea2e48b8667691d60d09d6e1d69ca273d999a460921647291ba3518cea1cf9b0a1f2863e1c591c1676d1ea480a17e3b28b922e1802a72c9e8e47291ba351843a33a919a0e99182a1999da46c617f485a17e48059db19183fe676617f7a3a17da35cf3ea34c7521f668cf0c3823da32ce363cca6618cace363cca329a31cf3ea0968c33368e2e3b468971fa801a00f8aae2d08132a25a35f2d0a35da2fce368ca68bb1c587c985fce36a2da17e74866db1c0a6d9a2dce363cc9f3507cc03600aa67ea1181f18d0c55e1b94a3b482a342)))) (q (q (q (ReplayFast.packedGroup 6 0x53e95ba56ca53aabaaaf3549864270da57f95f9135abadd6e5029c3644d90c20e3a542495aadf51aa4268f66adb56c9d6e50295ba9cb952666795b672895bea1ace926c29d89957d5be72895b563dd3964b798f656eaade72c875a549a6ba56fa17e0ac94fa09c9efe56d8f3eab69902495873e95758f74b7939656caade72c875a549aaea0ac94fa09caaee63d9ca256f95ba1c398ee1cfa869abbd2de72c952653e863e0d086ea56e8b3e329a09a56d9ca256f8e9298d912a7399bf6a3094a2830959d826e09a38aa53a83a6aeb85faadd8c9c97e336a325a1ac3a25289e8e49558f756e939653e870e63d655f528875aa1a632797ea55e8c947631d8a739ab9cf421f76ae30e3940963dd5b64e592de0ac8e1294e94fa09c98f5ab7d2dea889395ab6d2de0e89395ab4c196ab46ad72d7a3ea8d6a795ab4c24a093817676463a7045a3a5a1ac9b699a819aa1a9e66070aa7da13c2daa136acf3379ac1792c9b67924e1f0698e1dab2c76aa53415f05d889e0d281ae05766fb32ca6f9ab1c4926ae6ac324e8a462b78935aafc77aaab6abb709a2de81a6ab72588199aacc752aabc2da737a84d075c1e214681d60106aab1c5a3a9463c63a4636aa733a9ef9aa8ce363c05e3f05d9e3daa7ca820e06a9b05997c1801ce9e8016a9705997d1801c3422d7878e7cda0066d86a937239161984c8a2256461f1d99e65186c61a1879bd583ec29e0294eb73a48e2e0b28742734914e4549cc64048eb63b0a61283e6a8f1d181a67b16a8b0a78a39aa1ca262b06a834ea8f124e96a7f093806e0926a7ba7da1260936a778408896a936a736299a72a9bc58a691667307189aa25690ca2c7a671a9aea0a8676a67a868446a926a632bf86e168cda326a36a5f68199461229a816bccda63955adf0509c61669ea4e8a6596f6699ade65b859e6bc67f32dca7f1669d9a666185866c961a786999f1a95e3fea95a1b5a71e1b6a56856ea716a5b15ba959a95c572a566a530e29321a93c00a007818da92d7321229729a7dc7f2a7d57cb69f97ca1259a01a91c46296fcbf296f6a3f655aa3e8a59a7611099c9a90d956a8fd73e1139a7581ada9281a9955a8ec7ee1fc8952066641382ba412652849a647641382b84a69046a3769697be12b9a69a8cc8324ff5bf31519bf1344c7ee1fc819a26a8d11a8bc142a814d132549ad2344a4562556a2b0538249a89c1429bb6a230e2940967dda5a67d848a64d6a1f2f98d99a86d9b612299a9a7dc7eea7d8199709dc266a46a17344819a33e6a13528874656f630b00ca309a83d67657d849659769fb848a9fa8236a0b00b801206369c7623a9c66186a0701b818da80e9664d269ff502838a4b769fb01d823d9d0e7424cd69f726a8955a7cd4220e293a994cc01600e82b98e4c27e94c9e010c4c312880a391a7bc02200282b9a7ac38a4bc69e70e89265a78c08a55b695b8db9935916c07e0209855689c3e681e80a5521c9ba8fd532b071a4594a2d4864ca82764a245a701ba5c61694d032258d01687d8a262d85726295a1b01d845e0f958936249896689858a6865893624989e15b9a1d624c5a215c989170cd76612798ad682e08e72f59ff9a38131634ce3e77f8631631d956685848e5f757ab3198d7270c556f68297aa12a956d5ead78212497a95abd9fe64f56675ab966657b5887634a95a621566759b856a59956af59b963215a84aa5ab4583631a9e2629858269169e3166856a62858c764d98c661869df00b801205f59ff6a5849267f61b3003a1b1a76c0720aa69c711ca9c516cc5b2629668b9a2a9da16785a262169db63a85b266169d76c398da16c9975a74cbc66f869cf2f69ff5a72c4627545d572af9d55a71e36e166a9c3623849262b5eeb2da9ee96f2dca21d78c4a6f28e4a7eb4d273498e4a9905b7b2fca26e6de675b1daa7596dec2da7a79b7a21d5f3b39382ea18c9f3a83283818eec2a20c5639f3a4a39e8ee69bf50b93be1d19479a6ed3be4c8838e48c69b72d08aae04c66b70b4a6b67a85ddb3a79dd9a6cc1128828bc611b46d7254895633481961b58939262c98a32888c1a6bc00a0f7a04d870e1c20c569ab3a786e5682d94a682848e5f468df86083e5965dbd618b5a235fb996e1239a21669c56a15c99a568fc2b2a3785e5649c486915a5955ecda3e5ec9926127978d5ecc4aa12497b168fd812665848e68f531b4c6867a4d769a74ba83a64e869a35c79c61801ca6a801699ba66a99e694856a654699f167857264c699b69c99361619a45a65c65e1f069930be80dda63cb5a2d58d3d219cbc22198a8a3118aae209698b52594a6a61cf2a52b5e972d09e95605e69a47a575b605821e5d6611b0668d3a8468d3184bc4628325e772f49be1230cae22b99e762305d1b3819d193a6ce963a69d1284b69830e293d9a5ae96a4a0697f0e29415a40e90221d697b3c894fda5dc3c60f28511a5cdfb6002a11da59e9664f25f330029f31a5bc38aa5ac38e48669670e292a1a58c3a2) (ReplayFast.packedGroup 6 0x3c495c99adc2d273b83760ce9d9208f5da737895cd054c152a4f9c7e76943230a68321387c9763875da7054a9a50bac2ea76966a79b884859a4c27e4a25d2760f9d2667e66671e39b61137c4de60f65df3bf8efa2a1a6dd891c78e16dc3421b9415316da24605465cf0e491a1966c19e9a9656f23488f22c96247891a55f3a7a33a3438c3a35c8c1e1e9a55d7f3c0220b39fcd957c71a0faa41264aa171891c392891644f2d6a3ea8d690f5891cf3238d8c069a68dfe37c8f3238da8ca7cda32a33ca2464688ba58ebd2a218d92ad891c7f2a38620b4a186464ab5e2f3cc8e367cd91e9356cd5a6a059bb2e099b9744cd2e0669d11777e8766de5dc374e9f81726c7a615e5c8b1139939467c64618d943916dc5b605487a671f857916dc5b60549c7e28dc39250545b7722815228d85b5326cb160dd4c932bf837516ddc7e32685b528dca3632481513ffdb7a18b4c932af8e363a38dfe8828e9e726a3a63248c9b0e4a00d324ce369989dc22af8e8ea4a8316176a5d29734a3772281523c19e2e16d452709f85251f8e69253145b781c8abe38d8b3271f8392a4a93ca4f0919e09f85264f682da1e0a52e7a7a3da8918631149cde21c886361f09dde40b90323288c9a324900a3ff9b7616d85ba27da82227e852601a8a3610087e178bc1527229e2d882cabea19a3ae77b90762de8b8a3135e2f0e48e8271f93c277e93da46991a274b9e2e8bda8324ef5e2f2b6811230b8c167dc9f865e4a59e0b59bfa010843a813848288285c66e35c8b722a8bd770c702a4a5c8b05489e677087967229cf2099a72a17087ad770c39299993daa4a9dc24f286363788e8269c5dc39998e369908d2e5018d1a3348d2646991a22af8ada7439d2e7448c2a4ff9e2e500815e76483260c582d67704153054a4331e9a3c18cdce363c19f3566ecb8e34e57b3071a5dd054e93238d8b5a2798e9e1e39d227a397b20d092b20df8a6e05457b30e9a0b64ab92921c8878e45f9182799817a5ec83525f157b30e9917e1e39182799817a0d0837e82d92ae4a487223a79afa38d9d228cd99ba6b483de97497b18cdc9e60ac92a218d98d966ed29266e928570bc1c670b60b71e682ea4ac41532d1815181cc6f21c09505803d41e3ca9415791d52a3ca9531721cca235841df7f481de01049330678931667c3fe28d9e45640c78e8414d6735990e643a90827319c860f658ef2d8954e0e992dd2d8cb624e5559f39186292d8d8ee75ba00e63b9d6e502833256e8b6256794fa64095266678c3a754946a782c63a993599f56e9d6e502833256795b6913a80681c590356e9d6e5028332567a72691295b681ca44d567dd6e50287169cbaaaa8e1a80654995b6528aa1256f82ca7ae915245690123eea67a0db946a06581a6044959e26a824d2d8d5ba64098ee2d89ca26679d6e56c940a56fa86a5495b0b3a49b09667cb62aac98ed55ee56e0934b632d8957a6678e1256295b256e95b654994fa82d8ca21908cc66c6599f66795b52d8cb623d0a8d12d8d8ee55e958a77e990256c95ba56d94fa1c38b6251a9e0aa03607381c95b9833e35a9ad609b03fa599803eae2495600738da00d7d9ce362eea33563bd3964b7aa221d6a7ce63b590356e95b23c88f0e95749c790c89c563bd2de56ea84e0ac9f66a7f875a0d0957a2d198ee80183a2495999a53e952652895be09c9efe1cf95b63cf990163be84e0ac9f66a7f957a562a0ce1d68b3a53e952656c94a209c870e18f8ca282695b6abb9ca263b873e56f60cf833a9fd801cf3a801684f1c59f3ea7f60cf0d0999a8335f6772ca9fd63dcb1a2c786d955ed8f6ab7939656e9d6e502833255e95b672895be3c395b29c9a8c67d994fa52895263018c3a51a842e18e91457d9dca256f8f0eaaa95b155ed1f23c1a84eab4aada56795b255ea46e56e8f0a56f9c6a911a45280795263888cd252882ca2b5873a7d96adf56e98f64e592deab795b672895be3c395b20e2940a1d6a7c9ab7cf0656e8f0a56f9b5aa886adb47b8f06ab495b256e8f0a56f875e3089dd9ab4cf2256e684f56e8f063c28f2256f95b2342a45197ccb3e1c38dd271958f74e598f675b940aa1395baab494fa91395b69c99ca2a31952656f94a238b9d8a454901230e9dea51a644f56e94fa1c38b3e75b940a396a53a384a5f25498642ab694a21ce9b0e1d795be9139c81ab6c7568079b0e1d095bd97cc70e2cf9d6e502a44a56f8e26720912a44d9ce6430a5f2528838e4959ed255ea406ab76ad356e9d6e502833247c91ee1c58ada43187ce9cbaa1256f95267dd82ca456838e3ee92560db89b6ab4684f4e598f656c9d6e50295baa1394a2ab695b672895be3a49b0a5326adba13939663daada53e95ba56ca53aabca80f94e95ba56c8752528939653e9d6e5029c3644a913673990c2532838e95095be495946a94b9c8a7e1811215482ba867a80da13d39656e8b3e63daada53e95b275b940a1d5aaea56d9ca2a1395be549aaf73298eb5abaeada)) (q (ReplayFast.packedGroup 6 0x72192cd0a9c3a64ab8aae27587a647a8b5e37a82a688292867a392925ba83fe1c8878e67442a70e992ae2ab917e46087a637a91eaa0cab064a487220a9a3ae1e39a5d0a9c3a61e991ea460917e38d8e0271e8c2e3c18c424bb92ca0a992ce328898235b90e674b9d224208cd27f79f8e4b642a70e9917e46087a647a8dea9ea82a61e39e65ac1c1c21e7837e2bfa7b1ac0c69266d441b0bb841a18b5b0f6feaabd6b3db0e65d85866b35e7b38d8f3279e48230a89f46a2488220c5567f26a9f8a59f6af31de82da18a8552881a12aabc6aff3638251abec19a26aaa39abcc63218a84261559ccd903c19a2d5a40d733ea167336adf25a9ee18c7ce02ab7620b8c7a209956dd929566aef0a79fe1a47cb429a35ec31e287a61c687ad750c2da38d878294b862a1558aae38d86322758b5a7509b0a30b9fdea475d4338d8b5a2ab89d634b9d1230a9bd5357cd5e7b090ea2b79d41ab7ddfeab76aeb74baae3744a641aa7d5be3c495b99e6c786079aa9e25558332cf9831966caae380a79989dccea96641db0d0878689d81d9ab7c2a2a249f462089c49ab0cd0a8ce4bff2ffaabf27591322d0a70f6e2a70d7b6ce3a7519b8a7b66a237738ea66e29d4692e62db8b69c79a47ce3e2ab89d6310a91d42fd1f247b90be4b766ff33aa6fe65e691b8faa35a44467270a4826998bd52a52983fe51b66132558199449dd96449631f192867650f5f9b2048a21737cf2a5415c8f0f183ca1435a6f2858c4d569dbbe32f520f207a78ea6d4b4b066a129149cb4a7e6415314995a654081525749a6e1cc920e5735adb7958edd69bc52652aa93e149878677ca9a5569c6fa569567f33da611569c526a4f9cb2569815214987a66b655a714983aa497a93ea69967e54b872a38ba846a7f9a6e52a9c8e5695a6f0b49cee47f92022b6834220f8042967a89e51c567f14981525744527149a72698b9a6e0e4a92a279967eaaf93ca7b1920d59fd3ca467920d149e7261499a6e98b839259f8abe2cc87a6a468e3e0b69dde14e862e30e9b0a7378dc2a4a857a73c9da24ff87023c4826e2a4a6dd737c2da737a3ea755853a3078c0635f8d8a8c78696787691ba4a919e4f687023c49cda457903e30ea89e4ef67270e4a725a0fccb296467270549a6e50866db1a5a91988add4688a662f69ba93187cdb0a18c603b06589597b1c7321cd93c1467c72a1cd93d93fcd19e50f865e5314feb1cc872a5234f63a8587f280e8199183c16e49244e753194f252284e638b8cea1f88ff23fa9de23d89012455aac218344e753c948a33a87e21395e3b191a1f1326c2d22d79fd20778c9a0105a6f72caa220b48abe0548b3269b83aaa03a84677c9eb245c916e48f923649987023a48f121c78196736a726453915e2b69cfe6dd9cc640f9f6a09b829a9b680aa0778c8e847925278e9246047a89e48c5e3b2a48832a0f9e3a7b1924a1fda62d69bea2277c871ea19834220fa84610aa9fe05487a669ba0721c6aadeab8920e51d953279694adab8d43a54194c6191a9273c4a925ab7d47a54d9e5a52c5a6f066a8662af9dee2e28b9648491c646d91ae4798d4633a9a6dab6d53651e83fe52c6ad72a4a031ab4ceda65eaacf334a6724b66a23a8883a6aacdcb24ab67131cc8cea3b7a71265e6a23a8881520e992f24bb81f24a86a231498152738a70a0e992924bc92ae4bb87321c08f12736915e40f87c230ea2099c2c7a69c26a1323481899a4c9e69a469ff071a67d723dc8e3b7692359a96ea66c63b31cc8f1ea4850bf0b48b5e2afa3b242f833a82269236fd8636795516333787323c7a86699f8196071a9221bca9fe50f9522a65902e4209ce6458a7123b669ff1cc8f1e6fd919e795692333794c61f89de66fd68e30ea9235a1dce3e9cd686b09b9cfda13db0a18b68330e992e59c2de8e37a66b713a846d0c6c2d2070837673b833a764831a867a6b5965c2d603a8325811c7a637a9e8e47a4c9b326a54969bc64669b5ddf0b6a9216c2ca8a2ffa709149c15296585261e989e62af8e3e3d29d562ef82da811862a18b877a777452705485266c2a80f0ea92616c2e2420ea92664969b0a48f672748e81f248f4db736d8a89965c7a61498de98c3e30e1f050bf0b48abe38faad673ca72a41d89e2099a5951e4c79242f5c0f7038e8d149c1520e4a7261499cb20b69cf2768826e2cc87a63d2a24250794224ff9d561c08a92370a6dd995dc8ea6559ef723a89d483cf121c08b32378a65680c45279c983921e98f4a8908526a4a95c65759532a11a67ea1994ae071a28a51d8cde34f83fe67b4527149920ea11a67e071819a34fa80eab3952a47d81f29e594fda03d48e46d81f29e59489483c7022af8b324f69cda60c872a4578dc240f9dfe0c9a89e04493bd149c7022cc953648394225729212485a8469e594b214995099c9c7a69c99cb247a528f1cc872a4a367270e9a2424ab92f24bb92e66c2db0a73666df81f89f5890e2429b766e338f82da9db86299b7d5c6) (ReplayFast.packedGroup 6 0x28da8463b74a3728d8edd101cc620278be213384063f48ced096c0660964a3746c81520a987a671fa9fe72c94b256b95361938a369b295ca3d38d3e3389b2128ddc7e485921246c834220f82d273b8a36a189c7e0d0883e4859cb20a987a688f9c9d401e2067104a3771f91b2a7f95ae48592120d0883e0b49cee0548a362b69d92010a2060a695be7938b325619cba56689b678f825128dd1b272ca67e8a29c7e51e815254d864e1be950a28d83d640195bd46cc3aa46c5f0b674813a435846d183c1661835f070628b428525cbb2a587fa25a9cb97b0cb422875e7f3cb8f265715dcb199864e5315c9f0549536193921281d82d273b950a75795be2aca2067729c9d785d0364309e154f3dd1e6eb4edf1e991ea9c28edd4a3ce9297e4edf72c86fa79f928e0548e263c6a43219f92924f392e61f0902e7398edd79fdcb20a981521e992f219f9cca1e392ae77d92913b7ce263c6a77a3b7aacd79ec86a3115e5b2a58dce9b74c5b316a5a9781c71e77c5d879be8909758c88a80e5d5f2cc827e9dc53cf80f873279551ef47b93cd740ea3a851463705d86351e6c79a7ce46271898151733e07a936440b15b8409635ca966355c87890a40937ac7ee37a5c7b3a7a2456e9cf368015b6f3a8a285674c22e97155b3172a4754dacb624da55a32acaaed549c08679f42a739682a5528ccfe33c8d0a0668ba520de6c275847e71f98835350c77e350546b2daa7514f1ca727c24f9f2cd8f9d4b7ce3a7c152571faa191493ca7a757520f2eea659102c44a10249ff2f689fd47ccbca49351ef39693c5465ca9a465516333385da285514ba85a5c27334cfb6e28cfa95c51470b49059076debe07651171519ea542fc1c2723a7b1419ce9e1e2871a1b6503fa518c453a6c40e800914a860846d054c3aa054493333a8931054c2a6054925d18dc9b66e941530a9a93e3a681520a9863656d50332d58e5292e481b2d089d63a7878294b9c6a39390669cd8a7233c8cfe35d85561218ba61b7881aa1649432508a893fcc88eab74f630b49ceea4d4e9b0a9a9a537acb762e68f61328cae224d481774e8f0118dd20247f82d27e844271fb87f2aad431b3a69d850a9c2a60e48152205831a502839297388224f286f2328942246987a615e8abe5078e923c486364f09ec610993da0b69cf28f6a2060a493bea65902e7398eda65e8cd29fe9405109c6f21098c3a4ef46370e4a5ce469941e1e9857a18d93da38f8c1eabc46370e4a5ce20893ca1bc8ca2508872a18da925328d1a63cc8c3a8ca84e63289d764ef93c2755a2f64f68692796431b0ea83a60c6a8460ea8ff248d8deaa039cb248f882248e86f21098c3a48c4ff3a118b5ea1982d273ba91a8818dea2088342a7f883e0668ff201091be46d91ae1bc91c610992053fce67e77c82d288182927a69ea608b86b61a4a95137ac3aa37aa8b64994deba11882227582d22d78abea199ceea4696ea28d4ca33cc84e67814a370b4a20673b834271f9df220f9212485950aab680421bc8292ac09ea50c6cabe47c91ee49590be9e5a86654994fa51a86f20c694a295795be56e84271c88f1210948170a983a605492de81192ee0e987a647aaab20e992921e991ea20592f21cc87023c48e9237aaad2457903e17d8c3a88287c1205caae45f918279e44e73078dee740a8c90a9c1520a944279959cd90a9c3920ea83a60a98ca213983922af87a615e88168f693be28d82da76888224f2865e7a780d2469a5ce1bc9d425088f1e1099ec6a6590363f583d6116442738f877a18c84263d29c0d205c39220884e64f286f228d93da20594224678f1e3fc93bea27902e7399cdaa4a4ff30e484e64f6881650888224f28a361bca3b24f08636469a5ce1e9857a9f59f860b3829e28e815e5008caa3319a69205c4e60e48ff24ef88222d693ca4f686362758abe20593c25ba9145205cff20e484e6208941e38da5ce28da64234688160e493be50793ca1bc8a361e9871a0f98ca60f5998a331913232f481734b9406469a78e3348abe0a7920e28894021fd8816a8c91153fcc4e6973839246987a615ea7d62089f860a782d68038e9e2d693ca4f686361bc9ec26fe93c21c887c240c9cc60e4a00e50793ca1bc8a3627587a61c68ca670d9af63708cc6235a9b5139dcb256c882267488220b4a7d63fc9cee8818b5e2758abe0d09e8e77ca9fe99f883e5ba8fea06584e61bc95a24589c7a38b9b6d568ceca34f819a529a62e47d95a20108cea0a4826a1a499e971ecfeaa7f8f1e45887c2aa4949d674c3aa48f925a48e86f28eca84648d55b30b483aa71f92164849fa249951b371f9265328d5b250291f247b925642fa79654994fa1bc9c7e56fa3b27a394a10a9c3a61e991ea4b79cb21e991eaa0c83a64ab82a64bc8f1e1ca99d24a88ca24a1a70a4a492ee46c870267b59d31e991ea0e986f28eca70a4a44ca3a0c83a60a992f23c787a647a8b5e45f91820d0a70a4a492ee8b691b23378e3a38c9156aaf90f2))) (q (q (ReplayFast.packedGroup 6 0x26788968f49dcd316c1363898c594b5c13653692be02595622cf92d64fb92f6553827e80c87027968a9244a857a557953e73981167629e9e54352f704d92d64fb95622cf871a53691d647492be0258ab256892f639b955e44c83f653e99920f594468f69576543980e12a8eb553ecf4a26d95a244c83f64748b4253691d655da3d651183d6590997218e950e0b6a91a526cd8a18d52f715e92d702581365588e922cf94da4b5954e09fa0321c09e5a28c8a9244a955e54f9ce63b48cd226595463368c3655652d704d92be0b491d64749fa204d92be5688ab20b4871a49081665f08b5e7c19fb69e752d3364a17146cd1b24bd8cae4b451b33298caa4b549fb15a97b9116c266867409746c92f204d95661168abe54283325758b3e0258b6209f8de20e3926652695ca98c913e3e89e1290689faa08959a1fd958604589b271540975758b3e11681365598332416809652695ca33195ba5668cae05b950a60194fa60ccbc67fd55db38f805d53ed59a32b816e60194fa35955bb04d956611695d62cf905a025949a33195ca5668cae05b950a0cc97d253e8f9e35983629559a2553ed59a25989827869585359cb3e3e7836209ba3ce6414097485921202591322d095a20fd949a55d94fa57595ca329921202595865689132485a82652c95ba56b89760698ce235955bb2d089d62d5899e225a1027a59bfa569557705d91120b382d678f54fb57595ca3299216484950a53e957651e83d6896998955dc81a9ee814e82c54fb57595ca32989d62af9216484950a548947a0f5a64e53e994a58ca99e1a995a5548e3da206a7baa6c81ae71154fb0f58e82654549b5428f3e8ea940b9f293f31a49a55116d5d2542813655983325758b3e374838e499845a2d88e1209fa392780959a42a9cb63e991360d8a6323ae81625728c8e12aa5927659951116d50a57495d637492122ac845a5729c3644f91363e890c295093f251e95867e1809609ba19a566445b2ac950a57495d6374845a566a5ba919958644d90c24fc445b2ac950a57495d63748b3e48480962d0958611693f24438f960d8826ea4b8a1a7e18b8285b53f32a7a5427ec947a8f69535116c9b63748162969a3d6034947a0f5866e950911a3f68459479e9de86751b304d94224bc9d6e559519f0b49c7143ec38e49750cb0e3923d419d5829019475416c38e4994e6f0d98e6d3f4ca9e3154f4f1d086653c6c67287b4edf09b827697d8b6139cc66a18f943d2ffc9d62ff4ddb20b883270b9545318c1e68414c5b0e49cb25434be333a8972067a0d520fcde237695d91d9c76e83081e685a470337886fb2cf9c811bcc7669e18b5e833466737483a5189dfca2d843a72cfa39d0e4c64275741370e981350a9c4aa6ae41df38a864e39c41370e48135054d7326a0885269f4137077941e07781361c086fa0a98ede726815272593da193862639d94090a9c15207793ca19986f204d8eca0a987a62f846fb077815204d93be19e86fa502862650746fb20f86fa7978edd20fc1de4ef81364f2815219e8f1a5078b3e3a48dd295f9ec91bec1de4ef813646793da1be815207781363c6941e67b9cd91c0c1de507883e3b782da04d81de7b181523898b3e1c09d8e72b940a374905a4f2483f04d81de7b193da3b287a61e8815219381363c68eca0a987a694f41371be8135206c1127a6aa8a7e1413720681360e48ede0779dfa50841370e481de508813620682a61e9a3de05481de4f6864e38a8a8605481de5078f262cf8ede0a99e82416826e50293f27d54137206883e04d9dfa3b743ab34290c904dc39220683aa0778ede054922e50793c24f68f261c88e2a19387c240b903640290c204d940a0a8999e7e193bd206c3aa20f839205482a63a787a62069dc677281de3b791a246993ca48b941e4f68f2638a9d5e8f7940a2978a86390831e01790660d29111206c39231682a61e99c6a3d481de4f2941e71aa52e0a987a643e815237491a63b78d761c69a8632b9a8e500881a3844c5b077815277283924f2941e4f093da1c88f2678587c128dca9e2b5483f8bb81df3b7a84628d8ede72c8fea1be81523c68eca0b483423188ada0779ceea7f8cee20f8f4e46d948e010864e0a6a59e760942e31694993d3ce263c68f4e967804247191e61939ad93d3ce263c6a5361f09ada40d945e54891e6430a5aa01095760a69d81077e8e23188ada3fa86fa0548e263c682d23d383aa7aca59e45c916e48f81de1939ada4944f4f3fa86fa0548f1a94d87c240b9ce67aea80d318c3aa3184cef06681c6a7da389318c152318948e52294ae3749831318e0720549dca3fa83423898f1a0b482a63189eb20658cee44a8f4e4989506481920a73b811220f9d5e40195b93d3c2d20548b3e3a486267b294fa48e91be4709cee044883e4014cef3c69082739a7127ae95aaa7f9261318ceca1e98f467728fea3898f1a0b49b126bf869668a9eb28a299de133a30d14fc28e14f9ea52f8e23e1c68f466bf4a37) (ReplayFast.packedGroup 6 0x96e85baa8290322be8afe40086b6050995a922a6ed400e41240086e140cea4e87889d684f92720639bfa05181428a899f69049eae36ea5b67eea8ad339c3ba02584be07381d675b81e23d38cd62d884b22d0a1aa4b587ca55d85bb5fc978a15aa0b21ad97e10eec09612f81ce0759d6e0788f4e3358b622ac832e0ee92d67338afa2bf9f86a6c9f7e6f882d62da8b722dd843a017a56a20643bb12f81ce02581d675b81e23358b620ee832e3d384b21f6832e3d0a5ba16eaa0a40c8ce61d0953254b951a3a48e2641fca9e97c4ce73398afa2bf902540cdade05080a606350275ab86e6400c55e3f7cb729f74ce72aca13e49c9ade5ab91f27f6a7e916ecab2339874254c952e472951a54885b9339e87e5fd978e1a8856a5f943bb02584be07381d675b81e23358b6212c8b424b58ce63358b6286a8f4e55d83b93d3d1c647f8f4e4814ce786a95a22d089d61f186921a6869e621996e0a4a4e628e9576227960a2c94cd72cc827e3358e2e0e48742573870272a9f75335d532796952d12cc09612f81ce0759d6e078816e1d289d62d084b24b587ca8e181628b9a0b2262e4568dd474b565951e3d3959112cc09612f81ce0759d6e0788b424b581620cb83bb1f6a1aa5688b422759d6e3d089b6969a0f68f5824a03a83ba05784b247fa12a1bcc2ce44444b312c874254c951a16ecfd250f44b319995321909a5d0eee4a6a1f83ca1ac814e4bd81fd0cbc7c64fc41e3572941d075d2ea4bb92ae199873e1d092927a39281073c1ce12f809607581e20cb83370e392610cbc3323a483360e3923a492832e82e9cf244f826e3e8a4190cdce920cc838e497923a492866682e87428e4913e48f8b623e89dba09ba199078c1ce12f81e275b941d078c1d6756860e07384be0258e920788abe0cd86f20b69e9e73c8e3e48b940209b80721d4a0ba880863244f8fa241fa19a88e898a501941640c8f3e30ea7190cdc1e2075818a073964248b84be0258e9259094024f68cae82e912a7399f761cf93c2a318cc6aa541e30258e920759d5a183818a07384be0cd9d6e4f2922e50694023748cae82e81e244f866e3e89e124ef9e028178b624ff9dba261826e230a4190cdc1d6183818a07396424f2941a50093da3748cae19081e35ff91f25fe41d707384be07584b249841d707384be0cd809607581e20cb9cf27a78072880826e38f82da45c923a45b83323a48b3e2af8752aaba73a18c913215580b26869bfa53e8bfe4968b5697e925244a913e7c38fa225d83624918162586432f48e83662cf923e38b9d8a3ad91523299012496a8c648d8c3a77aa9b9078c38e075c1ce12f81d675b922d075c33607384be02581e207583b9078cabe1bc82da8fa9e9e73c80721d4aaae4698e3e3a487529ce863215580b26fe8bfe2d5940607893c2a31a32650541e32d584c206781f658441d70598e922cf81d62d8827e1c0a03244a913e28c8a927398fa27ad8ed20d8871e334832e7a893da4ff873e26593c2501a8c6a309415075d1322d095a227581663a48abe75b91a246993da38b85ba44a913a7398fe67ad8ed21c7873e33493c2a319416329a8c212d940611c8b560789bfaa8882ce07545bb2d092d63a48b3e98d86fa5058dc23cfa5f671d996e0a4a7e10cdc1ce12f80960cd925e48e92621998dd21c786fa44a913e44d9ce678490027be9e023348b621d287421d1923e48d9dba09b85ba48c9b6a103a51a1f245bb0f5866e16e474b07384be0cd923a49780964988dd21be913e7849e022d88ab245c916e48b919e572433707384be0cd84b375b838e5074337073838e12f83360eedd6e4f243372cf84be02595ca0cd8b6209f9e5a75b94190cde1aa76e826e17d8b3e059813675b941a1998dd21be912a44f913a7398fa23f99efa0d8832e0cd99061d290263f784b25058ca633583ba12d44b34f08cd2468875288687ca5018ce60ee84b24ef9b6a103a51912cc3d612c59077be8cd2468aaa633794069089415572c096572964375b84bd572d41a4f68dd2190a57e1be55bb37486f953ec7529ce855638f863245c916e3cf8c3a301923233e83d65939b094b5cab2765a68e9fa4e67394a8a9073d21a0e3928207392ce48684be02592ee3a4a0ba44a913e739907e88e92da0d09cb283092ae316d2922b8c73e7dd41cf486838e486928231692ee4a884be0258e920738b6280c870228ca09244a9ce63b49cb233492ae26592daa308c364b941cf05984be0258b422ab8e922cf917e460875a83b9cb2841a1524ab81963708e2e1be912a44f90827398fa23b58ed21cf8cd24a4876607392da7f8a8c209b92e60d88c362b8a7a64b24c5b4ba92ee02592a237486fa44d90c2aac92a23748e6512fc09604d92be53692d653e8136550956205b8b3a04d8e9232ba0ba44f913a3e88fe612f93ee0cc8eb6866950e09b8e6e73c955d12fc136316955ea1994460f584bd316c13647591d21998c5a1c7a8a255354fb4b5818a04d954205b871a5f052f7)) (q (ReplayFast.packedGroup 6 0x799a126a369fe2331971112cc71aa0483421c6875a2d781d6275809609c82f63cfa0ee84184b27a381aa629a8da0aa807ea2c86a21ac84860ca8a0ea6644bb336949d12cc0960e882f68e6a44283492663298b3e3a48ec244a9ce66fda8c248da0c249441d702581d60f4c2e60d2c2f60e2a0e27bf941d0b9c38a50841d71c681d6a0441cf0738095075c71a1d680963c682f63d0a0ee7538a620b9a3160739e8e07583d27bf95320d294ad0f4d52e52a834b1cf9a5d075c0963c6827254d95d2575921238a8aa62cf8dd27d6a0ea4478cae3e3959a7d489b678fa581073c3a2a79a4427bf925d025c4be025a29207584be4a89d6e0d2409707584be4a89d6e4f2833207391be47080965418e920d287520b683d22afa7ca73f8e3eaaba7d653f826e81e8632275911250ea5fa44f8fa2114a19a05794e90f4c1d607384be4a89d6e0d29ed253995022a7809638995063a48b3e4f28332719a53a76e83d209b868253a434b02581d65418e922cf93ca0cc81ce4a891be47094c60b28742762914e454915a3e59cc64308fba97ea0ba0db94fe53a819626d9e22092824ea9f94e6058817604480ea0d8804250e826e0b3a5aa73f95010cbe6b20f9808a0c541e387391260f941d707384be02581d60789d6e0cba3868a4a3aa2af834a7e181127df82d60fee62a813434b754834a91894761c0943d0d2d3da46393bd0cbc1d612f81e22af9d6e07380960cba3ea38f87520b69e9e73ca3daaaba7ca881862a18c80d203aa6b209b8292275a40e1a883fa28e834a0cc84b212ea12a0579d5a33196ae55b836a05883623e99142189a60e51d46270f5982512ec4326c284522fe942aa6f96d912cd5c651ba7ee114a12a0578cc656396ae32b836a60a445389c9b090d2d41e4ef94162cf8e923298ec20f591363f584510cbcabe0d2832e7e1a9b20449f7e94c8a6e29e82ce0b58c3a2fc82ba867843a006808a9ee8252a0981ca4108e8231089be55ba61a23388ee2c986a6a66432f0d28b6275b9a2612c84ba0cb953250f8de20f599523a099550d2c34a7e1a9d275b834aa6c83c62af9f7e2a0811230e86260cc82d67e182920a7a04e1058c2e1999532472952a329881a548a12a0578162331824e547896635946671d59f860a4829e1d0874a199920a2069bfa6e2815e11e90251d2c7421d595c647e8b3e3ad881a323847a5ab46277e182920a7941e4f691a65058e9238b881a97e912a7399bf6a308ed24f09406334a12a423434b2759d6e68984b212e832e54ca95e472952a50f8ca60f5994a58c995633187c65688b4244c957664f95a692983460d2a5590cbc7420cb862651d870351b86672cfaaf5189c3d618e997512ecf3e50244b34f69e0a4ef41e307581ce12f809607884b28a492ad12cc4b22d886262cc8f3e4b992ee32984b912ccaae4bb8b3e12e8ca632b84b24b992ce4a18f3e2d083d6a379991078c1d607384be02592ee2cf8e9207892ae72c92820cc86662d8827e80c870228ca09244a913e30d9ce63e892e673e8ed2906929233692ce6d992d9199dcb24a087524bb8e9245f91822ab866630e84b24b98ec244a9ce673e92929ab840e6da82e21a8a47a84a810211b87da3a09125199caae72c92821d492ee4a19cce0f5a8d64b98ca6652993e3319d161d18c664a4994e9788cda4b641e34bb8b3e12e8ca612c92e630d81e22d8a09280c44bb3a48ec23ad912a4a09ce67a38c5912ccca630e92e50eec75a8419e667a3810293241e32ab92867339e09075c4be075a29212f81ce0759cb202581e20ee833212c9ed275686662d8827e12e9e5a8e49595199ded20b68ab276e9f7e09b866657395923a486838669dbe82e466738986668668f9a3e990c245095ba419466756595723f4945912cc09612f81ce07581e27b483d22d884b212ed5ceab5957d12cc27e2cc8e267f190990f4c7529e182da86a91122d087da5268f410eeded2507941a4ff8a9e80c8c562d8a57a4ef41e312f81ce0759cb21d480964ba92ee4a08dd219986fa1d1912a44f913a4a49ce67848fe67808b6207883d27be8cd20ee92ce05b8cae12e8472144840e1a09bc687397fd0eedd967be8cd297892da7c792e60eea5927fd8c266f143bb8689e76823a4267f841e312f92ea02592ee37486fa44a9ce67be8cd219981ce0759cb24a087464a483ba4bb92ce32b92ea37487521f68f4207884b278c840e16ec22e11b44b34ba92861a083d666091f265f41e34ba8d9607843bb37486fa44f9e127808b6244a9ce67be8cd21999cb24a087464a48fa23a48e2697892da7c792e626d9cb24a083322cf81e2058836209b8cce41f92c9078c75207886a26da86226f08249078e8b2144840e1a041d707384be02581d675b81e23358b6212c8f4e0ee8ce61d287ca2ac85ba4b58afa2bf903260390023d050337659ff6a73a1f62dca4f228850035fc90026018cae93095cd400cd928f5a1a116ec5ba6bf9992603859e15aaa0a6d398de6ba45bb2ac8f42) (ReplayFast.packedGroup 6 0x38da661561d2ee3c392f13c5cf165748f0e5734f173c58f22575557f57996b9494d4aa3c894ad3cbcf2e5578f2a5734f2f3cb925155cd21e70e55234748f2a481551f5469726673551b54684469d29971546d71a110974153ed4ba9ba9079502d40a54f4f2755f8f2656054bb51d94463c4947952dd49e657856e61b549f15a859a630420b082821e5c2549baa7954d50aca5e9e2540b5608f125615407525a27e52b44db50184da67a84c668d540768b9b2e13399e1136c4da13499ad3adceb61feaa9d500dabe564537731f8be62f1937634e53ff7fda8ed4fce34647e53d711197314ecc21660f4e5f6a19a8e3aa9a5a39795cd4e4c3c20f2a0ad4ddcd2e06683ca13ea0094b4cdee71d52cb2d0a945335ccd64de52734db93a23c993a5494cf2255852471f79c8548ac3c2743a4e1487cb5e9f1509b4269241484cbe62f18c5136ccdb2a2151ff5569e7e570516f448862d359d16e55047bf1f79a5a35987be4db507b41e9445467e7c288f519752e94b5463c7969204f730538f7145fea824db516f5668f12565514383c93a144fd6fa5d488b65d3513b5eb925d449c12604b8abe952511f52ca27a52b5113570a6be571507b41e947142ad6d25b289ea588509b4988f26497507f6cc8eaa6ca507b3c99475419c06e7174fcf6c58f720d09be53dcc4ee41e4bb70288fce3dc818a7188202a6498a91ffc3ca6e2406b2ed806a111809e21487fe88c50332f98466a44502724188de8dda2de14899d214745232ee83ca8b780b28a5902601b9bfa14850271199bc13e8c0b21198fa1400cd8e7454fe7141a1193f4ea0a7404fa72f48cc921cc8726eb4fa301b823a8ab4f9b2f39f4d3e3cbf279b4f4f54394960ff9445270c84e270485b2a488593c6c9466e54ed35508eb755387fa54f4e9b93f95661d0950d39cc79e343a5dd048c06e048419f0679365376cdda3368cde4cc44bb39c8cde12e4e7356b8ce252c4ddb4ec933a3389391359c7de69e936d335d3763739369316d22a337921d12cc4b2a5a4c572dc8b8e32f4ae725d9ee12a6e9c261848cf4ee86564f5481b2cca49242a9cb63e991360d88ae693e46830aaa68692543d3226a6ee63d43bba399bfd0d2c136536409707580966a441cf20c8d5d025c09607581ce0bda96604d94da1f281361d694d9073c09620681ce2d88a9a0e2868220681d67cf41cf073881a02581d60bd83d23cf8c5a7bc9f6e0e283ba3319d36233941e5008c560d248cf33188ce85ca8ee2db8b76022a6ee79943bb025838a0bd8c5a7db83d22068f3e07381d6a259132335941e50594222cf8e9298d912a73988ce0ee93da6fd8e2ea3093c29bc8ce798f9405335c2f67db9f32233a0ee78f4c5b20683d23cf809609c81d63168cc663c8ca331595c632a9595316ce8297d4c573298cae56343d3073881a02581d60bd8f4231583d2316807e01c808a4b48251316e0ee0aa4c5702581d609c98a91d9c07e01ca5a5073c81a02582f60738f3e0e884b2910a39a4998b3e3a4a63644a9ce61d9a6f238b9cb283447673348cde33692361d99251233e62685ca62282c481b025827207582f604d95623d195663d28b3e3a49196553a3c262a9ef247a88ce5509d3605b8cae6018d9292c8819233def28f0813647591d244ca626233816201fa6867999ebe1c7837606581c207194965518c3665e8cea54f914e4558dda3e5908a3288361233c9b685c881b092a0b21d2c1c273a434b05b9805075c0960bd871a0d28b620ac827662e80961c6834a2d882762cc81d60bd87c654295063a49e5a5408f3e53fa5fa44a9ce6206874a531481b3a49bf6762a8c252293ca31894f10d2c1d602582f60d2874b72ca9650d2c71a07580960bda96602582f683b9d4e298950a54194c67d78e9238b91de7a394f25228cea3b4914e73186fa82e8dc253a8b4285441d7075871a025834a2d88a9a0e29cb21a0d42280c941d0d2c71a07587520d287d9154ca0e6ef434b025871a07587529e182720bd9cb20d2866a19c838a12ca0e2507942246993be3cf8b3e3a49416329a63644e90f21549ef20ee9cb25079416329868233194021c0c16e5f446833298aae38f9cb24698b423a693c23378d61154ce3e6ee85527658bc68d783f63319f25154e786618858262b85521a88cc678fa54d0eedef21d49d3601fa8960aa9122a12434b075871a72c80961d4a7860bd83ba7cc838a508834a3cfa9d2507941632991a62ab966e69a8cc67458b422df8b8e31c9b0e84fa8b1199c6a269544bf96d95a5075c0961c681d62d88a9a12f863e54da03254c44bf02582f607582b20eec27262942e73a49195075c0960ee81d618fa981075da760ee81d6025871a09c82f63cf84be0b998a60e293da507941638b8b3e3a48ca698d912a7399bf6a30a6f29d09406334a5e274d8cc6500816e5fe42e70b9809512fc09612cc38aa5843bb07580961c6875a12c863e39c87da54c91ca471875a2ab82f63cfa0ee841952a329a1ca06a83ba))))) (q (q (q (ReplayFast.packedGroup 6 0x9754183300879e3568d5682c925213284da04e87760604d571f78d55101d9fa6a284065cc4d5b1dc8511355c18630e879f355879e65a4d573558185251dd7a2514d5782c9f0a1454c031f78c01353cd4e6a04c033009c85353cd566a24c031f796de06149cb465a4de52c49c731b89c5061c7de06141ef499925a3c39261061c18607b911124fc4ca145a98907bd4a666d41870328d8ea8e818607b879f66d99fa1339a8907bd40665a91b6436418706181eeabe94ba41e91ae43641ef061851252e879e51192320e793bd061c516547818608ba0b1061c516144a0b224f813a02aa3be01b818626581ee30d879e88f493f546aa66645487f12a980d032c0ca6a447bf369a435032c7de1ef80ca24f83c621f8d4e35689ca118a12e2f18f2e56e89a6721819a80285069ff9b7a3c649cb24f887e2728d4d1efc93e1efa8ee85c8c0236087de21f4d8335384625704c03032893e1efa8ee3608d4e39c47bf1ef893e1188e4624f8c0282b4e731f795c9360cbfa13c9c6d21fc0ca57247bf24f8e462fe87be4dd84311efc7be24f8d8239147bf24f8e4683280ca1efa28e4e49c851efce4624f84f282b80ca0f187be3568f2e2f19bc656e974e21f9c863a38df274447bf24f84f282b850603287be04d83c64769c862f18319391c7de0328d4e5724d8314187d5032c7de032412b59c8451032c12a032893e11889cb82b8c0285c40cb04a8d821ef813624fa0ca032a8ee40c824627240cb24f812a8328d822fe83c63918d0e33ca36250da2f6570800a032986a82b83e62f19d3a5289f12277922a5e39211391c12a24f98ba39c84f288b8c7e874943689480c67de89de3919b0a3a1a23d39ce2fe82b48734ec973104ac7be04d893e0f18d9a2fc8e72a3ba1721188bc66058eaa26e89b6314887246a812a24fa1721188bf22f18c525028efa359412b1188bf22f18c528a5a88a04a9cf21779d553bec93e85c87be04d913e03692be2af8bc611883ee002808a79aa2993aac93ea3ba1721189bc21ef81362728462220807690e4e7324f8d9a0f18fa260a97e6abe89b687d98c239c8c269059dda94284eaa93a04d39cd8c224f8e7271aa2f539cd7e6abe8d9a24f83c6630a73e60a98162ef82321ef813613a8e723bf8efa2978afaa51956241f9a8e3aa93ea0da9859630d6de36697e626d893e630aa4e50d58c324f8d9a62e8bf25f989ba3148fa2630a6aa5f858c324f8d9a5f989b666957e760a893e3668fa22ed97e663d98c213b9c6a93258c324f98f63668fa230e98c163dd7e660a893e3668fa20f19bc2109a73e630d74242658176f084262fc83c674e9dda94284ea8bd57e760a8bb624f8d9a3e897e660558bb307a23d605c93e1ef813636698ba06289ae52e981649058bb3e8973160ac93e82b84628bf581703594095ffd5c271b57f72fea69e80b57e37a791e9344cd126bd578f8d591e9579d762755539361a85794ddc00a7414f1b61a91e93bdd242397c136488493f6a4893e66d4d130c098f12edc14243549cf9bb87d524fc7de24f49479058ef124fd78e251a17211a8bb62518f2e85ca8ee1ef81364e4978e3978d4e3568c7e2f98c2e5d38f1a8d189de2e692d2721a282802937624fa3762d1899e272c20a49049472ed93925e38d122518e5e3538d5a11a8c1630b8c4208e89ca82b89ce2d5893e31f88f28d189de2e69c868dda009251cd122ed93925e389463978d4e3568be630b974e08c97f25f8899e7fd819a7219d3a3bd937613295e6346879e74398155f8d78e3108d4e35689be87d84ca7218d2e57949473448bb61ef81365e38e5e3538d5a31089ca2519742490574f38d9c855d0d7e25cc4e5f2ed95c9344cf2e2edcbb685c978e11a8d122eda5a62eda1725e38c3e6eb87be04d9a865f09a7e22d9541344d78e2ed8c3a1efaa9a4264bb72eda2d65e397f61ef81365cc8c3a6968e5e0c1a0a27e192bd2edd7f682b8d1205093925e38c3a5d3aa0a5d0a126366823282b814210f97322ed983d5d0d74264a4bb7027818e0118bb66a2574f26d974e36657f75e397f60208c3a7c2817e050a23e132a50265a57f782b814278397f311b978d4ecd3b26a057e782b814230e8c264e4818a05f801a426a23e7769ffe5cc97e213da9715f8c21260f57af02b80b5356cd5a6a151ab46a97ad5e2c0769175467519978a51c57af43694b95e3d7261f79621353cd4e6a1578b3c294795d8ce7a3a19761529d4a664e57637309125353cd4e6a257275c999b55d3e1425d0cd0e88f57275c994a68b599395c9d7321129a595becafea1654a71109a59082c20a5d882125be525349494a55c2c96227243eb0fa83e62dba06d440cafa44056db0c591e93cad36e3ca93a5586cafe7e455cb55681364e75523586946d47fd52247d5113572946d3cbcf2e47f4f173c591115aec8da705564352581364cd56234c88136511561b9e09479584de4654355e7a619495572d4463ca9475570dc6a87448672c2886556ecbc66f355af) (ReplayFast.packedGroup 6 0x50d80d6060802a04a80be0f184ee14087de032a0b2889822e18281228ef8aba0548f2e88fa5128168a86935415308b81220f1860a01ba22696f82da57940cb04a80ca87680d7060802a04a80be50d87de060802a04aa0ca1408152463a23e53e9c8630d940a10397320358ef5103e23e07097e1054c02a060a5be04ac18200a83c6032812a103815211787de148a87a82c8efe88f9ae67ff9961054c40e04a818200a80be03285061428152186a87a82ca4ae847a23e342a83a813461b054850604a818200a80be186874a92b461b0548506060802a82ca1123dc41531428506103812a00a81820f180ca1f7a87a82c813a08ca23e6b9861a2ee8946054461b02f861a14c474b1f4a4c9186e71634281fd142c522103cc3a103412f04b8d65103c182119812a00a87de141a4ca4919e9e9c591e904ac02a060850a140812a1038f2e0f180ca2ee8d8ea8e831a88f440f060802a140850a9ba812a10384ee032850682c8c4230ea8f61d287ae9979a81141c462060412b060812a00a440f060802a072819a14083c6032840e2ee8319103c18200a840e04aa23d103c18200a812a103850214284eea918c3a82c823235387ae556412b14087d500ac18204a802a1419461148c7de3cb4507060846604a44272da8d39108c136aa0420b297a94504ac7de5d0812904bceb6502412b04a8ef500ac12a06080ca00a8d7236387de04b909a21ca296463a23d04bc0ca00a8d7210984222ee81822fc812a0f18c3608280b204ba2960619d5601d806e82c8c7213a8ba636ba875082c12a00a80ca36388721f78ef500ac0ca10881822fc9c4e2ee83c600a85061099dc2721402b03284220608bf27138bba04a83c6810a29a8a5802a1489dc2082887207b420b06083c60328bba2fc8422713a0428a6802a1489dc28a5812a07b820a23d89c632e45238a6802a2fc9c4e2ee8c4e2ad83c63199fee88d9d46700442304a818203284661f784223638c3a21c9099108c7de1488f2e109818211980ca2ee8bf204a83c63109dc21d2842208245231f7818203285072ee8c664364423a3d887104ad07e108818204a80ca3638bf235e442304a81820328d8e108a5123c944231088f1e88f4423356812aa7d80ca41f85068c181820f18d8e30d8f561089032148806e7d0851a8a89672186a66a3f44f573638f278a5824d3c7c182810a2963c74d7b89b824d356cd5a04ac0ca41f85068c1818235ea2de3c99d2650b812a4944f2797480c904acbf22ee94368bd8c4e0318e3e2ad812935ed07e4918d7a1098f269148f2d3c9c18235e80ca7e083c62fc8bba8f88c4d35ec1820328c662ee8f25355e97e4e74d3b2df8cc9300c34247a45071418d5603245071418c012fecc722f4a6a5141d07e06080ca2fe850635e824689b84f2876a0b1141c18241f8f560328c6682c8bd21418fa234e90db3c99c8534ecbfa34ea26e97f4fa33e88f572fe84f25ff4507060907e0328c661f58bfa9ff85063d5507f06084663c7cf1e0329033363824d251cc3a2ee8cb2251a23d409c7de88f4f1f3c78c0349187de3004fe7003802e38082ad3c7cf1e0324f272fe83c634b8fe5060c1823568f25136c4da4644fa37d88bd282c4f9b04d8f2b3ca939d3c9c0ca0608f1f3199d153c6df6a15e4eff08b9ee53bed2be196950d3bbd55e04d93a13aac0760944e9790b9d0d3a1d28a9a4827a49a4e738488251391d3de3c393e1360ce9a4fb4d5b35c80c9101c7ee1fca611060c7de0608406300d5ae3cb49cf2ee8945060c0ca0608406300814205389ce355cd8e0924c038069ce9273c0ca0608406806a8ca8b7909a5f08d8e60f820e6a0474b49692423c79265101c182032874a300a02a032a2d631c8d8ea8e8d561018d5a88f913a812814e2734d5b2ee8c720f28c3a3019d468688ba67439b6d355e1228b7a3069cc96dd300c0ca0608c72276cbba332493f3c395091d2c7de1d29c851e7e84615e474b88f97f2032818231c83ca30189da59d879e032967631c83ca2ee8d8ea8e9d4630189da30d8cca409874a2afaa2a0f29d9273aa5e27f3479f30d8bba363aa3a7518c3a449806e45faa9a3bd474b09291ea0538749060c7de06045bb2c895a5061cc3a30d8125060c18206195ae721418306180ca0608bd20f08c3a3638c06a8e9dc25c994b9132d55294141871f781863cb44075cc97c20889a81061c7de060a23e061843e3b28d4a11a840666d418706080ca0618bd20fb80768c1aafd061c0ca426a3062f483ee01d97325f082223639a81060c18682c81821328c3a1f785b9132c7de060a0b206184ca16ec5ba24f44cb060a0b206180caabea23e132823208b8bba0548cb22519272136c136474415330faafa82c80ca3e68cca0548b9631b8c6a8638eee3bc4153a97940213681523c944db54f896a55144cb132851665a41831f78c020609f823a580ca31a8d5682c818647f9f6623daa3a7dc41833558c0282c80ca1e78d5a06088de23d925213284da04e8776)) (q (ReplayFast.packedGroup 6 0x3588d4224e4d633348cea99c9545073c7160734d4345490124388c3a5114d1b8c78abe965879278f8c1e885a83e88a4c634c581364fe4aa32b689b60579d920c5a6c609349970719c2e2a09eb11e5c102a6b47932af902a8b883150a9d9560a997dd1d2d01e3db472791f831d1c8c9b63668c069be464733489590bac2ea176c7160ea42eb03682ea1c59566135c1364ea42eb1c595ca036871672182ea17084d6174936e00193a1174c13640c955d135c71632982ea0368f4a72184d6170a31e1748e921ba93962cb8ec244a9ce65329d8a4cd9dde4d645d304d928e44a9ce65329d8a5909dde54344b712d93a1170d3ee04d930d135c2ea13545bf4f6838a4ab42eb0ba871657242eb0ba82d28f287163c3964233785d217087324db955e16f928d170ccde3c38e923b6915643c85c1174c7160368f4a3c382ea2af82d273f9f6a4ac9eb2174869667498c5170cca635845bfa2091290bac0da1ba871672182ea49e936e1869cb24d642eb1c595ca0369c8604d83424a3912a73982ea5439ce21e4955e5258cde7be42eb4a3912a73981363a49bf67dda8c2525871e3189545073dce247a40db0738e2a03641cf0ba80da07381361e9919246690f678b41cf07385be03681360ba87a65728f2a49e930e3299dfa4d6872615e85c24cd85daa0d9321176cada46691929f58c2e9679f862a082d601085da74b8c424e08d6a4e39f8a7f7908d170c1364648e361e2a6420e18c2e4c8a5d21919b05073c2f607385bf16f80da04d9c7e49e45bf0bd80da04d82ea38d87a61ba91925728f2a3508ca6748935a334864a9c293361c887c240e838343c8d61073e932036c7160368f9e073955e47491d643d41cf07380da3e7955e0e082da393874a16f9cf21708ffd1d2d36e4fb8abe0e3a3da49045bf2af87961d241cf558936e2cf8f9e5578e360368abe16f955a474956232981ce3c1a69aa2fa66237c8f4ea00920e67041cf16f955a5588ca63e7955e0738f4e525a2f66708cc65548bba9748c4e67189963389545073cca638d91d21baa6420e18cd234b8c2a55181ce54f49f362b9a9e27a9ab5194cdfe3a0a00916fcf9e55780da0e093ee556857a38d8c2e47483865258ada475a59e9f59f862a082d617685c26fe804274b8c429a69f7254f8f061208d6aa6a95463ba9f8a423438738daae237caae90e0c0da0b482ea38d878e74883826b49c7a17085be71299d2974956d036c71647a80da3f48799036d1ea3f492be47591d2558901638d8e9ea2da7ae1e3834274895ca3c18cd232980da54f838654394461948f4e6be99b10e1ce367488d263469d0e30aaae9036d50e51186522a880da27c8d6255190ee0e18fd63d3845541acafe29890bd405cf9e557500f3c19c693f8cdf27c44fd31c592be3f493ee0e2936d3f4cf9e557a3361c591ea3e7955e3f495624db8b3e3e7955e38d91d647486ea3108c3a54f955a7489d2e3348ca630b9fde55181cf25d81cd3f4ce829eb4faf451954d3e7ce5a0ba43ab38a95610bac2ea0ea8e2b04d93a50eac2ea1c595610bac2ea0ea93a119fc9d22cb90b90bac2ea71f83aa1c584b7a4e936d0bac4b60ea84d61c59cca0ba878e19f935a77d9335135c71647a44b70ea87164db43ab04d87165578fd271f871604d93ee15e8e6e0cc81361c58fd277e950e41f8e9e3c1a01a52584b60ea954e0a891623e78e7646743ab1ce8b520b28e2a2748a960ea9b76924826e7e1907a99e90163ee90b20db882e069a01255144b73f4907e04d871677e950e3c1a01a525873a0cc82ca38a91d22b68b5a1ba954205b8cae3eb89d62ac8e765ba8f4e41ea67a40390163f88fba12d836e1358196069954626a8d0a93a9d025e98af684f4faf04d95420cc8b3e1ba954e2748a9637383aa3e59b7686689ee09b87f63b48aba045a5ad0eacb523eb906a0db882e06581a60ea954541fcfd271f87163cb903141bc2a23e7503304d8e6e4fb4fd31c58136557871604d8fd28a793ee40c8d7e67650333a79fd53f4c1361c58e9e3b28f2e3d4a3c20a0a2110afcdc237382bd0c6caba83d811603ea05678f42bf7b08b61082cf3a0af8772816831a2be82093e8caaa7e64f9f2d0a58d0e4ce2a0e44f270bd89e63c94f730bf8a993d5d31a191864e4c94ef73e7a19922fcb363bd452725a852641b88bd3c9c2b238498e53c7db728664ef71fe8a92378a07e27b4eb738fa745377d56a04d93ad372d3f604d931135ecf0a0e94d5b69aa8725ef4d4f12a993d34ed5f2123962d32eda0aa2c4ab720b86d51ebcdce1eb474b38f87491f9cdde37289d22a487e67f0474b72482da1d249532998951271de3e24446634aa8661251e75e9d544bf27584bd21cd72e08797bd1f4dad284147af79c9da91d2c5c218a461b736872a1929e55148c7421909db5142cb2e9b74507088975d124c7364bf440f63b9369060cb2e93e41535bb970212496f104acb2e3738a9644b412300a9a91035c13652540cb709802b060802a02f812a) (ReplayFast.packedGroup 4 0x4db80b24e886ea0689146a119cb24e58fea76341a3061927a06187164db9cb218641871c580da02ca23e04d955e061a3c23eb86ea3739e060e941871c580b204d955e1ba81864519df2553871e3738d79061de8e1c5813603680b288f955e4af8aa63a4964272c8d623be873e441412f43e941902cc716061857a1c580b23c481ce06185c2036917e0cc8b3e2b684da3ca8e923c1a31e55389d22af82ea03687923468c1e30d80fe359812e88a940a05b852659f954502cc716061857a1c580b235881861708e92734914e73180da3a681ce0ba81a204da5264e1813635884da3ca8abe9658aa230e842a1e8964278e9321068ce92734915a3ee914e73182ca2b684da3ca8abe2d386ea4db91ce2cf833282e86fa3b0836e5508c96065882296589b62a89e3e5538242590867e04581a21f94fd3644844e5c841870738abe1c584da3ca9dee0b480b20ba80da77ca8467da98ce0c780aa0a6818502cc1ce0ba82da38f853a18b9dde7a780b230e94351f9c7e654f4f9f0b4a20d3cad19a04d91d5358d50e04d9359350d35a43293d9073c71635081ce49e936e186cf121ba861a4d64d431c5a3c21c591ea04d87164af81ce5438e920ba8e2e04d9e8e590873e))) (ReplayFast.packedGroup 3 0xd1b2e88de9325c0b2a3a4ad302ca8f92a8c0b290b4a3b02ca2a5230c0b252047e728e82a91e4dc8e452471729a9ed90bac2ea92642c702c82c51bee3ea750467f2789fcd0c4c0720c4461b02c9a25176cad2230432b3a9832916cc59e16c45d338e9e29107c0b2107452702ca3b5135c73e89d44b7a8699110e9cdea792424304d8f55073db6e7dc41873a99fe500acf0600a40db26d824d02cc5da03680b21358185068e6fa55b418702c80da1c5956502cc0b21c5818612d818603680b21c5a23e17441871c58186)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,16808968735),(10,49349180),(18,13491065852421),(23,16654588274325),(26,1025256141130255059465),(30,16313948932745),(37,17478939867165),(40,20218434833935),(41,20574184069),(44,96949),(45,4439367835568378503),(50,17617462040636),(53,25815440413),(54,16588946611336),(56,4758337232224129540),(60,3844293517493483153),(62,52769415),(72,67205180),(74,2310320030666225720),(75,17063674441757),(76,16797136956100),(77,33309),(84,4257390680313174024),(87,27560583819),(96,6849983639571442236),(97,16174627774106),(98,53551245),(100,32945591500),(102,105667),(103,3717725896756437519),(104,1145039672053144040326284),(115,2301059780303404749474),(116,3735817413582200452),(117,8949842684442653),(118,2309343970943583196292),(119,13238136261870135),(120,14872042623141),(123,17486997160464),(124,4477016615448117),(125,14179607584911),(126,17074705254600),(130,4602165716928781986),(144,17066901930553),(150,2111524470803673109),(154,12252776573075),(160,13213634720287),(161,6990995647979850756),(169,17623904491648),(172,28501422229),(175,3699754737050382965),(177,3886305449745495649817),(183,1922197201079376878724),(185,2310320025827830297),(186,17074693172917),(196,4439366594592057993),(197,40183944),(198,2226532697991149073041),(200,7612285319457925),(202,4241209726852490394),(203,24203315865),(205,19359874589),(210,25817016349),(219,10066995192540174),(221,21381065870),(222,25543128214),(223,25543128206),(224,29222987160684),(225,8989156681539234),(228,4511926107007517),(229,19335493657),(233,4348694884756828817),(234,98428),(236,10281334062729737),(238,17487022119598),(239,21043474884114),(244,3700107410116531850),(246,11759150178276366),(249,24203315844),(250,12392904609957),(251,30645766788),(252,32927468181),(253,30648912516),(254,3284965695612588166),(257,54625934),(258,13690644608068105),(259,28494047296),(262,16929599869575),(263,3843905938173285026),(264,66650689),(265,62246604),(266,12530342776454),(267,15829952975015),(268,15828877659782),(269,15829951401606),(270,15829952974470),(276,1163698192303228418337833),(278,14592735259277),(285,21043474359826),(289,31452649098),(292,3140073207554137116),(300,21246320669),(301,12942122240038),(302,17482441613935),(303,4331809623769197210),(306,33349032648),(309,5444822201351819793),(310,98467),(311,8386822136166447),(313,4602449397242234018),(321,5005812439456777),(322,1182883855357919393812),(328,2292234984097606175),(329,8741420820416660),(330,21043474884659),(331,34426672799),(332,32125832847),(333,14661582138504),(335,12599999410835),(340,2264003845087975519381),(343,16654588274322),(349,8597929985124405),(350,50412688),(352,23933823029),(361,10946567281289),(364,19894921765),(365,17205417301151),(366,4530074592357234898),(367,12528191040541),(368,50412574),(372,8776812702311574),(373,32932974757),(374,1182847225951190791692),(386,14521590422153),(387,27418180109),(390,13010573013649),(391,3501596492101919364),(392,25549431974),(393,11289067016718),(397,8495681051632267),(401,14321487256687),(404,4602449390927964834),(408,4474338760936423481),(409,17617598087221),(415,2273100658525167760019),(416,4510297601528113796),(436,25550742698),(437,257992979207228885844251915286),(444,3843903803834049162),(446,8989154671685273),(448,16236615342621),(453,1178151542236581403903130),(456,1211226807232061782967441),(457,4511354091274054804),(466,160521),(472,8774196117724822),(473,16588947661445),(484,2236405538353605074574),(485,6416017343718021),(486,34273579167),(487,25815757456),(491,1182847685273247037977),(495,17075646326949),(499,34288796348),(500,32127932063),(504,6415947788213799),(505,1792582477008647558276),(511,17279518606507),(512,22280832846357),(513,11406619798702596),(515,33460398227),(517,2356399801147989785762),(518,1182847683689335498764),(520,33476143769),(521,15696547383940),(522,31865277069),(525,2264094093824456214664),(527,8953889882942005),(530,15833181032070),(534,2616245391560315414),(536,3981685555472392),(537,1163919914788786126269572),(538,8670639498302102),(540,18826162193),(541,33349013672),(543,4618310318315304997),(548,32939009701),(554,8812271953355915),(555,8670640303840903),(558,1797563733255189152696380),(559,1182883853226136074293),(560,58556597),(561,1182847720801220989469),(563,1774171973453288075806),(565,4511953607518947994),(580,16245767637132),(583,32125834919),(585,16383190015544),(586,11759150178276422),(587,14595949406861),(588,11760318273576465),(589,11759150042745870),(590,13449173917031486),(591,8949217363288628),(592,2272956331818946997391),(593,19095687185),(594,8811239142405263),(595,8986336369925774),(596,16383610035914),(597,14321487285390),(598,16383207117966),(599,16383207115918),(600,16383071587470),(610,7826077124484267),(613,27836890769),(624,14390073040969),(625,1116400651202086797124230),(626,17487005024814),(627,1211282129344266458714786),(630,62248140),(635,11970670340647492),(636,8601230931712085),(637,11970670340647444),(638,6272446622878220),(639,16868810259109),(642,7789308166874244),(645,32805067465),(646,15147331848340),(647,16797136153241),(648,16796599290004),(649,16797136160916),(650,16589228957329),(653,1356437338174791301742102),(654,58550948),(659,11429481566732),(668,49903779),(675,33461973640),(678,16240656590868),(680,47531668),(685,257992978552279255267711661078),(691,3510866666510282424849),(692,28369562253),(693,1356409523169436475604502),(694,47526547),(696,13449243309403695),(697,11759356201177614),(698,7444245549811274778),(714,1948551218563944980),(722,3717134510257938052),(728,55673428),(729,7011619336587609122),(746,27432946317),(749,22994559117),(760,1182883606523211701777),(766,16309914783909),(767,308833240240205019025142002838),(768,50411160),(780,8530725431759522),(789,63824109),(790,4581789212952246288),(792,17480558378014),(804,29703875726),(805,32945579709),(806,595813447149213152348541572),(808,63019117),(814,12392359594040),(817,63036108),(819,28642218644),(821,8740318607605788),(825,3699119836727385118),(827,17480965242513),(830,2236405611060827610786),(832,16592452820685),(836,4258022895184261641),(838,32397680287),(841,66965167),(842,8141842048179854),(846,28363003947),(847,17487022103726),(848,24469119030),(851,13078740892685),(853,32253730841),(854,31718447160),(855,310076349858134020144794684),(856,50424886),(858,4511375550602783),(862,2292234987857541149),(864,8950049119174719),(876,17281260293270),(877,1050361397559745684778133),(878,2051558879628159169685),(879,17212950832818),(882,25811286046),(886,4584115650305515036),(887,32262649968),(900,33350330548),(903,11759356200902175),(906,63553),(913,4582071652149652510),(919,37782032),(921,15899748556438),(922,50626109),(923,25803420191),(924,8353014038733448),(925,14661586334353),(929,3825397648598522901),(933,2301041413786298313364),(938,14315835168901),(941,17135758298265),(942,13378874294458428),(945,8847939645572258),(948,7473132549999168),(949,13449243308649534),(950,13449243308645438),(951,4494184329055056405),(952,22279762250253),(955,65110136),(956,17626477227246),(957,310076303199748959169423372),(959,14179603651209),(960,17557085609150),(965,34156437633),(966,14869216960648),(967,12003170342679572),(969,8738110046497305),(970,100032),(971,33349009537),(979,6767929783779367),(982,3500820990655270020),(983,3898476965178192529),(984,1995748864086720455825),(988,8315216174543385),(991,7508385912398476),(992,204565),(993,28506688165),(994,215833),(995,16519562088101),(997,213789),(998,32262652481),(999,7613181493591705),(1000,16798344123028),(1001,31871047845),(1002,211743),(1006,219935),(1007,221983),(1009,199463),(1010,4348766559171064465),(1011,1050398291187872923983498),(1012,5851894029505062),(1014,217897),(1015,63822540),(1016,17213353193141),(1017,8777769255250571),(1019,10105482265775118),(1020,22962928652814),(1021,199475),(1022,203571),(1024,62248145),(1025,1007656318752479142023302),(1026,211767),(1027,66940545),(1028,215863),(1031,204601),(1032,199487),(1033,17626342455425),(1034,64828040),(1039,4476030914717133512),(1040,24472538767),(1042,201541),(1044,207685),(1045,208709),(1046,17474107489821),(1048,27019522696),(1049,22989052553),(1050,1968079734238893387409),(1051,15765402380953),(1052,213837),(1053,27019522705),(1054,17068244140584),(1056,211791),(1058,217935),(1062,17068237849104),(1063,2310249451334429213),(1064,8493755160682126),(1065,16795894581781),(1066,4402950633113561660),(1067,7444104811786046486),(1069,4600510672747176580),(1070,7516303143849202714),(1072,215929),(1073,50686639),(1075,17555867407561),(1076,16792828323893),(1077,22183746186),(1079,24203315861),(1085,4602449116047688857),(1087,204661),(1088,17280318675596),(1092,16518488326696),(1093,24335165587),(1095,17488078766638),(1096,6838365632402564),(1100,33480354509),(1102,17488070902288),(1104,34156380700),(1115,2272450765371596149892),(1119,34141700636),(1132,16520094734872),(1143,27833745041),(1145,14592727392397),(1146,50412696),(1147,8740317007768094),(1148,17075375806644),(1151,32262669953),(1159,1163698193149439382459524),(1161,17069848457229),(1171,2309813013807095421572),(1173,7085618310226570),(1180,33336394268),(1187,13378874565255709),(1190,8738255421866553),(1193,17075377134292),(1196,49888918),(1200,17075376606408),(1202,30792592077),(1204,17625670870741),(1205,15146920528537),(1207,2301077688738366981282),(1213,1182624552886484941218436),(1226,8495816744976017),(1242,28476211228),(1245,37821063),(1250,32945055924),(1261,3284542377171382814),(1265,2309344500498018405508),(1267,4403127724828609172),(1268,21381067406),(1269,6624015865368101),(1274,4475043132611002398),(1276,2236387737540332700801),(1279,8319205133866149),(1283,17695061696695),(1284,16236622698513),(1289,2272847681100047266448),(1290,17001680832648),(1292,2365515086305496727592),(1293,23398010502),(1304,23398010505),(1305,17488077193768),(1306,2217778440289015377028),(1311,12530342776457),(1313,8742317267964049),(1318,17483251647060),(1319,3392979916565015077),(1320,8988677405264034),(1325,3392981027888591413),(1327,984044720841696010637444),(1330,13449174318341663),(1333,8740318624148032),(1335,17075376610004),(1339,14042962123316),(1348,25543124622),(1351,6626091433228329),(1352,17487003451944),(1353,54889101),(1358,17479207285367),(1364,63036135),(1371,31720032396),(1372,156196369766274334317391816496260),(1373,3844293032159814285),(1374,27955369608),(1375,7436841672275993),(1377,17475182060056),(1383,16724382278806),(1384,28642194053),(1385,4331810036355540122),(1388,33350313637),(1394,63012976),(1398,8777914888840853),(1400,31733938340),(1412,16518491996726),(1414,16245767616140),(1416,50417704),(1417,4403831274281687125),(1424,50420782),(1429,29974153257),(1433,8318860190095413),(1451,16243342526526),(1454,4511425016630686861),(1462,25811298440),(1465,25953396395),(1466,4006810749039628455),(1470,16245767637147),(1471,31588436629),(1474,2217904083132399296654),(1475,12939161532441),(1476,8313700577473049),(1479,8811378329066123),(1488,12938356226065),(1489,16237696440345),(1490,9017388024492057),(1494,4619014006835814417),(1496,1178132986980323364508292),(1503,16243074091148),(1506,16860475116169),(1508,33460399240),(1514,34154076846),(1515,8670640303837831),(1516,16383072353937),(1517,17488072999448),(1522,13494295009348),(1533,16447353737383),(1548,47270541),(1550,8598475708082700),(1555,9016976246636561),(1556,51199128),(1557,16791486146613),(1565,7330603511881781),(1566,8315765930383413),(1569,9019453372170293),(1572,8597241712372266),(1583,6626916070092853),(1585,17615046121600),(1587,4582425770742852750),(1588,9024343203475110),(1589,4477021452532792),(1591,16860746704530),(1595,28494047261),(1598,4618312934497517621),(1600,66928270),(1608,7048439730082438),(1609,4511848055746157739),(1610,32123737741),(1622,16792832002101),(1625,8668436842228871),(1627,9023990740877365),(1635,17073352036489),(1638,13286388872337),(1641,14043245006477),(1646,16731107859630),(1647,14315974336553),(1652,37558921),(1654,66968735),(1661,25277581368),(1663,7755433906366629),(1670,24203053705),(1671,16791481903636),(1672,4617960541018718258),(1676,16792828319860),(1678,4620002472362049596),(1679,4402985264509692548),(1685,34406465589),(1691,4403973321752156840),(1694,34409087041),(1702,8601367571130415),(1713,9023993152602197),(1714,6133853018201734),(1715,4402210521105330229),(1716,62740111),(1719,27425319565),(1724,8953906156915894),(1726,2356470166586377715354),(1730,2272956331814239162006),(1733,31451860623),(1744,4403829684195877436),(1748,2365441970768929155664),(1750,67239583),(1751,2226803125832959739034),(1752,34426707134),(1754,13081309175465),(1757,213845),(1759,13833189533832),(1760,8425243860378778),(1761,3500504126356786308),(1762,17279518606498),(1763,2125489690048142591130),(1764,33734350474),(1766,4476030912020434056),(1767,12936055908905),(1768,51728549),(1769,17556941144751),(1770,28628561032),(1771,27432946341),(1772,34558305460),(1773,32931145381),(1775,8354875116201114),(1776,22995357327),(1777,24203315853),(1778,17555738690216),(1780,17693044997806),(1781,2272956331818542517910),(1782,28507736741),(1783,9059524628024470),(1784,30651271829),(1786,16317982816909),(1787,32274502821),(1788,17205419928211),(1789,13449243306257967),(1790,13353362459780),(1791,32275028708),(1793,32140267688),(1794,16862759955090),(1795,2365677498542818693288),(1796,8706650916089506),(1798,12389946041485),(1799,12393570708109),(1800,4511953607518925965),(1801,17617462040704),(1802,4511425704496542861),(1803,14252498304657),(1804,16237697455636),(1805,13378874294460981),(1807,4476100595728869524),(1810,17131724417160),(1811,17074704731304),(1812,17075365308565),(1814,4511425704483954829),(1815,22989052548),(1816,27419548298),(1818,67239607),(1819,8953355323399339),(1821,17625670871253),(1822,34272269471),(1823,66928281),(1824,6849983777411741756),(1825,34154315905),(1826,6625940014912009),(1832,66974401),(1833,4477021452532756),(1836,93855),(1837,215893),(1839,31720020024),(1841,213885),(1845,8812748686321823),(1846,26267918565943),(1847,12386849554996),(1848,33468279455),(1849,211839),(1850,31855302282),(1851,21380014731),(1852,33468265108),(1853,25952075418),(1854,6886012574027243039),(1855,33460399252),(1856,4294759441364491396),(1858,13081981577898),(1859,4494221511301360290),(1860,8988677133917858),(1861,63036138),(1862,8072368540183188),(1863,16796599294612),(1864,34290130079),(1866,16524544413864),(1867,34289608373),(1868,13449243305475127),(1869,14042972367501),(1870,8989294401258658),(1871,13483184410630726),(1873,8777913827689634),(1874,4620283948412502069),(1875,50675350),(1876,47272101),(1877,17625670315673),(1880,16383207052815),(1881,1107159247668909791855770),(1882,66928278),(1883,50675353),(1884,32935873173),(1885,34426712766),(1886,8989020060222626),(1887,7444104398663094806),(1889,586260312361920717789430946),(1890,13449243309403679),(1892,3500503712831706249),(1893,51734693),(1894,17552106155673),(1895,27425315460),(1896,27017948305),(1897,17058567072309),(1899,14592735267477),(1900,29712805557),(1901,2292234984099442741),(1902,28636426900),(1904,2365785690349556040866),(1907,8811239547181722),(1908,48053902),(1909,3843905110712587398),(1910,4620674625356528802),(1911,17135759089305),(1912,217903),(1913,13483181986302990),(1916,49888921),(1919,34425137303),(1920,23380884744733),(1923,19364385929),(1926,14321084347025),(1927,8600680110843048),(1929,16524539415082),(1933,17556533493391),(1935,3699788614818142854),(1936,25855734869529),(1940,215881),(1943,28636441241),(1944,14321488044679),(1945,6838846670840452),(1946,14868009003144),(1949,31859231381),(1950,1173420168836484036141718),(1952,64828052),(1953,3898336713567707784),(1954,45956750),(1955,45956753),(1956,1792258112626897789572),(1958,28628559496),(1959,33468265096),(1961,23932512403),(1962,16383207119558),(1963,4511425704498371204),(1964,41757838),(1966,26267918594622),(1967,6836922120737924),(1971,1173570162493812407343),(1972,27025814161),(1973,27417975428),(1975,32946379498),(1978,33350340308),(1979,17075376597192),(1980,24199113355),(1981,7826077127370411),(1984,16592989691590),(1985,8811377792983181),(1989,20036262538),(1990,16245767606917),(1992,13449243309436014),(1994,520199608588817691063318),(1995,34426711230),(1997,34426711199),(1999,50690207),(2001,17139791915673),(2002,1182847721010468499988),(2006,6777926045398493721),(2007,24199110708),(2010,29032788616),(2012,8777570221380258),(2013,13449243309407287),(2015,14866129955985),(2017,22722979985),(2018,3735817411837107844),(2021,17213353486002),(2023,14320673301132),(2025,29039080072),(2026,16383207118025),(2027,34290130110),(2029,19364911748),(2030,17281938999476),(2031,33350340276),(2032,1182883853432964804127),(2033,28485937717),(2036,27824827531),(2038,16313948932740),(2039,4602202692574348450),(2040,14872049166469),(2042,4367909340356105890),(2044,12048634290823),(2045,30648912525),(2046,31855302287),(2050,4620675175112342690),(2053,34410428591),(2055,34288796335),(2056,16589230792351),(2057,31452649101),(2058,32274470565),(2060,2310320026237037085),(2061,3429362634219926671),(2067,6415535634976902),(2068,32274499747),(2072,7469548514339352),(2073,34426684087),(2074,17617463625856),(2078,25411275413),(2080,23376050819604),(2081,12390752133172),(2082,14246312750225),(2083,31856872068),(2085,15904052192406),(2086,24333591173),(2087,32930613892),(2088,64309909),(2089,16792829892724),(2090,6414433838246543),(2092,25277581452),(2093,66940575),(2094,13378874296015389),(2095,16790406096933),(2097,13286388870289),(2102,8811378326978195),(2103,16237670443021),(2104,33327493240),(2105,14585876509268),(2106,310076423789508079160162360),(2107,50675347),(2109,16588411839116),(2110,28628558469),(2111,49888915),(2112,14321487258247),(2113,49888910),(2114,17205822579871),(2115,8847524773337796),(2117,34290131649),(2120,31856872077),(2121,3500750621911618697),(2122,3500961728144154244),(2124,6838846670838916),(2125,6697079466695815),(2126,11702210941977),(2128,9023788611622538),(2131,29712021674),(2133,4403268670215775896),(2134,4476100113207472788),(2135,16796194539668),(2136,17075377134260),(2137,17075375794355),(2140,31724750988),(2141,8460704186473646),(2142,8742249084588206),(2143,50686623),(2144,15147331832453),(2145,16797136145029),(2146,14041762306692),(2149,17488097961142),(2150,9997661133616148),(2151,14592727393421),(2152,31856873637),(2153,12254926936114),(2154,17071072446105),(2155,41756302),(2156,28501420683),(2157,16241731913778),(2158,11429458760230),(2159,1792384318899919327876),(2160,3500750622851933322),(2161,12390725859857),(2163,32930615461),(2165,31853726340),(2167,16243347245118),(2168,53577357),(2169,33348770472),(2170,28494080651),(2172,1163753641889991977685142),(2173,27425327757),(2174,16524537583269),(2175,17139786148505),(2176,28367202948),(2181,55675529),(2182,4348978564537336986),(2183,13766483585673),(2184,11566118412328),(2186,1211226788970686950501026),(2191,34156413057),(2194,7259536414249512),(2195,33603798682),(2197,4439367835576783015),(2199,16312470165130),(2200,16312469378701),(2201,16520780027977),(2202,17693852420308),(2203,15828877659785),(2204,29976250409),(2214,24471752326),(2216,29979923620),(2218,25953398447),(2220,17694253763752),(2221,20433616413),(2222,21246310429),(2223,58536060),(2224,17694253732007),(2225,17693290077320),(2226,32274501324),(2227,9330737541040644),(2228,30645766793),(2229,84617),(2231,31855302285),(2234,29979920524),(2236,41101321749),(2237,24473325735),(2238,30645766797),(2239,44124813),(2240,11980184308365),(2241,31853726349),(2242,53560973),(2244,28096404105),(2245,8740596324591768),(2246,14179607584389),(2247,17625662188185),(2248,16385210653743),(2250,34290918063),(2251,3898442266671648901),(2252,16929599083161),(2254,17557086397166),(2255,14321486209675),(2256,2310209191214834070674),(2258,51133977),(2259,25546276491),(2260,17549418652825),(2262,17140997254809),(2263,17139791923348),(2265,34288797329),(2266,32945576107),(2267,31719976997),(2268,16240627443237),(2269,7826077127376555),(2270,51199120),(2271,28505338485),(2272,8456771172868662),(2273,50690223),(2275,7755225462302373),(2277,8739150528080537),(2278,32252174448),(2280,2292234987869616190),(2281,8460085422793353),(2282,33483489980),(2286,28635902600),(2287,13766481484425),(2288,50409616),(2289,17556665624210),(2290,45956758),(2293,14316374139532),(2294,14868013200017),(2295,17556817150127),(2297,8598481078889020),(2298,33468270233),(2299,6977933679333511),(2300,16244152551492),(2301,33347702952),(2302,16799272331301),(2303,16799272355956),(2304,28360124552),(2308,31724754084),(2309,8989295868727970),(2311,11978433175173),(2314,8600748830315156),(2317,17075377105061),(2319,9059458320006815),(2320,37812249),(2321,34426711233),(2322,34288796343),(2323,8989158426897049),(2324,34426707137),(2325,53304491),(2326,16791480109621),(2330,34288796350),(2331,28506649177),(2332,8601302889474189),(2334,6697629893874318),(2335,17209454072986),(2337,33350342356),(2338,33350342324),(2339,29175148210),(2342,17074693175479),(2343,33349010108),(2344,1206476770172659064452237),(2346,8527906587371154),(2348,31856872085),(2349,33349031592),(2351,8949360842276383),(2353,6415941481293865),(2354,6415535634980488),(2355,2291727758103866347670),(2356,34142487161),(2363,17556802989743),(2365,4602480794114019495),(2369,17074704731336),(2371,12599196731528),(2373,2356327461936969899682),(2375,10066998415078414),(2376,9024753373896354),(2378,13835337804948),(2379,66968759),(2381,12529525097017),(2382,28501406325),(2385,6414017755382329),(2388,39879199),(2392,17548074373782),(2393,17557075357359),(2395,4511425017169654925),(2397,1182643179879890703420548),(2398,14661854769809),(2401,29043274376),(2402,8813030684322482),(2404,8495679036007052),(2405,29031211655),(2406,2300590312476094567558),(2407,24337789573),(2408,14588969297037),(2409,16588946610312),(2410,13238136257932841),(2412,5911824443228312081),(2413,16317309628629),(2414,16588827079313),(2415,24471752335),(2418,64875188),(2420,122605),(2421,2198916658883004014218),(2422,16383207119502),(2425,2217868441569631215756),(2426,17615036643853),(2427,7224499296082059),(2429,17143954774676),(2432,13449243309431870),(2433,28367743155),(2434,6849983777409644604),(2437,16247378249356),(2438,17282059817634),(2439,16868814727348),(2440,32274499755),(2441,30648912533),(2442,47270549),(2446,16868808157349),(2448,34290130095),(2449,17693305833612),(2450,16866929109171),(2452,8812479994763946),(2456,34426711278),(2457,34426707103),(2458,16589230792337),(2459,17074300227752),(2461,17557083487415),(2462,10915477798539807),(2463,41759374),(2464,32943220404),(2465,12390349482628),(2466,9023988857634869),(2469,4422057950488651924),(2470,17625670871193),(2472,4277237836005866125),(2473,8248834508279973),(2474,24607800977),(2477,6732263973013640),(2478,34288796319),(2480,44385928),(2483,22276404709925),(2484,32931145365),(2485,9018628733161993),(2486,16930406487702),(2488,4620461521156008089),(2489,17488074572318),(2491,16106311734922),(2493,3970782161138690185),(2494,4367980190407951522),(2495,1182883747260702948399),(2496,8809036220546714),(2497,8672084219759766),(2499,586208347920316431466054810),(2502,2365334166203839631001),(2503,25953398431),(2504,25953394335),(2505,14661179749011),(2506,8775501788295826),(2507,50687669),(2512,23395381294),(2515,21380013195),(2518,17549418646681),(2520,33467740819),(2521,5444329621082098702),(2522,27022144150),(2523,4620461520215697049),(2525,8318177032639689),(2527,34274890911),(2529,49901219),(2531,2356454091250584870562),(2532,22186109061),(2533,4492423457056567953),(2534,14321487273631),(2536,6885977045511994415),(2538,17139791915668),(2539,34426712735),(2541,28366687287),(2542,11634164964492),(2543,27567399557),(2546,33483489982),(2547,50691201),(2548,8599858829150868),(2549,17133872688273),(2550,32932973188),(2553,16796194523781),(2554,16797136160921),(2556,33349800104),(2557,16593392080073),(2561,66970305),(2562,11970670339854868),(2564,67207839),(2565,34410421919),(2566,29031207047),(2567,8390129952855210),(2568,11971292036370964),(2569,67207855),(2570,7755433906367141),(2571,17625670346393),(2576,2292232096407907887),(2577,45956761),(2579,1163753641889510270259350),(2580,16796192172697),(2581,32664809110),(2583,3501172835314371716),(2585,17133874262673),(2586,33460399125),(2587,67239617),(2589,17136699139225),(2591,13079560656958),(2593,17281662946454),(2594,47270537),(2595,15146924716692),(2596,17139789556377),(2598,13286388871825),(2601,17625670300308),(2603,8597929985077813),(2604,22860077112),(2605,34290918047),(2606,50691253),(2607,34426712751),(2608,6886012574027259447),(2609,33483489967),(2610,34290918126),(2611,5393605607103628),(2612,67207863),(2614,13010166950546),(2619,31724754060),(2620,14519709495833),(2623,14863981685381),(2624,2291727792874844672136),(2625,55390856),(2626,62232689),(2627,67496659),(2629,16317441463973),(2631,8635043210946725),(2632,4006808823818907686),(2640,21238921753),(2642,34425129623),(2643,34290893502),(2644,6627054319638660),(2645,12388846812701),(2646,31720032312),(2649,12390752086045),(2651,20438859293),(2653,31993716387),(2654,8456636154049076),(2658,16518489899566),(2659,32275021486),(2662,32795871285),(2664,4511425704498375309),(2666,17549014684826),(2668,13010707493521),(2669,17143954774724),(2670,22590070824),(2673,8315766739904565),(2674,47271589),(2675,32930613901),(2676,49629845),(2677,4402209556885172277),(2678,12389946041481),(2679,38609037),(2680,16240652654725),(2682,17475181231645),(2683,28501420679),(2684,34132786201),(2686,16310718505614),(2688,24200687668),(2689,27417449609),(2690,53552781),(2691,29979923596),(2692,28104794253),(2693,8531211577286306),(2695,17624594501328),(2697,16106311734925),(2698,14316640475275),(2699,27425315465),(2701,31724738616),(2702,62496963),(2703,17616656728105),(2704,17614233468969),(2706,12942114310664),(2707,53549703),(2708,22559079961),(2709,8601228521588789),(2710,8315216149636629),(2711,14318928742480),(2712,17209580676266),(2713,6626366579560997),(2714,14595956746893),(2715,12247785040405),(2716,16791481905205),(2717,14321472313991),(2718,2226585613083045338250),(2719,27955371141),(2721,2291799533877179003028),(2723,1182883747329690066463),(2728,17557086395582),(2729,13449174320455215),(2730,33483489973),(2734,9023511049357440),(2735,1178105461404713112650906),(2736,17557086397135),(2737,17623895004709),(2738,34290893495),(2744,8988952414477986),(2745,17488096101052)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33423,get4 s33423 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33423 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x482803e3c18f2293491fa528a45100fd20a1c481e6480a37e2d88b9a2dd8e0a006803e09d80b20ae91c20fd9e0209f9cb6620881a44d84aa3ae427709d920a1c481e6480a37e2e68b763828b926d38f3a47e8cbe6d04277482871207992022d88a968df8b9a2dd8e0a006803602592164bf850a09b827646085260fb9f8605f91720599809101d7026a441e71b58b922dd81e6330a1e21018b8633b8a2a4664cef3ca80361b58b922dd81e6330a1e25c8801a9bba8ba0fd4b871b58b922e68ba22e18b764fc4a2b4bfa171101cf2a079a1e21b58b922dd8cc206680366e984865c841e73ca81e6066899ea8e86d62e48b862e8801a00f84062d29ca234d46d71fb819a0798a2a8d98cee1b5a34a46946d7079a36648587ee06681e628a91ba8d98cee26a8b561fc9182469a35a1d191ca570920a46682ca3a483321b541e707996f2459917a04d9175459c1e6462916604d9169462c3a207983ae4624d1b1299955079cb763468b9232f8b9200d81e6121801a5c9574f1d6a14d079c19a8de81e61dba1055c9c17e5c84d1b5bc972634683955c9cb9200d8486006817e5c89ca236397aaa8e57230068b76a3b956e02c83f55c0e5ea5f756f33ca9d6e8de56df3a7aac159fe616243899a32f55e76a49a161269ab91eec7ba00a55c34728e2e48555bf2269bbe24255bb37f8bc617c4e6b4259cb673991363a49eba39a8181503c2da9d6940e18c51071d493151f4c74244147771dd87d156dde920dc9e65076c47a07655af68e95ae668849a64b55af12284a6690559f1ada411561d54204d938518bc6321a4862d4dfd32e4df87464c1556b125988e27a9a01557cf06a34553712b9ab9546c2b243444c764f991e131991153ee13a5d1849a5c3534f5548bba8e952cb2d28519465cdce378934d448c14e9159b922c94e733648e71394dd969648c267fd46372758b4205ea57518acb4218da786275a316448a85670fa6861f9826618a8a7639492ca9c351631279a153e8e172717a411399c5ca45842e31d4a7869589b6a94382e21a881022d2a47907ecbc607e476b76599fd107c7529e182daa15841e2ac89d62d68e9e393876a4659d9a8d4a75a399a52e7c18d2e3a69bd653e8a163e88cc6437956d53ed5b2858956d52ed13269b54b31d1933547cd1f24ea54a78ae93a5527c38a72c941d523c75a4c5548325a9ece33a8a4a7ca535f520933e19b935d520c63a195934d502d2fe4d252db2d0a7e945bc01200f826645b4b4b0728b494a4c33294745933a49f763b6952a337948d163d2da0699291159d8be16385921599865501c38e4e754032a9867276d427b378827a7d2528b4a295054fee0e656f53f794e950276995b54b4d2d2540863a54b43370cd93a54f8c59264353df03da819416d05a50853cf2cf827e378a8094edd4c64f2873a52253b317c826617953af8ef851d4e4d5864b94e470e28e454c5d3161f253274c9873e1d093c14c9e4be508493f24f94fd4c6d52a3c395350fccabe0fc8e8ea2290294c5c7da1ba8f0607543370cd941d4bfc6ea07552d319ba4c54aaca5a961529b541a97a540528f0d697d54a2d5023c29509473d1ce54b52874e9939e3c393a949fc956256884271b49a7041823e09489a68c6526b4cd8cde4e752539b5973d484dd7a7cb51f347c9211491e44249f522b3899f59484c02a025520fa7a942147cd5d61c39509476c70e025412f04b93a112cd43a50f83924c843970e584b1475d1d64ef4397a5b839649e4d5735592e5475ea524a144b312c930d473d5363c2953146ad3a24e98f224e7519f4ea935a49e93a6148caa614851970b68b5a3939b0a9d6483756c8dae20d518f1579959107c8220a88aa22ac853a76ca39679a85e2746841e8b4514717c914617a516317193ce288514b37d9d2d451c5c69f4476b1da8e9e99da75a3938b5a0b69ed28f69bd634b9b09399ce66945513f1d4a6e1441cdce441512f02c9bf13bec75602c85ea3be85f215285460f793c684a8412147850e2f99fe9449d14e7318fd5441dca60d58d790fcc3f25e283153ebcfae6bf47632afa5968f682da8faa72a38f9cf200b801200f82661d8943645b43232ac85360c8a1bd43ec2a2380a8927d19bae17c50f33e19d7217950ef0f383c217950e30ffa1b9436c00a00887e5432c2d20dda3ee6e150bf0f38b7a0f08b9e38285e542cca5e3909c3d423ce3a301aabd41fc70600a506b38b873e9e850331df903140ec78e1f450330d080b237a9dd214ea035150c54256750171dba0c641a9999205c71200a441710584f220547d367687d29df48cf4ed88cd3a1c9e63a143d322783d11bedd9a1be425b16282590b7c4060b74fff02c9e1d198d29a198412b3c281293fac2028f0458f163949d075c0b20754fd73c3928d3ebc7c66964f57a9d93753c4c0b247c4efb02ca4293a6c4f25fd4e3b38c92d137ac0b27424d6702c9bb117bc0b217b45eb02c85e917cc0b217c45e702c85e5178c0b2178471b02c8719) (ReplayFast.packedGroup 6 0x2d8827e61586a646e89063b751bb0068b924784edf46e8a2aa1f8de23b395d52dae9ca14444d316c8f061d29dfe2ee8cbe31991a61fc8f7202c84d247098568b5a9ca71293924a18ede2da51c33c1874a2ee91a646f87f1134c01a3c1874a2e495523158f7202c86061a984d2aaf805e44f82b1134c01a3dc874a97d85b23c18b922ee8cbe31b8c6a31991a61fc8c5602c86061a486a64a18b6209f91c21348906478c716472e47e3a351c3823a9ca00498d215744d346e84d261ca9d616798fd46ed76e123987d16cc01a3c1874a2e48bba32f8c7231a91a61fc95523158f7202c86064a191baaaf8b6209f91c21a491ca9db98d20aca9ca62785b261751cb017855e625989e004859e823985d470d89246fde76a6651bb0069dfe3dc80b2181869a1a983466249e7646a8a5e46f808e6fe82aa0ae93de52e51ab71da69a0ac4b932958a763a3474b47191c246e8f162d680b2315a1621d28f063dca4469149c6a3a7875e46a8a5e2a18a6a3198cbe2f391be01786a62889c222d8827e3bd8b91470d1c2471cc7274551c346e8f1602c8c56858874a3c1a4469149c6a3a7875e46a8a5e2a18c6632f8bce46f805e2888b6209f8ef662051bf02c86e66158afe0d181320aea8fe0ac51bb3c58f062f48cbe319a45146dd53e04d9381391c75e82c87c66318f1682c8e462af8112a6ca7ba8f685029324e4782ca8b21f198c61fc939218f87521d69286391952946cca2a16c85a261851a7006955232f8b963199dc121fc87e664979a12b99a121fd1a621f9b45469c4a6128981d462d18a67c856e623518b70c849e15b97b93dccca200685da33180b2181918a3c18f721758bda828a7da003801201da1c246991af00686061d79d769229211469d7464e44f733dc806233191a61a48589469e7ce4624f73006918a17680b21819be281e96fe2dc9f723c5875e9f34f2b72f9a4e15b8f71162cf2a4699ad61629b19469cf2a168856e6bb518b3319aba4629a69466e7ba6c5a9b10d4c01a02c8606175a9ce828a7da5fe98e2003801201d8352870974649e518b0188cc6462919a15c9ab5466d18a01885da33180b2466808a46982aa0999a4d469c5da6f88b7202280b21f191a601782660b6940e0ae9a1a6ea51a73319a4d466dab616898ad462c01a1f180621768cc602c8606175a9ce828a7da003801201da1c25c4918a15b919a6ed95b2ab2931649e519b5fa835249e518b176a0a233198ad199c49e1999a15460c56e5fa4f7370c98993cad90a63285726384ef77f19da5018d16a018474b02c9299018ccc617680b253f94ee3bd8f2a1f19a965f480b27659a9e0189a6a1e9a88aa72a9d275494125ce99c25d1843e0278602037874a1a14f2b02c94ee6ae4ef7176870302c9831176cf2245a8f2202c94fe33185da02c94ee53a87024d245db3318f2202c94fe3ca80b253b9aba1f181620628f725419d6e45996ae462831609b9c6204e957a25985da4609301176c0b21ba94ea1768ef5462c0b253b99d24f291830da98453dcc0b253b9d364609712a8b8f71460c0b24a8517b025934945ac7f202c9ca24a650db4cf816e5304f2b3c880b253f8cc63ca47f302c87f13cac0b253b9a693c8ccc64368f2a3318f22328916a652517773c9dba3845173330a9a145ac18a459aa0a75b80b20f5a372167859a86da3fa2a686921aa98de2b4aa6a7188cc25aba57a04ea9a24ef836a58551676b7aa2e0c54f233318f2255b513717e993d3caccc63ca8f232e18f213caccc63ca80b255b9d362a6859a0bf91b265242a702c82a674d98861a899561668a99436e95a2e199353ebc6961f64f5ba34a8260fe4f2b3ca8cc68db8b871a88b853caccc63c8cca26524cef4c69531330ca0e2d14ba32a6a3fe168a9592e7c5a28ff4b9b83797652e4d89e12397712e1c5826b78b8612a89fa5ef4b87693856a69a4b7702c9e769e4a08d2dad88a13398b128ae0be654493f01ca32d181c016136456715994b500ec3ca0f0a0b1005d1be1818a2a24f83c200e801600c83c60f38b6a05fa9b20aa85812dac3c20f18b9e2e583ca0058b7a0f3956e8698cba32f856a17f857230e8e0e64646072da87562da8a2a46ba9760f283c20f383d6974a1b60f283c20f196ae18199112dac3ca0f083c62da91ae0f584c646d4b6b28a893e46b8b960f283c20f18b7a0f5863a595a95aa2c963a9a88cc928aca2a1d491c528ae786471493f0f283ce1b491be2e78b960f283c22de83ce9048cbe24f8f3e858995924fc93e1c2920524fc3c20f3802a6649aea15a8fad1fcc93e54147ef284890d1facb6a85d46d72bea10d149c01a0f28f59142e1a20f98082a3b402700980ea06683150fedf86044819a0fe427753681e704d9349066c01a00790d900fe62a11b40371c18095006c03e079803686a801900dcb922dd8cca878920a46691e232b8701006c19a00687ee00d827605f9c2e614427700f819a1fa87f22e48b762d0967d00fcf2a46681e62e68ba22dd9202)) (q (ReplayFast.packedGroup 6 0x157a196a939d6e181aa7e0939bfa1b9965611d8afa0c48ab29bd4fd310f89b63f4824e96f89b63f4824e293817a09589923df87e275b860610f8e1a49484c61448b4a8799e9a3848ff9386c01a1818e1a55d8e11131d28a44783d61314fd326487e2095843e045906a3df8fd141ae1e62f98c526638bbe4b68ffb46fa3fd3f4c43e1f88a4e04589b62649d6e0958fd299b8c523668bbe3864fd326487e22939d6e0959fbe1f68e1b00686063c18d8a55da3fe11096ad293c9921f8825683d8a4d110d2fe1104a4f55b8a4e2e09fbe36298c61eb9289293d56e10fa66d272c42699b499310f832d1f8c7e2248494b1c48095248c43e09ac32e09a47e30069d6e181825610f86961a8832ea0187da3c1847636587e20928252053883f1bc9d911f8c01a55d916511dce124bf935e69c89ca6b384432d891ee272883e46587424d843f38098142521a14109ac7de2e287c9095c43e3cfaaaa0fc8abe9658c0610d96561f6875609583262a0917a531948a0ff8fd2a484257006a3aa3cf87da1a686961a4869e10faaaa0fc8abe9658c0610d8c3630796561818d4a08080fe09a8a8229f8a662129cfe3a3892226a9d7266f847645c88b26d7a6a278f8b4286da95a0958442386447700699be2488606080a1a655ba8b2092894a7e28a0e330825698788b2110cd9e26490923fe847618e83bd09ae3aa3cf87da1a5875610f8abe9658c0610daaaa0fc917a09a844252287e2644426b0068f3e1f6917a8ea875e1a686921d5843eaaa83f22afa596301843630d8c1e595871e181823a09a906a4b78311110e8b21108a4e12399a945ec43e3cfaaaa0fc8abe9658c0610da3aa0f586925959936644a99a160844a97283125c5506b75b843e541948a4f2950a53c94c61f88e920698cea779906909ac01a08e99be2afa5961819cfe09a8a827649e3e8cf858253a94e625a94f13dfc43e2e287de02c8752a8f875e4a283d64b499352e2d01a3cf917a0458f7e2de8b8a314517b4068f3e1f18d8a9048142365a6ee3218c7e09384f68fd9d6e9fd80fa07f501b1f1a0b285c8c72364aa2a9bb4f7f0458f3e1f18f7e00b8d8a904a3f69bb4f7f0069d920508d8a9044e872a08a627a140371588035282c70a1bb9379056c562434995a09982aa4348562656805e099815a2828b8e2dc82ba4b68cc9378d3e604d9309282c2d6006856218190d26568266010a172050a4111a0c84e313415b006856218190d265682660b580420178ea21a08de2282801a29e8a6e2c9924e056977d378d0d2158995a0178ea21a08b8e2dc8a7a29b88d6332468300686061ae9bfa0b586812dad53e5518976556468b2f2a649154c1321c6452b6d88e363d444d302c8c96154a61d0b9d6c2593856a5ad413302c86ea3dc8c5655484d23bf87c604ca5d27458d6631c852a0b99e76a1f8a2aa6687ae94b9cb202593a64ea8f424c38de23a28e7e1d18b624cd8b42855a33252e42e714a9d1631c8efe3158d6697481321f184d23dc80b21ba868a94b80963d0a5f673c82e51a2e5d202c87ae765a08e2dd8b6a1d280122d8855e16c9a9a3a19a1d14ae5d2134852a67684b11a1c0b21baa52e45e452b13484b204c8efe3158d667458c7213487c69748c6a14a868628a95523dca94e9418a1646f468731580b2823801212ca676157452b7458c723bf8c56359a5d204c87c613495523dc80b214a9d9679d8b6a1d28f7e12c9a9aa5391bd14ac7c61e980b2a2ca87e8698a2a17e8da214a8ff640686860bdaa011a1c6861a2843e3969c4d16cc5b268751bf02c93f546ae0fe72c855e71e42e72d886ea4ea93a60b992791ebe8b228aa99a168859e017986112cd2fe46a419b12c947104cd1c67458efe3158d660068c6a3dc89063bf87c6315890202c8c66134860604c87ae01f8ad27169c220669bf91ebc7c602ca12224086ea323874a2d890a670886a6615950646a8096a539fae5409e821eb92a146ac0b24d250a75a090a65874f7f02c948904cc0b21ba8a5629e8b5a2c281321b98b62116831e8af81d602c86ea49e93aa0b993493bfc4d23158f7202c8efe325a1627b7a61e2ab8c72a4798c65a991b93bfc4d23bf9d1631c9a153bfcf721348efe11c98c624089063df8ad246a813229591bb9a887d946acad23dc80b2181a19e0aca9dea3487da1d5a6a2a6383fa89c94313dfc472631a4723914eff1348c563dc80b27659e761d28e476b18b61272c0b22d89196541474b2d0a35e8588a25134ce461d28c5602c84d29878aae3dc8b421da8c963c18bba32f8c7231a8c6646987da1d587521a6a6a22729dce89ca3223bfa4ca5484e471348c5602ca61e3c1874a2ee91a632f8c7231b955200692862ab80b23dc8b421da8f0618187da1d6869a46aaabe3df8e4629d9c0d46ac1ee0e3905a3b7d4163c3941d16cc5a2a9b44d33c1874a2ee91a61fc8c5602c84d246f95da46a44d302c8f061d28bba32f8c6631c91a613489ca1d58b6a4a185b231b8c6a1fc8f72181a5f6) (ReplayFast.packedGroup 6 0x54c94ae573941e5758a9654e82ca068957a09380420659f8a03e929256a958233a8ad5068c9ba26a89b656095aa2169595057d3a24e99ca64ea40db0298f06009a80600f84b1029c016044a6c21f787da02c87520fe40634a39a89009c03e0099ca2018a38645a84b1018c01a00581125e482ce2af93de7a7902a9b09f860fe879681380b26fe8042171a0a298681ce12086e1009c016044a6c292780b23d6801692780b2009a9b204c803e018811240aa6c27e187c63d09fae02983fa247815e06840a71f1801602c802604c803e018811240aa6c27e182da95ea6da86c81a100fc016044902a9b09f86158802600f82da95e876286c80a692685523dca6daa34875206840a7005803e158a57a1d88b623bd9ed27e1826e912a8d21d48f064c5819a4e093a64ea8e6aa08403f1588016044a6c20fe80a67e187561f680da00f826a365825109ac07e718aa0a55e8d864b2403f1588016044a6c20fe80da1d587da8e180a68078c3aa269f8600fa5a6a728e19036c0168e180a60449f86158803e11f847a13b919a0369c61029c01a158801600981127e1803e40aa6c20298f7204c875605787da06886b211f84f24668f0278f8f42095c2ce5e441a306882ce09882669f5a9aa3d041a3006804278fa9e1029c0160449f86158803e1f787ca1dc84ea140a7ba3d087ca1588abe60c80a6331a411066c0364e840a7006801600981127e1803e9b0a3da7df83fa0b3850278fa7b9005c0160298991005c7561d4871e029801609595224c8947a51b94764498591029c75e00580a63dc87c9029e86e3cd8f062d68016095a49e1d78e9e02c861a04c8606009841e9d680a60668b61029c01a27595a22d095766fe956e2c9831e227883e08f4017a018256005871e1494017005826a09581a251e8e922d38b622cb89d202989b60c494721d88c3675b9322515943a50f93be2a493ce38b83320b290963ea9ce62ba9d7e4a4893a222945e06586450c4cf0a2529321005c01a09581a251e801609a8b622cb80a626da09aa2e831aaaa871e51994720afa46e8e88e6a7298c8e27b826e1fd831624480ea05da85d005c016aaa90bd068c1a20f383c200582a217841a300680a655d82560689466029a5a603a89b609295a20c4831e82c98c61f185274c593210c7c01a05386f214941a300680a6aaa8f3e8ea8c069f28e3a0cb8696068426b0959475029c256029a7caa2ea46a51993222529475029c71e0298b6296e825675ba80609a932202c86ea51d943a51694564ef827e4f383323c7426b0298b62095a3aa51c93221f98dce51d40a709a895a09580a60c4831e50e9476275a80626486961a4869ea56956e86da37215ca3fe516917232b9645264d316264495b095899202983120c7943aa01826a4c585db1a58692a71426b029831209a831f02ca8ba0a8959e17843132ac832e82682a24518e060fb40a7264a5ba2ac82560c480a60c5831e76e9fda2a082ce288a8063708bca8b485daa2e88221c787e751c947651e871235e45db2f28cca3f7855e3639f0250e945a61da24a51543133f789920a885da0178311176e44a44143130068ab20a88606437829e96589920959bfa0c4875617687e6283a99a50e47e7275a5b63328c666ef943a516942e05b87e632e95ee15aa1a51f9ded68c845db1a59d9e17643130068ab296582a2181829e6fea80696e9fda0a487e63f784261f2a7ca1f68f123958d9235da7ea55e8aee2bd8afa0c486e6212852625649930959321176c7ca1f7901a82396fe0cba8ee176a7b9248cb7a81447f35bb977a11297851f8cabe40a83160c9a69a0b39c0911dcbc21b5425710f825611d832d176c14e9bb44c700689c5095c4c61f28256176a41285c81429bb8b6e2df81420f2843e313a3a676892560c58e86718443313a8431176c25610f801a33195527139d164d38bba3138abe2e5832626c80fa9ef82ce55e8041131c4c61f1843e18682563bfa8d21d78696a8f87f2a56863a33b441f02c8f42176a52e10791be3a68e128ff45db3a7a4f63498435131c2561f6843e18685da1318f4221d9bca2ae9da226c81162a0a901131c01a02c843e186825617686061f681320098f063cd8e821319cfe0b384b278f87e1131c01a1f68e823cd843e18684c602c8256176860604c80268a6965624889d6a6d94ba55d95a20a4946a55b8526a3349231f68f06095813210f861a02c84b21f8845aa6647e355b850f1a8a999131c7da10f861a09585da02c9ed250388762fc8e8252e8761095c25691282da10fa8d29cb87523cf832e248a8564c5934a4e993a20f5866e3748d666604257095a8ba10f80b21f78b8a11de09a110cbc60fb4257a0189222938fd2095813a7b59c62029425700689920958a4e3df87e210f8fd296e99a627296aea82a7f21578baaa939d6e181850e1318ffaa9f84766fe8c521b98bbe2bea3fe9fa84413fec23a365925111dc01a09587e22648a4e3df8fd210f99a62fb850e131a5baa82a7f2))) (q (q (ReplayFast.packedGroup 6 0x60e4383a6e801647543030fa85090a9c302113a2ce03941030a981020e080b2005a95a0fc875a0bfa96649b43f33dc81020a9a8060e0a7cea5680b200592fe0bf926d0a9cf72040956ea82838202c82a63cea4468f1aa5a86d42a73dc810255baa0a0e080b2005a95a15b85a2166a1b68ff98de55782a64bf8f3e4e8867249e41030e08f721a584be14881420408f3a0fc45231a8869602c85262e1862212a85225f197ba17e97bd188da4e6a59a6a17e80b2531452764d993215b85265e5999617e90d9149d136148d4ce32b94c112fc6963dca44a04043f3914a01e33c84850eecc7e09a42a70a999850e0c01602c8f720ee86960fc81030e086a23dc80b20058c3a1488fae3c18d96040aa2e74d846e0939b16410a48a6158685040cf723eb8d9630e86a21a580b21818016094810211984ee18884be83845233dc869635f87d912fc4be4ea927a4e9934a4c385224d644bf1a58f720e08c3a4bf80b2005928a12f97b50fcc69602c86060058f3a75da452247a01e33c8c260fc84867bc8b9a61844bf00580b209c83ba1a593150eed56e74d8a990e0c52602c80164c5938649e93a64d28cae19a83d665f427b068827a4ea8016a7a427b06880160e0a2b60ee912a09e43bb739838a53292e50e0c1a24a193a64e78ca6130926a3a49cfa0e0915509ec38a4bb8fd64b941a300f81a20ee93a209e8b622d08aae09e8b6227591924ea8b5e72c83421d69e8e841935a12f84ee4cd91221cfa1825ab427b4e9939e32993aa3a49286005927a09ea17e4d243bb00f930d068c03e4c3875a9f293a100fc03e3c1a81200f81a23c18016506941e4a091a220580b24f282724c5869a1d493da18f83ba59b8c990eec2b262941a35238ede508403f4bf803e508a17e47c403f00d803e06895ceaaa9505068c94aaaa8e5500fd2fe00f9e8e50794163f5912a73981a28aa93d9068ce9238b9f22a308ce500fc0364bf803e17da71e06894164f087123298cde6a183ba6a2403f005948e50794164f68fd64c9803e44a41a357395065079ce254c412b068812a3968e5702c80a6ab941db4e980168ae401b00681d9386c01a56d46370068635074c01a0744d87006921135ec01a9454d270068ef90c8c01a0c84cfb00690c920dc01a20d44170068415194c01a1944cef006901532ec01a3e74c9b006908d1c8c01a1c8420b0068209273c01a2734c53006957130cc01a3a547ff00687fd2ffc01a4bd4ba7006921d2e2c01a88a4b7b0068bfd2cbc01a4014ae3006a70d1e4c01a1e44ad70069d852b1c01a3d844e700684e5293c01a33e49ef0068c99272c01a96647170068715271c01aaaf49930069e3d256c01a9be493f0069d4524ec01a870491f0069dd9227c01a704485b0068fc920fc01a849482f006a009206c01a7e247f7006a78d03cc01a03c47e70069ebd1e5c01a9e54773006924d1d9c01a948476300693c51bcc01a42d46b30068f5d191c01a928462b00694bd187c01a986461b0069d6516fc01a8864593006a415163c01a3b145030069f7113cc01a6fe44ef0069e6512cc01a84c441f0068c310fec01a7f7436300690f50d3c01a743431f0069d910c6c01a77543130069d790b3c01a74e42c70069b890b0c01a6e3426b0068ba5010c01a010412b04a86060b18e5a00582c24e992ee54180363c98f164fea942006875a7539e6629882690b0c5f60058f0a252927a4d2919e500930e1cf9e8e4cd412b0b180160b38f0a252927a4d2801a0b182ce3c2860600d8dd248a870a4d6910e7318eba70d8c8e4e789b604a930e1879cf605e961904acdd22a986723c2870a48a910e7318eba3239c364e789b67208ac6442812a2d894021c78e262d38e5a00582c21d190ae4cd882e99a938e75f93822aa8cce24f86290b3c0164e992ee52795310b1d3aa00592f2523a9f109ac7667f841cf32981326c741a35669596068958e3c2938600d94ea39680a5068cd4a3968f423528f721f741836ac97d612b9a89029c0b21f2871e02993a24e993aa7ae9152005927a02c87ca1f78f0606087524d641834309e41029c0b21f2801602992ee1d6a941029c0b21f290c61d680b21f287522cf871202c87de1f2871e3c180164838e9200f912a3b0801a1c48b3e02c87de3c18e9200587ca1c7803e44a8ebe37090ee3e4910a32b81a2029826e17a86ba838834e0609eba2d891524568fba16f82c64b39282886858e94741a31f787ca058901a36580db8b58251029c3620cca0e24a09e424f6403f7399f7616f4017005803e0098c3aa0180a643195064a2894a4d240a700580da1f2871e0298f06009a8060448c3a7e1826e9b09d6e1d483fa39d8b620578b32068871207394aa574952e5068ae20cc914e3e5836286681629699591073c016044a6c27e1826e0098c3aa0180a63c180da1f2871e1d483fa39d8b6205781a21c4881a729816205ba5a656641a3006802600581129b080da1f287520fe8e76a019f8609b8c3a1c79d6e826828e2d8815e) (ReplayFast.packedGroup 6 0x1a8966a59b871a0d487c60028b8e922832a98e8f3e2d08f710d4c0b2a7389fe1c68fae72f400b1c680b2a7389fe72fa7da00385d601da5ca9bb86a21219b6a59b966a3c7801200286ea8288bda0f087da21c83523c18e827ef8e1213f8cee09482f23c9cd9679e44ff00384860e59d4e7a28a6213f9fe228d924a0258cae4914f1f9f6807682883153aec0b2a7381ee4a181663ae49ff82880b27658ede1758f1e27f4edf02c8ede3318c568d7a61d3c7c0b23c78b4230e8e113c7cc3a3c44eff3c78efe3c44f1f02c8b423848eff3cf871927fc0b2765a9ce27f8fde315a64602ca9ce828871a9f6807627f8c563f7a5a62f69d9632485d606891ae695887230e91393becfae1c64ef702c9d96a738afe2c78ef627f8fde3158d8e2434ef702ca9ce1ab9cbd0eecbe60ee44ab69384aa64c4edf02ca48a7b74ebb82897660688eba36b97ba15b97bd3aec5d602c89fe98ea4362d0871a30e8f713aac53a1784e970b68e3e2afa1f1265c9960624e2318f91cd376c0161c64db336c859e15a96b136cd64a15c963534dd6be161963d203d8de9b4880d34cdc86a2fa9891fdce361fda641343c31299840b7648a21e02d4d0b94b8f45336cf32247420f08396f5081c21608145071419841273cd7236289cd324cdae9a54c7b14686121454c773438a352dae8467a3a3c128dc312990454f2da8136153452b6ef8bce33243670a480410bdc3fe9d941d714a9fad068c0b20688275073d0ce2c6aac1068c0b21ba81a20d981ce3dc934aa8081d67d741cf07380b20688f3a50241cf06880b21ba934a0259ca254081ce9ae82f64f241cf02c81a21ba934a025a06653183664a89ca2540865a54181ce53f436702c801648e934a75ba1c50bdcf3a28d41a302c836631d81a275b92a1068d16a0d98c7602c81a29ae9289068c2f60d98c7602c95063969f5e728834272c81a266691de30d950a53194ea52294f2a1094e50d9c0b20d9934aa8080b2005a95528dc36602ca44a914a446807934a5318cd23428e224ed948a0cc82ca53c81a60db8fb228d9012539a67a30f943931dc0b24f24a83005aa01081d84208197cd1cacbc64ff44c70ca99250eacc7e121433f02983aa131899e071889670ba1022a088429e6927e34d833e31d8c923a544c702983aa34f872a31e9c864bf83421e181862f98d310eacc7a13180a6188872a04d95663369c864bf83aa1c49b49336ccd233697b2551472b029862236c8cd25ec9e8e37645df1ca85dd36fcbd26ff4db37a380a61318c7a0d08db22a09c2e34f9c866b04db37219ac28228d3d0eacc7a0ea44c71318c7b0d988b204a81a1177ddd2358454f4e389764e044c70298f49127da126ad849e5f643f71f983750cfc1760cfa5ed029c9b602983f605d82490fdc9b60f080a60fd87e609283de0dda3066e896f902be1ae092824e7ac80ae26443df26d824a05d83dd108cd9a30e8f450fdc08201d82450f7e1aea9e40a70f780a624189b603643df26d83de6e8a2fe24443df0fd842206a83c20f787e675a43f70298b4226d83f623f9ba27e78f850fdc9b606d83f60f08912131a2fe1539ad21774ac304d9561177cc3a35f9026579454f3668c3a83b8f45108c9b6765983224443f70f080b21c69d9683b84c50cecc7e35140a7029833a00484410dec42245f8816558433b26d83c206d899206a8eaa01040a706a81b626d83c236c80a6010809213140a72f180a600483f5029c1b606a8c3a36c854e30f89b63668bc630381c621283de02c83c2010833a0708b5e2789122a3b8ec60de80a63d1437b0f087e6010833a0de89e22d78ee60b38ba670a85de2b0831a289454f30e81c607081aa06d89b60f08c7a3ae83e20f780423038d4609a83120b3854e1778dbd3aecdb23944c7b06a81b631e8c763a54db330e89b636ca1223aaa08d36cc1aa06d83c20f780421778db23ae890230f8ec6aa182962b04ec70a39f853aec9b68f589b67e78db20f083de3ae45df17795b27a94ebb06a81b60108ac20c6911536ce2d636c4e9b3d18e9936cc1b636c4e9b88f840536ccdb206a89b63a68e9623782513a6c9b624182513a5cb5e83683c201089923a54db330f89b63a68b1a0f08d728b58c0e4ca8db21f9817606a82453a6cb1a2be80823a5c0922434db3256884a36c4e7711299b539acaae380914617a85f23108e65265df162b4a1b22d0971d1ddc02a6bf46234e795c657291f61c486224b98d568e687763dc958e3318ca205b98062658d131d684ed265c06e01f8d125d4477757295c61888d568e68e6a4b9838a1c481d61dd88b204a803d075c0b2075875e84189967a399da6b499ba46a4e6b3c19b5a52347271dc8725353cb162c28b2204f9c5a339de0e0c54b9b3c19c869eb8f2d2e1c77a659462357280271888026501925912fca2212f46875f18d4e6a546235059d6e57245279d38041148d65a59c848a58b450b5ee849667c44bf2d883f30fca3e50fae0a60faa3e50fcc9f212b98390fad56a)) (q (ReplayFast.packedGroup 6 0x2c8cc62cd8e7218987da3f787521d586921a687ae160819285884d230ea2f6595838139ccb7606880b23318b363f7875a72c87da1eb8f3e8584b7702c8cc62cda08e2dd80763c48396094a9fa39c89aa1f687568c64f1302ca08e0048bd23f78cca31a875a0d09cb28d04dd38388dd25294aab82ca186024808a296c3ea2d849632968aaa26f881a2584e4b03d803d2cdccc60628b363ce8f3e3928e568484eff2998a75392ce4a3314b372cd87dd392cb368c284263f78e4a31c9d9e09a807e2f28a09392cb361f79f3e0b84d431d786d115dc576a804c633508c6261882fa5c54d43350aa4a0be98a9350d86e0be9719318c48a84e4b3702ca122068818a0059d362cd86a28da98552cdc18a02c801674da12206885823f7818a3dcaa0a2cd8bf71a487d92cdc0b2848860606882e21f18f3e72c84ee858855e9164aa75699bfe5a5432b0ca8395297c2a2a2347ef2f2a1627ee9c223f742e30b88d8a0b888362f28626148a0b28a88922331955229d87ee3a092c203c94dd1fbc62682c82e220d8cc67b78c6a55487ee148a2a27168a5e5378cce4b04a5f3a088372a982e2189a0b22978836148a2a23bd8f5a2ee82e12a9c62667d82e282c8a5e1fb8836148a2a21f28f7e71686bea2b85e68214a771fb95a5297c2e220d862682c818a2408906148a2a229785f21799c5a1af87c9297c18a37a867243492da4794a0b17c90d237a48370b88d8a1c58836179862682c85228a882e233186be1ae9c2120dc6261f247171c58a811fbc9063314717189a0b20058673158995a70790d1189c62600582e204c8f3e3ce81a21ba8c8e3c1a0e204a92fe49e93a64ea86722a98dd22cd8e2683a462718982e204c8f3e35d8f3a1c587c60688f060e5833604b8ef63749fb64bf9a9a14693351c5c6260b881323cf81a228a866f0cd8dd204b46270b881323cf8d923ce87c606880b22f2a1663848efe3c49fba1b98b1e189866e1fb858119bcd4e0e5462722c836b00583290b8d56e0b8836a0bfcb5a90480b2a778e9e0e589960bf436b0b8a4121f196ae3c1836a4bf8d424c387424ea436b3c1a4121f196ae0b8866e0e5956e3bd9fb60688c624bf930e0e0836a189466f4bf930e52c93a90bfe95a90481a202c8a9a168856e8ffa1b645d98dd0b8e4123c1a95a20d82e200581a20bf91d619a866d0bfe4123c1956ea5688360b8801604088b204aa0e205e80b218187c6282899213c89e229782fe2a682660ac825e1b991322ab8b422c18ea20b1871629d8a8a2fd8511297c01619bd2fe49e42e300581a23cda0e219b867219083820b892ad20dc016904a95a02c86061f181a255b8f963ce8f363c8a0e23a7866e19c83823928a5e28580f2046a48a20da9a9392e41206880b2384a0628ff4a5f05e89d62d08bfe85e9fae2978e4a40f4f979048f9604a88b20404f97005a41283881a23cf8f223cf80163e5a7413e7d51aa804f7f4348f7d3e5ce5a3cd82793e4d2b28d387e53dfc5f28214f630098f5f3298335033ca5a29880cd3d6c18a05f890604f95a5084d82608497153cacc723e94f1f0799341388ce2281a4ef701b807e0c54c932f289023244edf04895365f74ebb363a17137ac1e637a834a4d04e23579a1221014deb37a8f063ce934a252950537ac1a21f74b87390805e2e14c631dea4791edc7b600a461f2a8861d006c3ca006402f00b916d124c4924df4b8738d90b10bbc2ee2e14a0b06ea1351c1c7062824c330058281066c3c606643bb0f283b92a8d0ee1814a732a88605155c77a29c82c61b6818615582692dec3ce36b8269114c43e1144a770f18b7927fc14e3f347931de87911c5ca761c5493b02c8c3121ccafaa98482fa929715067c19e4cb47bf5969672126968d1cbdba28758911199c1361c4870653845d715891d9141c5c692c44ff1de8de9083d62e59c84a65a3420708197360839705124c13613f84924ce44ff1e9872e1cc8c610d4c3526a942070818505082d73a08297150d4c4a6651420b1299731066c13a02f804100fc4f21b8400b82880b21759d9600f819a002835262b400b02c820a224819a00f800a1759d96068a0a215b9a4e0d4cc3a3b7420b06680b2765a0a28d7871a3dc819a30e85d5066c03e00280b2765a9ce175a7da8288bda56c8e121ef9fbe922871a0828ede3c495a27f8a1160668752923419b068819a19086724ab420b1c68076004800e06883c23ca84869bb9b6a082835221c819a568a0fa489419b06884fe06643534609769082c20a105866500fc03e2f68c8e002a0a206880b2a73918a76585d656ca64a8d78c3a328403f00280b2a7385d68288bda0f086a224e8e5a1a5871a3a08c3a20b8f720d48f1e4a18eba00f939124ee7da00380b292284861a885d600286966da801282883c227f81a224e952e18f92e927fc1a221cc64219c893a4ab403f0e2803d0d4c35206846673dc8cce6e64353199835113fce225ed43535fb856e5dd432b04aa0e1002c9fe3bd80b2a739cbe) (ReplayFast.packedGroup 6 0x25466302c866119bcf521578d7e34246631a89c1e55b465b34d96a9157cbc62ef855e02c8b72017864ba6681a1157cb722f18bbe02c81a2615855e19281a261586a202c871a83b8715192cbc62ee81a22ef98561a8a9de55b460337a94fd16ce6766be45ab02c83421e1912e00686dd159c56602545a319987063c7457327e978115bc572168856e694457362d8572628449f12785a270c988d169cb421da45870cd812e4508f0a416457f34e9659131c6961a886ae13145673529c8514ccc7282c44a30f083ca904445f23d8cc50d4c3526a041db07697cd111c7123319b390e1d5ba0e1441f30182690d7c35e1788de9106c1924638de9103caf6a0744030509f1628243e72af8b890edc5e637a411f04792650dfea261f5435f15998bd0abd73239d9a590a2d5f259c84a258b427331f8c66904416f02a804105ad5ba0b69c4a14e8eaa3ad845e8b4411f0478eca4bf9221047ce5e0479241054c746520411f3b281520479139054c0e6486411f04781a24888816910411f0398eca158811e05b8012062922241f922e09c924a1d6926205a8cae604976a3b3981a1d6834207b9cb283b837e14ca8daa769ad230e97a20549796111923105bc11e48b816e72c923d05bc11e48b8f0605b873ea05923505bc63e047922e3b292220d0875a2d781ee0398f0609c85621818c9a0ac98d9047c38a48840e704780e62ac8eca07b816e38f875230d8c3a50941e3004818a55b416f039811e208923a488907e75b922e3b281ee2ac923e1d08c3a48c81e218e83d658f99761a5869e7c1a8b1039c0e6047ceca44e40e749892223c18f0e1888c0620580b2068913e48fa8c648d8c3a48c842e0cb90e1019c9d6278a9060ab405b0169d9602c811e0169d9602c80e6019969e59c8eb25a340e703980b205b40e703980670169d9604785ca019968d05bdd9601640e7039835e05b411f0169ba204782890d7c05a14e9d95039c16e98185c629b805a275a2166df89de21383c26e8843e31084621078c5e03996690a2c9d659687be20a85b1039c9d6587969e59495dea3c83b6027804e03992fa4ad91864b88f669518dd637186022d9828a59e84021d592950a2d51619692c505bc05a0199ba2275968e20a85b2596811f306a915019c05a6e88c8e02489d66f68bde0f089de2788a6a1ef806657c88ea0509686010841a30f84620eea7b68e09695038d5f2019d67212b968d016c05a02289d62788a6e2f183ee9da82ad016c11e02c8b162c4805a17280e205b8a52299a2d6221811e02c85aa57c85b212b965a019968d05bc40e04740e305b86e1019cd8e87e405b5a7805a05b811e02c85aa213961e5a0880201990563dd87be062a30608085a610f811a08c95de038960d05bc5aa87d405b04780b216a884e2998a5205b8886429969e016828a363a1fa183405b103961e0d780590a2c9d62d896020f9939a04d955505bc11e213816e429805b275936a15895f25a7961e5a0880201690464138ff63e0a2f20a2966214e966a1929355103c0b259c416f05b90a601d8bd22758a6e63ba52a0fb416f04780b216a816d0f9c9d60f98eb242a95890f9c3e622d96e23ac96c90f9d5fa3ac960505bc16e10390aa58983e612b9605103c9d6562939a4da8cae1bf96cd05bc9d616183e62d8816e56243e742a962612b95ea27a95fd05bc9d604d816e555871257e411f2758a5260c857e103807682783e6823811e19b81a20fc84be63b8f1d161d62a581835e5b4440f15f85aa1988bc615f983216a89de2758a6e75485b230f8c425969b7e385a1fa0fc858663b840e1bb9345161c9d642a957e161466329a8a6e754a9ca30f8c426df8f7259a862e198466f59a961e168969d16ac66e60c866e16989ae2c38af2246a1a231087ce04c85a919bc5a626b8b0e2bc80b219b891a1f3c5b2789466f16988f602c89b22ed87bd183d65a16cd5f2125967116acf2e3d496a1169ca66294a2d622145872d892ba04d927515fc08a88044d32c58a6e15ea3c20dd85a6900813a7c5448f597963212395f505ac60e4e1816a488442741f9141076da821289945064ca0a4ec82666568de9004ccc62cd80123f78c723328bd20648f3e2f281da68c842637a84d21ad85e5134c01231c8cca2f48bca07687c9109c56210986ce1ad9cd6374801619b442710985aa1619a49109d93215f9939076c50e06841930048fae0048c723328bca2f48b361f59c2668c875a00a8eae01ec1da0cd40130648b3682c8fde10981923318b360f08bd233282c6004a72e134a3aa1f2875a16c80160cd812e01e83168eea0a22d8869b373a0a501ecbd20fb83c22cd80f6047807a00f9bb617183eaa148b6116ccb360648fde3318bd21f2875a33280128ea87ce3958395134cb3633181923f78bd233280120f084260b18076022831616c85ca84287de36484d116cc08a01d83160648cc62cd87de2aa8d925d384d30948395004cdea5bfa08e8ea801290da0a61f2a4aa16c41932dd81a2)))) (q (q (q (ReplayFast.packedGroup 6 0x4bc0020b88b6205782be04b8172373807905cda8e05c9ab50afc0020e58f3e3d8969201ea8ee90490d604f93760628b6202087be128861e5ae803e11e82bd0b8c00205782e10dac0020b8e8ee8bfa4110afc9f28f98eb205cc49a684415f0b882be00087ca0daa25e87a875a31c815e05c839612e835e7b785750dac532057800282c87ca0af801222c817215c85a63ce8f3e0298369169c17215c800282c80121698f360cf875617bc27a9d045a790fa0e115cc00219b839514cc00205c866e05782e20af83963968b6200488b2000812a52994de1a643d3000a3850b8c2e247182e20578012000a0b22f483d282385a69f98aae9228cbd0f4c012057800282c8bd2a8382e22d089d60af803a1a483960f48252092807602a84f2569450768184965f343d3004815e000a0b20af86922d088e6a0a8aae000801222c817235083290b8c2be000815e00e801222c81723ce8f3e36482e219b83290b8c0122d088b20f4890e207832a1d68f910afc01205780020af850682c8c720b888fa15c42e305780020af850682c82e205586250b8c2be0b88507823a4b29e442e3000815e004817282c828a8ba83d22c986c61f242bf3628506057817200480020b8829a0a894de179a02a2f483ee6fba0a631a8532132906217b82be01e45ef005906204b4533000803a39242e3057800200e8172178831601da02a2f483ee6fb80f60b84507057800200e81723cf955214185e217a9cfe0c5893a01da02a0b582e1141cf3e0578002141a0a214c9edd141c29a0578abe3cf800200e8172179a02a2f483ee6fb93de0b8cc6a00f415f05c8012000890617b850600586ae0b883c22f48d4e0578f3e55482c1057c5ee1ab82e21418016004890684881720f08d4e2408a5e02088de05785ea4a98daa1c9415f17b86ae0b8a1221418012005890604b89022978b62a2e871e09b86323ce807a729905a057463317b86ae0b8850600586ea18c8a5629ea2d60c946eb14185ee1ab82e28b5a9051abc506005801224186a33bd8d4e7ed93d1141c5ee1418693000817219b46878d7a9b63809c1919bc75a1b44507004839617b82e28c18bd202083c219b88f605c80025549bee31a86860b0803e2c58b0a03b8506093468719b8002927466f00488b23ce8f3e0ca80027cf46637ed84b118cc0822f48f5917bc002898457717b857504acf3a04a454703b823e141c0c202e9bdd12ee02a36482520928076053a08e897a8b911ec5c676b417305c80021ae87c90f3c6f20cf417305c858a0048632141890691c89022f48b62429847a29d8f3a0f3447b2d683cf162801218c817211e89068c18bd20f386623cf8dbe188846212e875614444bb12e969a2a943cf004817223d88de162a1222f48b560f3a5da2558d763bf43cf3d580820f3813a1518041198cd8a3d0447b848a30614183ce8b786ce3498bb505cc64a162817200488fa0008d8a6fba02a31aaa0e18386ba11e4173162801205c865a17186320008b625b983e9196cb428e3464b00087c905cc0121628632823a7e692c9d96000817229646338288dae172a63a7658749189e25e1f245fb2268b6e2c98b4289a45b71b39c21162c0021f2875a5b982e115ce646745456f6ad99521299a8d157dc8a696452b7bc92da86c44ab3cf8f3a0ca425b0968ab24f7449f2d5894111ec8d614a445b04d950e17080d63d381a61ce8fee4a4443306880b273c880e61e441715e9df28f043bf02c845a9fa9c1d0d9c1363c1836630c93110d9c00617042fb0088432544425b0a7836505ccd8a80a409706880b22e8899655b40030008719012c56ea9c400302581a202c855e00086a2012a9d27fd800a1279cbd012c6a21a981a202c956e189a95a75ba0ee73d9c1e6378b9e2a6400302c87c60968e823848f06025855ea438d662e08d9e36a800200283be2e3a02611e814297286060128a0e2819ade7c588b20da8b5a8079bca10582fa11b404b02c87c60968e823848f06025855ea438d662e08d9e36a800200283be2e3a02611e807a05081a261e817232b8f3a012447b1819d6e83b9d4e3e48cee7068a627f881890efc7c616d862505ccf723338c45012c36a3398395000c0b238489e6972800a1e981a255b868659985827148a0e28184c613082fa356857212a856a17e9716650994a012821e22d8ee241190563fd90223de83be1d380023b2803605c42fb131847a1ab80b218180725eb8f92010825e9c98a8a0e5886e0408bfe212425b15781a202c864aa22a9d2765858a15b9a725cb98a66989a460be8259157cd8a04c450f36c8659025c1a22f18bbe157809672c850e20d445300582b1025c55e2f08bbe2ee8bc619b8e8a39f8c2e3078c2a1ba863204d80961149445025cf06157866e30b8bc62ee8bbe2f08e8a39f8c1e30a86ea18c809647a855e19b8c1ea1d87823d246334c881a2a66845302c86621a486a21aa82da18c956e1168ad29fa84523d28aee9599bd51badcb273c91e9025c0b21ba879a) (ReplayFast.packedGroup 6 0x1e80b2017978a06885820188c3602c8072880830e0188c0601ea26e017978a04980aa7ac9762595a9b9031c00238d9ca27cd8579018c0c60339ca22af807a40a832629e9e9e000a906895a94a4aa831602c805e8738a8e04c8f7218187e204a8ef67ed817e265814636a82c601886d6304970904ac00204a9252a6e412b068928654881ee05983d61fc40cf2af8f1a031c71a01e8f7204c9d6e02c805e5e2862203180ce04a802203ea9ee7028a0e979412b3dc807a04c80ce01c8126220887a24440cf01e80b201ba9de4dd9e0e049814686788829dd40c70178f5e10c405f06880b201e9d52a6680029a68e3277f9d5602c805e73f407b000807aa29871a30e807a00280c300081a2154809f17687d901ec07a38c80b238f805e0278e7a068846aa66407b01e809f0008c2e2af80b24f79e9e1c6a6261f68756813407b01e800230e855202ca88a3be956d01ec00230b80b21818c160b18c3a1548abe3a3a68201f807a04480f60c3a88a11984f218b880e0278142051813a86c86e60dd8e3a28385022c9871a06282fe9948b561d58d3d027c07a0449f1501ec00230b80b21818c162af8e8e01e826a37b8256867407b01f800230b80b21818c160b18abe3a3938a28387725e440677218f0675d40632ef858d013dcde536402701380260189066000815e0194063000815e018806785ca2d6009406301880260138002050806e192aa262dba2d2162aa2e01e876e019407b22c801612a8b7e92d8e8252e8079018c0268b580021f28026013815e162a172050aa2602780661b080623208b8e000a17201b814208395e217e818d027c04e00087ca057a172a898b7e009806e050876e0278e8205f818e005811a22ca0e204a92c1027c04e00087ca1db815e85c80261628063179995a018407b16285e6000817e0058f9d018c1422a09e0d009c04e0008026018809e00087ca0138002057802685c81421218b8e2df8b6e01e80c2018820e578875e1d4846e865843a93280c63c9824d01ec0c2005807a00080261628e82179995aa8040c30188002057802685c87ca11b87561d48bf24dd8439027e6b61f2407b013800201e40630008062013807b009858a057a172050a722019db928424063000815e009804e1f2807a019809e0e08002057802685c804e1f2aa262df8b6e082855e01884a664d844a6448c4a030a2c5027c20a888855e01884a664d8306112921a64480c2084407b01ea171019c00205780263cf806501ec0163bd8fa1019c20a01e80660188381019cca6188406369a844e6524027000802601882520198d96927406700080261f2804e018823e1d6814e9bb8b6e13d80662698c420fb40670279bae00980620948f3e26f80021f2823e1d4875a005815e39f8e8a3a084be022806682a849d027c0021f2804e009806208f814e9bb8b7e2db875a13d8252057801603389b226d899e35581fe8c683ee6e680e215194a63299691018c0021f2875600087ca1d7875a020802600580623cf8d960939ed622c8329018c0021f2804e1d7875a0098f42396801617ba1f5009c0021f2804e0f480622ed8025018cc7e6f440270608946000815e027921a03392aa12883160228bc6989828e33ea3ba09b83d21f2871e0cd875e2d88002499806272980263cf925d027ea360c1809e5cc418301383d291580021f2815e128814e6b4875a1d7a41e97581f66b28d962d588460388f4239f8e8a31440630188c5a060406349992363378061027c306027812f12b96f5033c0021f2804e030812e08f80cd04bc04e00087ca13a84628c040cf01380021f2875a1ad83960c5a0a22f1a9ca1188ffd030c75241040bb681849a6a0409f5ce830669a404f00087ca1d68002057a8ee90480ba2f6a2fa10fa9ce82885ca118a2d60c594fa0e58202030804e62b835649e404f6bd98f26b899e65d4840a013809e0a140c30e58e8283880c204a8cae01e40c33558ca652940bb000815e904872a00087ca1d68002057a8ee904808202e818e09ea2d655e8d960b883e21f28146a82aa4e005812e1ef84a203082ea3d082f22d68ee63ba886a258a4cd030c002a3b95269048aae310a82a399887102ec002057a4121ca8002057a4128b5827a033824e04b8b42000815e128a412a3b80820f3817600587be0da83e20afa0e23cfa7aaa6d89ca17180ba0308c160b08e7e21942bf0578002904827a128a8ee1f2836a033824e04b8a1605d88b21ef8e5a04a82be0c69d1e17a8a56000815ea3b87be1af86ba5ae431b0f88c462fb8bea171831a28080ba933a8862c286e10afc15e000a41204b8b42242865a1b58b1e1b840cf04b8b42000815e128a41209ea8ee05d88ea08ca82a289831a03384620da427b04b815e000a412a3b818a2d0827a28792d509ec3960578002904a8ee02084a21d6866104bc0021f2875a04b801600087ca2d8815e904a8ee0afa0e23cd8f3e01e8d5632987569d0827a24b9bda27c42bf000815e05c812e0058b6237394a5)) (q (ReplayFast.packedGroup 6 0x2784265a9409f0509f160f2863606e809d090c3ca2e08d062fc87223829fbe2758a3a0a5a3762d2851d07ddad209341ef000a23e3d1a06907ac0023d29c8681a41e30008f523cba069068c00256b992a21f41737218e9e00081723cb9c8638d8ef201984fa0ea800e64aa1721108f2e05c80667218e363bc86b67e58c7e06841730009c863cba7ae00a81723ab8e369a694a5068cf2e47f8501058cd323cb41470008bbe1ff8b7a1b6413300087ba69e412b1c48ac1047c6fe4e941030008a09030c002030a171038c00265683b5030c002100a41102cc0021ee409f5eb824d002c00230e8aa2002a2fe282819201f809e3a295e2904820e050804202ca5a29658fa102cc0023018c1e05087fe30ea2fe28280c237a80b265640c305085e602cdc62a6d86ca5ae409f000800a30ea2fe2828aa23018c1e2e4809e2ab9c7638e893e0b19f06000a41209c81421c89c61027c0020028c3a8bf8a0a064809e0008c3a002a2fe9048c0630781421ff820e2e48a0a01f80b217986ca15283ba366a56e71840b30008192282841aa0b82b5027dd56968400b000800a3078c3aa3ba1720fb9d5202286b617a400b00087ca3078c3a02583ee754800a02285e9025c00285c400b0008c1e2a88cda3018c3a0fb9d526e8808a2308e6a01286ce03883f21b2854a09a8c862c980963658009025dba22448b45017c0020b086d20d087a1012c002a3b400b000949a3b74003017800a068871a025804a0008bf5025e9d2017c05e02781ee1c68016078405f027805e04081ee02c860603080968588e1255ba15a0a78b421c6801675b81324dd84f216181ee00080b21d7a11671a8b86a6a409702781ee068871a005811ea56aa568ff86aa1679632025411f1c6809e0178132030810207b81a202c8cb60a1914204787ae1d481ea1c6411f1c6801601781a202c8902a7789069fa8b6246fa19e09f98b5030c71a2dc809e0178132005828604781024509d6e0e3a6e5027c0b2058871a027807e2b49c1a0ac9d369a1a9de09788b2030813204a8b720a182e104cc102000a86e3c5412b1c6809e05880b270782b274d9c1aa778ad201fa68609780c204c800226d812aa87a6a207a412b1c6816202c809e74d9c1aa779c1e0ac8ad201fa68609780c204c8b4207b8606068812a2b88bbea9541332d0810202c86060688b5a2c0850e3c59fbe28489b62b540c30008e3a03081ee02c860600087da83b87561a7a2724758c3a1408132a63a651030c00238e8aae02c860617489c5027c71a05880b218181a2030809e0048cb632c81f624f81466158c9607aa6a21d6875689c8c3a47541470048906237800202c86aa05186a647241f7030801232d828622c81ea1d68329027c71a000809e068416307ba8b255b810206880b21c681320048cb232d828605882420ac81f65ed866a519424307ba8b255b81a216082be46c41631c681ee55b81320048cb632c848e15f81a205885821aa86a60af88d628a8c3a85791bd058c71a07b956e04c801232d828632ca8b204081a202c82b207d97b6450863e44191cd051cc9200441031c68146058801204087020954163051801602c8162090a12209e8cb632c82e602c828e07d82b10b9c27a0908cb60a18162051817a22c82e300580b21818d120ca428702c8606000875e247427b154824309e8702058c25607b800202c98c60a1800a765a4b29f98e45051c1460b88242051816200082e60a1808a0c5921a0c197490b9c162000973d090c1620008242087973d090c14600097dd051c18a0b9816202c8146a739d96435852a0c54147062a9de0b9805e058800206880b20ba9f16867814604f8ab22d09fa60c98a7a36e996e09082790bac2e605883150b9c0b28f0a9de70683961c0800206880b29a298861a99cf6637428f00081a202c827a9a298862418c91058c71a05881ee02c860600081a20b9960a600828e5e6956e167856a004982268886a6859868a32681310a3c28e0b9c2e602ca8890b9c27a004890624082e600081a29a283be65b42e700480020688bca325813232c82be0b991b909ec1ee000827a685416f01b813a05b42bf02ca16607da649058c2be05882e307b800263142bf058828f01d828702ca08e095427b000aac6655425707b80026ae91625f7424302c8c961fb40670198f2d07bc1ee1c642131149f1507dc0b2181800238e841d07bc69607ac0021f6418331f8d85059cfe209a415f23a808686241271bb870a55540e71998565033cbca98840c70909a7501edb2616b98e9018d31e1959351017c0022af807a0178e3e0b6862e1c68bf29c6405f01780b22038dda0008062301812601e80b21c6815e44f842e017a1ce0338a8e031831600080b2a7ba1b2a6e81ea7c5925225180e5057c12602c805e01e871a87380ce0188c061818dee37e826a0b1812a0c589d628381a205784821319f16599415f55ba1b6a569c5a15a963104ac95a00440cf04980cd039c0e64994127018a8c61e740cf) (ReplayFast.packedGroup 6 0x4dc43032de82c1013c30201385a50cbc0263fa43030c08c3a8684303168802a14a858a87d8bb63949bc50acc41a0cd88520da407b01e85964f8425718185ea3cc8e362d68dea5b7a8ca8ca8cfe33c8c363a38c3a35c8256139832e0ac8302160432f3a3825619f832e160a19e02545ef009a3c117ae8b62af85ad178c02658840db0368095176c02656145d33939fad0d9dcea121938a15b80c2009800a3d194d6076813647a83664e845cf00985a247aa1061ad85e1172c5f2a6d84b1168c02616844eb009854e18843fb0098b69058c02639b40cf05880cd0bdc0265b641730098171033c2ba03380950adc02615e4163009816205cce823d441632f68066101a62216240670098f2e009804e7218e363c185ca16d84ea9988dde974817237f8065013c02600a870601340670098f067218e360ada6620588b9a58485ca16d80661c791fe00a85c2558870e0138df20fe954606992923ed908a7788e1e0bd953e31091110adc0264039c85060e6661e381820ad45cb0098f990d3c34e9a645b7009936d013c026013860116bc02647a45ab3808009005c016038453314c858d169c06a163c1223469ab9137c2f20df44971259a0d000c002137458b0008edd02ec00202e4587000860d15fc0021dd4447000844515bc00215b44a300084a115dc0029c0419300081910d7c0020d7428b0008289083c00208345730008c6115ac0025f24567000aa0d09cc00209c455f0008eb9155c0021ef45530008555082c0020824547000867114cc002aae403f000803d14ac002388452300087290fac0020fa43530008351147c0023a6437b00083790c0c0020c0415b000815900ec00200e450f00095e5061c00206144eb0008815048c00204844d30009741131c0028f94407000840512fc00270944b700084b512ec002a9944b30009a3d12bc002a5444ab0009b9d129c0025c3449f0008761126c00278d448f0008645119c0026d44453000a24d112c0028fc44430009a7910ec0028ba443300095e1109c002877441f000a0a50b0c0020b0441b0009b35105c00269f44130009a89102c00262a440300096710fcc00259d43ef00096c50f9c0021b743e30009a490f5c00266d43d300099390f3c0026a043cb00099cd0efc0025f043b700097310eac0021b8439700086d10e0c002696437f000983d0dac0026cf433700097550cac0026a443270009bee80a8c6a31baa0e1838b250c6d73a126972904bc12e5ce430f6a980026a084ae5f342ff32982410bcd84612698350bbc002a9742eb04d95450b9c0020d087861b742e3000a0b223da4110afe3c21a885790aec00282c42b7000a77d0abe0fe0f1819a12c429f00090d102dcada0c7406b000a06a31c89da004c00232c8cb6709a06aaae96a65a888de24183ca0ab806a303861a0d1801200083ca0508412010807e0d7401301a801211b406b0008012709a06a5a996a20ab806a0a740130009c2624188deaae8cb632c80120009c2681a83ca5a996a28dd814202d82b61869e0e0d1831e30042b73418c0a2fc93ad0abc6ca16d40b7303861a0d1883e783406b0009c2681a88de28e890600488f6240aaba32d8cb20ab800228ea06a0f29c26050806a0d180b62d2817d01ac002130a06a0f288b21868d062fc9aa25cf99566ab99ca01a9ac10abc17a134a37610540b7000a06a7098142093817d004c0020049c2681a8cb202d429f0008dea8689d4a00598f90a5daae6a888525cf428f0b38f450a1c0020ab427f000951d09ec00264e80024f54263000a411097c84e75c402b0008029095cbbe2de42430009a85084c0028b5aa2e90441e30f09f868ee925617190f1076c00240e40cb000a17236280c9005c016009c02600087dd005c002828801682c8c727b781da3629c25076c002828801682c8c722f29ede00a8f0600e870637a81da73a81e288fa5d234341e30f98fe5076c0023c1803a1d98379031c00207640b7000837d027c31e093401700080b6828809e7b780c681a8016078a48a3c585ce3504017000a0a202d809e2f2845e7b78c6a8a885223318906716890256f826203191a607a80161a1a5a1031c0263a081e102dc00202d83ca82899f6362a06a1ed87de47440b70008bca82880b6031807e027a2a20848c6a32c8cc27ab4213000a0a2362a06a8a88bca02d80c609a8daa36982420848df60d38cca7088262968801688fa5d23bc42436fa9c59084c00237a8bca02d826a36aa0a2362a06a8a880c601f8cca708802a9a180161c140c700089de14883ca31c826902dc002362a0a2027a2a2148a06a2fc84b63019fbe7ba82a228199f69748c0a2fa8c0e02d882e112907a9149465027cbca31c80ce8b78cca23d88de2418d8a00083ca1d9814201fa0a27c5824229387fe369809e031834e37a82ba08483461c1861a00a96d5031c0021d9807e8288e1228e85aa186a01613ca23e0bb9ff2031aa3e54393ba4c7944e51494421f49449027cda62778a0637b8df637a8002))) (q (q (ReplayFast.packedGroup 6 0x12882ae0f1816e182a3be83f8aba30d886e2e98ee60c843c71918d960f3821a0df42fb19180fa36586a90abc01e04e8525029c5ee1788076029428709f9bc2093407703e80be01d808209f82623659bc2a9f40a702f80a606381428bf8261084dd9e09840a703e80be17b817605e89b616b80165be80a617884a209887e60dd99d26f0827d03ec0fa0ad813f07682bd03ec5e204f821217a8e8a03e828609f85ae7a7a5968a642873e3828503ec5e216b9e9e03ea29a8bf827d084c13e0ab813e02f8e8216b862212882428b58212329856e0e083d205d859e02d95050abc87604585ad04fc5ea3a08aa239f8e8a2d780be04f822e86ba2d6084820e5eb899104fce823a280be7daa2fe178826209f85466f08bf20be813e70684a64a8413f17c85e601f86b60ab40bf8c180be04f84d2191824e0fc8b5e178827e0f1a2c23a28e8239f86b2151827617c85e601f84b20ab89d6184a2550fcc13e362a306178827e8b08bf23a29d2a16b9fa603ea29904fc4ea36284020fc8bba04f8a7513ac5e202f8d8a8c186a608e81162eea3a67018bee2fc99be25784e91a9c0be99f82b502fe3061a985e267485ee09f80be8a69e9e8b046ab0f3822a0ed46a708ba3061a9827e17846a702fa29a8b0943608b9e9e9aa85ad1a8c9ba17e452786b85251a7c83a17e469319e85e1191ce5e1a4412b3298645009c02604a405f009805d07ac02607a41ef00981ed1a6c02672140e700980e5049c02604946970098d81018c02601846930099241067c02606740d700980d51a2c02637845df00985dd1a1c02633544230098421075c026075454f009854d0dec0260de434b009834919fc02659046730098d6118ac02637245d300988cd16ac02649c4593009917d15ec0263d345370098ed1148c02663342830098281147c0268f744ef00988c1124c026511447f00991d1119c026534443b009949110bc02655344270098f510f7c026552436b00994d90d7c0264a743230098f450afc0263d2428f00993050a2c0264fb41e300987a1055c02654340db2de835d027c54a00f408f1199b55005c0260058afe2c58b0a2c8832202789022398cb203682ba05583421b299260d1857a16b831e18a808e0d740db6e88c3a00980926e89d9602789020c880da005851e05583420d184f216b828e10e409f00980da005809e586809626d89ae7658bde02488260788f4688f8589078c026208a3c1027c016027813f0d085ad027c026078801603682be0a2832202182620d0836a10985e2027822e6f0827e1ea83462d2866a124409f00588ea0af832204f8346027436b0988b1e2c28b162bfa3750a2c02600582be07888ea0218322036828a47a83de0dc84ed0a2c02609881120939ad210841e3005813e021828a02980266e89d9647a8112078428b04f817d036c0260058b222c28b162bf83220369ba20da809609888ea0a28b7e33ca33a366998e8fd8f06202a486030856e178861e11f898a174842e0d0842609f82821ea93e90a2cbc20a2436b0c880da6e880162408bce32c828a0ae4323128890200e428f0b58321036c0260368cb233c8c3e0058b222c78c8a055a33a2e38b6e2c28b162bf83421b2a3760d18f022a1828e7658f860c891e90a3c026025857a021883e20980e2383853647a40db2f080162c883120368ef2528828a27382621488c3e4528f85036c0160a280da2408262765828e5288eea15283950a3c0160a280da240826276583122c88c3e3c08c0e3e1826a1aea5890a2cb222c28b162bf8c7664940db2738049005c0da005828a0099d9601688c2235428b005828e0a2401703688e60a3801600980da2f3836a0a383c230e8c0e16487fe147443b30f8f85036c02610e9d9603689ae3e1828e0da88e201688c22328b2636583c216a858a009859288f40db0a380da0da8c3a0a3867210e836a009804a1628d9a6b4909a11a820519cc02615e802619c81da3d1467330e836910ec28e025436b0a39ba20da88e6025436b6e8828e0da828b10e80960a288d50dadba20a380170ae8016440428f24086720a39ba219f82621ff8c060da467f6e889022f582621b380e10a3cbc2240867230e84a230387fe0098592303828e88f850d0afc02623f82bd19cc90219c820e016c9d60168f8519cc02624088da23f8b262309d9610c466f30ea5b217844db00984d919ac71219245c300985c1199c02655946630099541116c02618880d63388459196c11617e464b009956109dc02609d46471bf824112fc0263d48406162a02a12f463f009813649c46373a482ca7f08e2e2ad4633009a4ed18bc02688f46272259faa17e461f0098eed183e76201042eb00982ea4d9460700992bd126c49a64045fb00991b517ac0263d48121165ce363ba8d16348834d0d8c36209545832af8e9e1e2838644b829a965849d14acd8a36382b1139c3ce0ed8852105441b009949501dc06e01d8095005c6ce005835d0dac0263a7a23e3d185a50cdc0264d9897e) (ReplayFast.packedGroup 6 0xad85ae044820704d80a200e41ff04d866507ec20607dc246191415ba66815a36d41ef14183cd07acd8a06641e702e82160bc405b2c3805a242403f13c9bbe00f419b00a85a504bc12e00e418f188896e198418b26185d905cc5fa26085d902ec0ba6a9416304d842d04fc53a078411f00a816103ccf32095836230ea44e0f0aa3e17840db3ea9ce63b68ed63348a4a28f836e7588ae900bd43600b40b741d85f902cc2d29d8979273f807207440571688039013cc0e30980da064402b013805600a871216a409f08082b5019caba17e40570de8056019837a1368361013c0b2192403f09a82c6027402300882ba00f99d202d81c20bd403f00f82721e2851900fc1ea008804e09c8b8e2e58b7e0ae8262256aa4e00f85e210d851612d99d209e84ba36298626558356164403f30e81ed008c26231a8b960ae807e03c8022099803d03cc2ba01f80b609c8b964b2878a03c81ee0988cc609c82ba01f8b9602d8b4a145804e2dfaa4e30e843503cc26232c81e902dc26231a82e60ad404f01382720ae99d21de8519013cb8e2df8b6e2e58d7a94380b601381ed02dc2720ae80b617993b217c8c7a01f8b9604e8b4a7c540b794382722df8b6e0ae85521de83461448396146819a185807e0a781020798c4e6df85720d7404f1788e82a9084fe013806502be7622afa5960104087025808608282620509e0e674a312a8b84a202b80b616b408702580f20988142021818e005817202580f20988142021818e08384ee23f88da7bd85e503cc26203c811e04f80c20ad823207d8e7e14b413f04780f20838262025814212884ee00281f63a79d2e38d85f24ec85e601f9c621ad86ca01085ca95b81fa1238f5616087e9047c11e0198426163411f047862e0c885a5047c0f2034803a15b81da16ba852009811e1a140f3034844a07f8e023818df604f80f206285fa084832210989ba0769e1a16b421304f84a2163806618b89ba528942a998418b034803a05c8212169863e19a85a903cc1fe04f8df63818e02034844a08384a213b8b42297818a281827e17e80f23a1a0962b8427f083826202588520d483ba23489b68dd81f9062cb4228685ae29881da8f2837a0c8853104fc26202581420629f162d0813d07fc1fe05cc06605c858d08cc1f612682b507fc44a08c826202581422ef8c36382a48636981fe1214233083826202584a213b85fa214835208c88d223ca37609fa56e0d0828e26d82b50a3c4a27bb865207d427f2ef8c823a78ea21ff8e0a1408bf23018e82178869a9b5423317e88520d48096062823209880960509c62034803a0c585cd08fc16218742132148d960d441f701981f507fc51e0c8862e16341fb01981d607dc2be163415f25a8099037ca964e540a318a87120a340774cc813610e405707685ad014cb122c185b900ec03a01480760218902062818e331957a0158051026c2ea04d938d01dc03a01d81220008052117842631082ad01dc05200e802a14a85fa3028c360378c3e8ac85a5015cd9204840530158646134803a01480820159fb5014c076028803a015818a07e81f62fc820a10c820e09888f2a8489fe0df809a0509f1610288b209083d22eb805205784160e0859a0ec82a63f0884e414a6ce13192c23a0812107ecd9604841f709f846e178413fa2385ed028c0561aa8645015c0a218880a204882be090805602f8be604f85fa02884a200e83ce13984022ea80862f088fe0b38bfe153413f028803a04880023108425028c05600e80a2005802a04f82b216980de17e413f01580a2005803a0008c3e0ab40a3015803a028813e3668c3e000413f04f826201581f504fc0a200e80df30fa2fd028c05617e803a2ea84e5015c05600a89b626e803a02881fe169a1f614340a30219bae0844057015812204f85ad015c03a08c824212881223c1800201589b22ae8c42a93aa0a188861e32a82821a2828601f8ac5015c12200e95261288056098916605e88f208f87725e48425015c1fe188803a60c8562000846207f82ae0ed823210f82020908c9e32a84160df83d60e0805602683060378f663da8f6e3f1904a40780a2201841207e8e5a3a0868e13185fe17183e10abc4e617e423f3a782bd07fc5fa36584e500ec03a0be802a1628d9600e82421888ca6052ce2a192403b0be823e363803a26c8cc500ec2fa36382ae0ae8bd2161856608f803a331a5d27458c5613288ee2678c6a6ef81220af8e7e3a2aaa203e814a0dc88aeab881fd0bec25208f42af08f825231c900108fc3b6191821e0ef416f36482bd03ec23e251864502fc3ce3548411029c3120c840770e083b611383d1000c16e02980fa01d80be08b80ea19f800235f8411000ccd250d80010a1c2d214940bf02f80fa05b85e28bf8262365828501de2fe05b85e201d80fa02f8262050818e26d828603e80be178816e01d8262050818e02984a20e98f0608b831e04583820648e822ef861e9fc82821e485d105bc0a60ad82d20be806e03e80be)) (q (ReplayFast.packedGroup 6 0x15f418f04d836a052870e3288cc609040db05282a20398ab204d847e035878a45281d634b9d120ba906e381818e3288a22111a26603640e709585c203982be8c78205039c0e618842570fe80d508ac13610b80d6095882208a425704d80d60da803608ac61e04782270fe85c100dc0d600aa32a00d421b0e8838a170813600981c20e285c204d9e8a0094077086862225f89662638256089984a01d822a5c1407735498468b798360b2946260b84ce01d42cb0df846a1229825089c21a089975d0adc2b61bf870a11942b70f786ee53d402719f802616d42af19f83fe19c42a71c486fe16d428f071824508cc232188428b08586210a0c0961578bba1a0427f4288621044c112188427b00aa6020524253225825109cc0020ca423f08f8621099c23a09142571a7895d094c69e255420308089c105fc20205f424f0948645092c24a19142470938645045c1161914107041864508fc6a2191410f043864508ec65a191417b05e864508dc9b6191422f2678645085c9aa191421308d8645083c23a19141cb0728645070c1c219140ef03b864507fc22e19141b706d864506ec1ba19141bf06f8645071c1c619141ab06a864505dc17619140eb03a864503fc0fe19141b306c864506bc1ae19141cf29c838501acd8a01a41a73a988a9014cafa014417300a858d05ac02a14c41670c68039006c01a0b9405b2bc8059058c34215d40d700980d5054c84e209413f26885f9046c80a17e411726c85f9041c10617e411330d85f9043c11a17e40f330285f9036c81217e40cb30885f9030c87a17e40b704385f902bc5de16d40a31bf803900bc84234a402702d81360a280ca00b81360308666045802a00982821be861d00bc0b60ad813610b80260308666393847e04582da028802a13082821878abe0d89cf27a7a7d69659da2188826e034807217e8862198899e00ba76202b881a740a33e29980d900bdcf200ba729036c2da2d58d1616585421408e95030c13600981160b680b608180da030a1fe10b8a9217e9da20ad40c33b2802a03040db3b2802a04d821200981160818abe38f87463b2813611f82da0288b560cc80b6130a1fe10b8b3204f814a03690960548dc27558d9630e8c063078d7e04480f225440db3a48b5200a80da26a82b5054c026081813604582da87f842e2cca86a27d413f04d8116081802687f842e2cc8eca188814a0af94ca755914e3709b7627d826e05a411702d85ad028c0a2026411387c813ea1340f32c688a205940a302880cb02d82b5028c02672c81360a280a2188802a00985ae0b69da235a85f9028c02a04d80a203c828a04780ca18740f382d8025032c0f216b40a302885fa20c802a009813611f866602d828a0cc811e16b861e2afa3da73c9e9e01c814a1758e9237a8152aa380ae198896605d87121cb80c902ddcb200940a3052813619980a2058802a3a485d637a80b630d861e05caaa502dc02679785ad028c1fe30d802a1878a963738e26aa991524308e61009c1a6083802a009811604d847e1708216199873e073915245590c277880a217884d619180b6187879603040b796a80b5028c11606985c20b4813611f820e00a80a208f8646a1981127ac9cee18781b62cb842e0e48dea3b1a59e386423f009802a083813608586661cf81ce455908a028893208ccc3e17e421706985c271f8115069c33219c802a028811604d80261ce81a60b2836e3ef915e073866603c8205073ccea74c40a30288621009c0a2188802617e81ce026820e0858c3618742170458c3e04d86662d58aba1788656396873e0ff802a13081360528322635842e27596ea67241cf045802617e809a0739c7e170420f04d8155073c1ce081c11e187402700981fe081802a04580a204d828a11f86220d8823d078c11219140270098099030c94a0524027028862207881360558116136885a1cf802a009803a0528b3e3a49f764539cc63afa60a3708c8e8b580c1078c5c23b284c2078802a0288622213811604d86720838a9e2a4861e10b90fa084c14a1758369083c1361d1833200a820e198899a225814a1c483ee18d420f0ad8b3a1d1833200a8b4e26a814a3a480da44aa0b9045c02a04585ae081c1360768665045c14a16b813604586460288eca18881561cf85d63a49f7637a81734539cc62cf802682e8ec21768c8e0cf8085045c1360e88605028c67200a813602886666fd914e73181361998fd605240a307680a20e3864605c814a16b811608241733528206328814a04d820e12480a200a867205c8d6e43990ea40290726dd9cc699e85ae187821243e836a1c382428b29d29084c5fa04d866200a842e14da0820d588b9083c5ae028838e19181120828149081c6720288d4a130811e187814a16b82b60818112082c71200e42070ad85ae04d849215e845a026899e798842a04d847e05282060da870e18e83c9081c99e798a762264820d028c672130813608285e20ff80a2081947e0f5420f0f5835a5e7420b) (ReplayFast.packedGroup 6 0x58854a0669bc6162403b6e0805a098402300780ba263897e0038022082804a01d824200e80be0e08ca68b580c26b4992a2f984fa31f80860f496fa09494f6051859e15b4077050820a003801e0469ad20948075046c142082801e003862601dc2b60898085012c022082801e263800e244811a885801e003812e07e82226b497d235497d5008c01e263800e008804a97486260aea2d605280a20754023007800e0088262020a2d600e8166079813a05f4023003801e263a5d2189815205281d6028a2d6674802201d40bb003801e5a2968608b82ee02e81ee020890607d81a605f422f003820a08b830d082cbba082422f050801e0038352089c08205f421f08985e107ac1ea188421b340862101dcd4a01d40cb0328621005c016188421719b8621075cd4a075419b0668621083c366188406b01a8621004c012188400b0028621038c0e2188420b352a621064c1921884103040862107dcd4a6fb419f108862105eca4e1884177a85862105bc95a188416b8088621054cd4a745414f9918621049df02188411716f862103fccb218840fb3cc862103bcd9618840df35f8621036cd7218840cf33d8621025cc0e18840933668621022cc2618840533078621013cd8a188400f003801e011c3fa027400f037800e0f0804d003c0de003803a01180920228082025804a2f488ee15a88b200a8406364816e01484260c98dbe0338e5aaa8a9b610783ea2ec8126201904e43f8de636886ba1424097037808202580fe00a80d9037c00e0b880de23d9ffa03e40df0038086015404f01380ee03780ff025800e04b801e188814a329821e5f440df037801d03bc096007802a03780db3658589025c00e00788f680a9ffa3648209013c04e363804e00388f623b801e0c9802a12f84f20cb82d65e4404f01288f2155800e007814a015817e02884ee04e971e1378e9e067899a00a80ed003c01e8b582e28c4809673a9ffa003401f0078236188822e0458966013802a0528ca635b90e6420867e02682a620c8ce224a8aca357404f0a7801e0138096021820e015402703f85ad007c16a00980da007827605d8912025814e7c68bde2d0815105dd1c68b582b905ac0260078016991802a05a8406162a2d67fe81f5053c25601240db009801e0368016244814e0ae9ffa092414f0368026005891232c8cb600a801e053a646101414f7fe821a9a940db009801e188814a32980da0a98241036c6220528bba974a62218982ba8b5803a028821612597d5009c02600a80ea00fc14a02886fe0438271009c14a05e801e009814e1888ca60f396865a29aa616886fe2eea5d22489552241a2de0369aaa00f81be085414f09da2d607a8351036c14a3299aa6974a5da0859aa9009c17605e8026005814e091a2d607a84a25be82860fd80d9053c14e05240270528026053d9d20a4402718889760528ca600780261bf8242974814d09dc292052414f976809903bc2be14340db07885ad007c01e052829a013cbba07a8cbe9888021007c282128814e05e81760a7808601580da09d81e203b99d218885460108c3a922801e013429f052829b8b5829302880e9053c4a24408912025804a8b59d9602481fa05381ba13d912e01042830a0a2fe0a1c08616880da188800206642832449ba20254257915891508ac84606f8955089c0d666f40f303c8621086c10e07d42171068ce20ba415b1ad826100cc562056829d007c5ae86b82a9003c032003801e0cb8286027420b00a984d04fc13e18840a724f80a5053c04a05381f9037c14205f402f00b80dd075c02e0cd406300b8061067c02e06740af00b80ad063c02e4e5413700b927903ac02e16d40e700b93a9036c14a16882fd035c97a02640bf02f824100dc1d2094402f00b814a0398256170838e08e820900bc0da2a4814a03980d600a813600b819603a81ae07281ba063861e11f82ea07382764f3909e00d90962b786224208ae5073e762010829a03f8315063c0d600b80ea070815704785c103ac1d6035402f03583fa04d847e055866203985c2047838e187802e188803608d824a091834a05e817603a860d00bc5c2047861e0e3813611f8156198814a03980d600a8d4a06382ea225822e00b894e976895617582be3478a7e0d38349063c14a082883225d8d4a170811e187838e04d847e05586620368a9205280e603480ea07880fe217905e6dd93ce0d2a7620108176092a2d602595520a0415722c814a03680d600a813609585c2047861e05586668ca8622328818e26088c62b78b2a09b81cd055c0e6170811e187838e0cc80da2a4814a2cc89d2035802a04d8e9280c88c60d286227778e923b28b5200a81561a59d8a7f0914e20c90ba0ba888a0858635075c38e08940e7086813618140db0868136181813610b822a03980da3a781360da8b5a2ac89d6035814a1c3818e56881d638d82a297d82921e2849e5eb80390a8c13611f87f603541d703980da04d836a052870e035861e10986320558642))))) (q (q (q (ReplayFast.packedGroup 5 0x4558f8a4229de20f689363fc89662918a2e00f81c602680e6070867e33a873206d81aa136819609380d208e810e0418136178804219d84e20c2847209b911612b4003039802a0009e8a00280ea136801e02680ae176867e0528e929bf823e00f8249007c28a007824a01b82de00d83762c78229000c14a16b800a03a85c23a4804a19f8736176802a008a6fe026828a092824607880ea00a84420a98001012c0ea170a552052804a07880a1012c00a03a85da170873600aa552012809a0088832057803a334804e03b8441013c24a6ab80021ec8925012c00a0a2827e0928246229aa0500edd3e09e40370b78525008c23e099401f0a2828d006c0a2052401701a8085004c00a07b80c63ca830d003c3ae04d400b007809e008801200a800e002801a036801601386268b58295006c00a008800e006804a024401b0d0801200283c2008800e0868bc60b1805a045816a2d7802a03780ce09a801a02096ba64a83aa0c0847a152855a180a88a00d807a0ac401b00a8589002c022004816a00a81ea00280de068400b004802207a800e7aa809229f9d220c88e8200240130d08022003801200683c229c8aa2114825e07a86d5006c01a00e80120d08b5e008800e014809206680fe8b5805e24188de8c18096186405f00a800e00780d65d64053008803a004800e007804e01280d60d4404b005814e013800e8bf99da067401b00e80120d080220038bc60148bbe2ee808a2f080e206481021b5891201f801a003801e024815a0c885b2087403b008800e2f980da128803a11d82c500ec022037801200e8bc6066403b03684a22f980de00a803a05d816205c858a152983100ec4a206083422d7802a003801e0ce8d460b082622e3805a2b8814a0358b42224808d004c342008802a03c8112032823200e8afa114861e00480de0368182012833a0f99a761df869201840130d08afa1148b42008823203280f2003805e05b826a05e840e005848224480128be8086083405f00882320d08452032811203c8b8e01780120c880a6748405f2e38342114816228d854a0c885a2048403b0088232032811203c834200e805e1e1a97606182c628d817a05883221529d52066405f00880ca03c805e13682c5017c02208c80ca04480f20d084520178322004405f0d08b5e7488a6a3908ae1004c02a0038092060801205ba1a240c8bfa152805d00ec23203280f20d08b5e00380de03684a206082c6012833a00e8d45012c4a200a8176) (ReplayFast.packedGroup 4 0x639cfe09685e100fc00202782d21878abe136801e1308006180979273fa76202c8cba01c852238f89ed008c006039814a3a4801e1cc800200a86f61f0902e40d9ce67948ed628c8a420854017007800603987320059eba05240170028966176914e41c9cc6005401f19f8046000401700a80022b38149001c1da00140130cb8001001c09e000c002001801203e8156187401304c80e9001c1da000c01e16b801e1708206004800600080ea039801e1708736008801619f802606f84da06c80427a6818e7a781ce052867207c8601009c00a176809a057883233a8039005c00a004800600884da176800206581ca06b81ba026815e01088323fc9e9a421818e7948a921fe8855004c00a00885da000821207f801619f81ca0578011005c00a039801e170801607885e2047861e0528e9200080aa00880ea1cd84da176802a9bf809a06c81ce12a8601005c01e16b40070078026002802203a80e600785c2176802a0008196005828a0268ff242291560e681360528006736861e7a78671008c02a08f8022041801709380820058055008c00a08f801e170800203aa5527b5823a093401f00285da039802a000819603a81c6070809a19f888e1cc8cea09e9152)) (q (ReplayFast.packedGroup 3 0x51f99d5003c00a00f8672004800e176800200e8972026869e00581262d584da00784c2001802a044823203280f218785e294d826a0e782ae27785c20b48a8a6bc801a02d802e180a88a00c402f178861e034998e115a8523f6802e44681dd00fc00a004800e176800200e8972026869e00581262d584da0b680ca03c889e9c18269003c002019800d00ec112005800600a83226ab4017002801e00180e61cc85da00a8002259801604f809a33a8be22908039005c0020cb800a00580020808966008c00a187814a17684da00180e600a800202782d27f4803e1bd802222f865e) (ReplayFast.packedGroup 2 0x3818a00780060398732008802500ac10a03d8016000800e027801e00180e61cc8026136853e0748035004c00a000800e062801e00180e61cc8026178801219e8021004c00a0058002003818a027801e00180e61cc801219c877e6c0401300285e2000800e062801600784c217d83fe))) (q (ReplayFast.packedGroup 1 0xa428129000c0ea000832e0028002003818a00583ce00186021bd8149001c01a0028002003818a005801200a8672001864e69940070028002) (ReplayFast.packedGroup 0 0x3a814a0028002))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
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
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z672:=zu 13 0 [12,15,9] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1012:=zl 19 0 [18,17,23,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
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
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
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
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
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
  have Z1505:=zu 28 1 [30,24,60] (by decide)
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
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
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
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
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
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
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
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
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
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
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
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  intro h16 h22 h24 h48 h78 h88 h92 h93 h112 h116 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u52 := (R u116 (m.sepC 51 (by decide)) 116)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33423 := ⟨⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 25 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z954,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z954,Z954⟩,⟨Z1755,(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),Z1755,Z1755⟩,bk113.2.1.1.1.2.1⟩,⟨⟨Z179,(zb 57 4 (by decide)),Z179,Z179⟩,⟨Z1191,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1191,Z1191⟩,⟨Z1988,(zp false [9,30,63] [] 0 0 (by decide)),Z1988,Z1988⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨Z353,(R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u112 112),Z353,Z353⟩,⟨Z1365,(zp false [5,53] [40] 1 0 (by decide)),Z1365,Z1365⟩,⟨Z2196,(R (R (zp false [20,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z2196,Z2196⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨Z579,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z579,Z579⟩,⟨Z1535,(zp false [3,5,53] [] 0 0 (by decide)),Z1535,Z1535⟩,⟨bk109.2.1.1.2.1,(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 11 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z991,(zp true [19,31,41] [] 0 0 (by decide)),Z991,Z991⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp false [6,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(R u116 (zu 51 1 [59,35,19] (by decide)) 116)⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 61 5 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1284,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1284,Z1284⟩,⟨Z2029,(R (R (zp false [17,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z2029,Z2029⟩,(zl 54 1 [55,50,62,38,22] (by decide))⟩,⟨⟨(R Z401 u80 80),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1417,(zp false [17,29] [46] 0 1 (by decide)),Z1417,Z1417⟩,⟨bk43.1.2.1.2.2.2,(zp false [20,53,63] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,bk107.2.2.2.1.1⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1591,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z1591,Z1591⟩,⟨bk109.2.1.2.2.1,(zp false [29,53,57] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u126 126)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 38 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u93 Z1088 93),(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u116 Z1882 116),(zp false [9,17,57] [] 0 0 (by decide)),(R u116 Z1882 116),(R u116 Z1882 116)⟩,bk113.2.1.2.2.2.2⟩,⟨⟨(R Z295 u78 78),(R (R (zp true [11,47] [32] 0 1 (by decide)) u48 48) u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1315,(R (R (R (zp true [35,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1315,Z1315⟩,⟨Z2061,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2061,Z2061⟩,(R u116 (zu 55 1 [54,51,39] (by decide)) 116)⟩,⟨⟨Z480,(R (R (zp true [11,14,47] [] 0 0 (by decide)) u48 48) u112 112),Z480,Z480⟩,⟨Z1433,(R (R (zp false [23,33] [40] 1 0 (by decide)) u24 24) u88 88),Z1433,Z1433⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u116 (zu 59 1 [57,63,51] (by decide)) 116)⟩,⟨⟨(R Z775 u80 80),(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 Z1611 93),(R (R (zp false [5,17,23] [] 0 0 (by decide)) u24 24) u88 88),(R u93 Z1611 93),(R u93 Z1611 93)⟩,bk113.1.1.2.2.1,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 44 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1148,(zp true [25,26,37] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1967,(zp false [9,24,29] [] 0 0 (by decide)),Z1967,Z1967⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u86 86)⟩,⟨⟨Z334,(R (R (zp true [25,47] [32] 0 1 (by decide)) u48 48) u112 112),Z334,Z334⟩,⟨Z1339,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u48 48) u112 112),Z1339,Z1339⟩,⟨(R Z2097 u112 112),(R (R (zp false [18,23,53] [] 0 0 (by decide)) u24 24) u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(m.sepC 57 (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(zp true [11,31,59] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u93 Z1506 93),(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R Z2294 u112 112),(R (R (zp false [23,54,63] [] 0 0 (by decide)) u24 24) u88 88),(R Z2294 u112 112),(R Z2294 u112 112)⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [14,22,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1647 u24 24),(R (R (zp false [5,23,29] [] 0 0 (by decide)) u24 24) u88 88),(R Z1647 u24 24),(R Z1647 u24 24)⟩,(R u116 bk113.1.2.1.2.2.2 116),(zb 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 26 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z968,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z968,Z968⟩,⟨Z1771,(zp false [5,30,53] [] 0 0 (by decide)),Z1771,Z1771⟩,(R u116 (zu 51 1 [50,59,35] (by decide)) 116)⟩,⟨⟨Z184,(zb 59 2 (by decide)),Z184,Z184⟩,⟨(R Z1196 u88 88),(zp true [26,31,59] [] 0 0 (by decide)),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1992,(R (R (zp false [17,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1992,Z1992⟩,(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [47,62] [16] 1 0 (by decide)) u48 48) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1397,(R (R (zp false [6,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1397,Z1397⟩,⟨Z2201,(R (R (zp false [20,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z2201,Z2201⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩,⟨⟨Z606,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u78 78) u126 126),Z606,Z606⟩,⟨(R u22 Z1539 22),(zp false [3,9,53] [] 0 0 (by decide)),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨bk109.1.2.2.1.1,(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 63 0 [62,61,31] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 33 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R (R Z1012 u24 24) u52 52),(zp true [19,31,62] [] 0 0 (by decide)),(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,⟨Z1850,(zp false [6,24,54] [] 0 0 (by decide)),Z1850,Z1850⟩,(R u116 (zl 51 1 [50,49,59,35,19] (by decide)) 116)⟩,⟨⟨bk65.2.2.2.1.1,(zb 62 2 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u93 Z1292 93),(zp true [31,41,59] [] 0 0 (by decide)),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2043,(R (R (zp false [17,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z2043,Z2043⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (zp true [7,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1421,(R (R (zp false [18,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1421,Z1421⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [23,24,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R u16 Z682 16),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1599 93),(zp false [3,29,53] [] 0 0 (by decide)),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [39,53,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112) u126 126)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 39 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u22 Z1102 22),(zp true [22,31,38] [] 0 0 (by decide)),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1913,(zp false [9,20,24] [] 0 0 (by decide)),Z1913,Z1913⟩,(zu 53 0 [52,55,61] (by decide))⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (R (zp true [13,47] [16] 1 0 (by decide)) u48 48) u78 78) u112 112),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1319,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1319,Z1319⟩,⟨(R Z2073 u48 48),(zp false [17,29,63] [] 0 0 (by decide)),(R Z2073 u48 48),(R Z2073 u48 48)⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨Z489,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u48 48) u112 112),Z489,Z489⟩,⟨(R u93 Z1493 93),(R (R (zp false [23,53] [46] 0 1 (by decide)) u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R u16 Z780 16),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1615,(zp false [5,17,33] [] 0 0 (by decide)),Z1615,Z1615⟩,bk113.1.1.2.2.2.2,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 48 0 (by decide)),Z141,Z141⟩,⟨Z1163,(zp true [25,31,38] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1973,(zp false [9,24,63] [] 0 0 (by decide)),Z1973,Z1973⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z341,(R (R (zp true [31,47] [16] 1 0 (by decide)) u48 48) u112 112),Z341,Z341⟩,⟨Z1350,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u112 112),Z1350,Z1350⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,37,55] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u93 Z1513 93),(zp false [29,57] [40] 1 0 (by decide)),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨Z883,(R (zp true [14,25,61] [] 0 0 (by decide)) u126 126),Z883,Z883⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R (zp false [5,23,53] [] 0 0 (by decide)) u24 24) u88 88),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,bk113.1.2.2.1.2.2,(zb 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 30 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z979,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z979,Z979⟩,⟨Z1780,(zp false [5,57,63] [] 0 0 (by decide)),Z1780,Z1780⟩,(R u116 (zu 51 1 [49,55,35] (by decide)) 116)⟩,⟨⟨Z188,(m.conC 0 (by decide)),Z188,Z188⟩,⟨Z1254,(R (R (zp true [26,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1254,Z1254⟩,⟨Z1996,(zp false [17,20,29] [] 0 0 (by decide)),Z1996,Z1996⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨Z366,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z366,Z366⟩,⟨(R Z1407 u92 92),(zp false [9,29] [40] 1 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2205,(zp false [20,24,63] [] 0 0 (by decide)),Z2205,Z2205⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R Z615 u92 92),(R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1577,(R (R (zp false [3,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1577,Z1577⟩,⟨bk109.2.1.2.1.1,(R (zp false [27,54,63] [] 0 0 (by decide)) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zu 63 0 [61,59,55] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 35 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u116 Z1019 116),(zp true [19,38,55] [] 0 0 (by decide)),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1863 u52 52),(R (R (zp false [9,17,23] [] 0 0 (by decide)) u24 24) u88 88),(R Z1863 u52 52),(R Z1863 u52 52)⟩,bk49.2.2.1.2.1⟩,⟨⟨Z247,(zp true [7,11] [32] 0 1 (by decide)),Z247,Z247⟩,⟨Z1307,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1307,Z1307⟩,⟨Z2048,(zp false [17,24,39] [] 0 0 (by decide)),Z2048,Z2048⟩,(R (R (zl 55 0 [54,53,51,63,23] (by decide)) u24 24) u52 52)⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (R (zp true [7,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1425,(R (R (zp false [23,24] [40] 1 0 (by decide)) u24 24) u88 88),Z1425,Z1425⟩,⟨bk107.1.2.2.2.1.1,(R (R (R (zp false [23,27,33] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u52 52)⟩,⟨⟨Z696,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u78 78) u126 126),Z696,Z696⟩,⟨Z1603,(zp false [5,6,29] [] 0 0 (by decide)),Z1603,Z1603⟩,bk49.1.1.2.1.2.2,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 41 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u22 Z1112 22),(R (R (zp true [22,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp false [9,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(zu 53 0 [55,61,37] (by decide))⟩,⟨⟨Z314,(R (R (zp true [14,47] [16] 1 0 (by decide)) u48 48) u112 112),Z314,Z314⟩,⟨Z1323,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1323,Z1323⟩,⟨Z2081,(zp false [17,53,63] [] 0 0 (by decide)),Z2081,Z2081⟩,bk49.2.2.2.1.1⟩,⟨⟨Z501,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z501,Z501⟩,⟨(R u93 Z1497 93),(R (R (zp false [23,63] [40] 1 0 (by decide)) u24 24) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp false [23,33,63] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R u109 (R u93 (zu 60 1 [56,44,28] (by decide)) 93) 109)⟩,⟨⟨(R u16 Z788 16),(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1623,(zp false [5,18,53] [] 0 0 (by decide)),Z1623,Z1623⟩,bk113.1.1.1.1.1,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 54 5 (by decide)),Z164,Z164⟩,⟨(R Z1172 u24 24),(R (zp true [25,31,61] [] 0 0 (by decide)) u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1980,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z1980,Z1980⟩,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨Z345,(R (R (zp true [37,47] [32] 0 1 (by decide)) u48 48) u112 112),Z345,Z345⟩,⟨(R Z1354 u92 92),(R (R (zp false [3,23] [46] 0 1 (by decide)) u24 24) u88 88),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [18,29,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u93 Z1517 93),(zp false [33,57] [40] 1 0 (by decide)),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk45.1.2.1.2.1,(zp false [24,29,53] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z924,(zp true [14,26,62] [] 0 0 (by decide)),Z924,Z924⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [5,24,29] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,bk49.2.1.1.1.2.1,(zb 21 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 31 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z985,(zp true [19,22,55] [] 0 0 (by decide)),Z985,Z985⟩,⟨bk43.1.1.2.1.2.2,(zp false [6,18,54] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,(R u116 (zu 51 1 [49,35,19] (by decide)) 116)⟩,⟨⟨Z193,(m.conC 7 (by decide)),Z193,Z193⟩,⟨(R Z1279 u29 29),(R (R (R (zp true [26,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2020,(R (R (zp false [17,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z2020,Z2020⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨Z383,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u48 48) u112 112),Z383,Z383⟩,⟨(R Z1411 u92 92),(R (R (zp false [17,23] [46] 0 1 (by decide)) u24 24) u88 88),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.2.1.1.1.1,(zp false [20,29,53] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk107.2.2.2.2.1.1⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1581,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z1581,Z1581⟩,⟨bk45.2.1.2.1.2.2,(zp false [29,30,57] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zu 63 1 [62,59,55] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 37 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1042,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1042,Z1042⟩,⟨(R u116 Z1875 116),(zp false [9,17,30] [] 0 0 (by decide)),(R u116 Z1875 116),(R u116 Z1875 116)⟩,bk113.2.2.1.1.1⟩,⟨⟨Z269,(R (R (zp true [7,47] [32] 0 1 (by decide)) u48 48) u112 112),Z269,Z269⟩,⟨Z1311,(R (R (zp true [35,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1311,Z1311⟩,⟨Z2053,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z2053,Z2053⟩,(R u116 (zu 55 1 [54,53,51] (by decide)) 116)⟩,⟨⟨Z471,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z471,Z471⟩,⟨Z1429,(R (R (zp false [23,29] [40] 1 0 (by decide)) u24 24) u88 88),Z1429,Z1429⟩,⟨bk107.2.1.1.1.2.2,(R (R (R (zp false [23,27,57] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u52 52)⟩,⟨⟨Z764,(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),Z764,Z764⟩,⟨Z1607,(zp false [5,9,57] [] 0 0 (by decide)),Z1607,Z1607⟩,bk113.1.1.1.2.2.2,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 42 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R (R u22 Z1116 22) u24 24),(R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R (R u22 Z1116 22) u24 24),(R (R u22 Z1116 22) u24 24)⟩,⟨Z1943,(R (R (zp false [9,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z1943,Z1943⟩,(zu 53 1 [52,55,37] (by decide))⟩,⟨⟨Z330,(R (R (zp true [19,47] [32] 0 1 (by decide)) u48 48) u112 112),Z330,Z330⟩,⟨Z1327,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1327,Z1327⟩,⟨Z2088,(R (R (R (zp false [18,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z2088,Z2088⟩,bk113.2.2.2.2.2.1⟩,⟨⟨(R Z508 u78 78),(zp true [11,26,59] [] 0 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1501 93),(zp false [24,57] [46] 0 1 (by decide)),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [23,53,54] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u16 Z1637 16),(zp false [5,20,30] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,bk49.1.2.2.2.2.2,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨Z174,(zb 55 3 (by decide)),Z174,Z174⟩,⟨Z1187,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1187,Z1187⟩,⟨Z1984,(zp false [9,29,53] [] 0 0 (by decide)),Z1984,Z1984⟩,(zu 54 1 [55,52,62] (by decide))⟩,⟨⟨Z349,(R (R (zp true [41,47] [32] 0 1 (by decide)) u48 48) u112 112),Z349,Z349⟩,⟨(R Z1359 u92 92),(R (R (zp false [5,23] [40] 1 0 (by decide)) u24 24) u88 88),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2177,(R (R (zp false [20,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z2177,Z2177⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨Z559,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z559,Z559⟩,⟨Z1531,(zp false [3,5,20] [] 0 0 (by decide)),Z1531,Z1531⟩,⟨bk109.1.2.2.2.2.1,(zp false [24,57,63] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨Z933,(zp true [14,31,59] [] 0 0 (by decide)),Z933,Z933⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,(R u116 bk113.2.1.2.1.1 116),(zb 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 25 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z959,(R (R (zp true [14,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z959,Z959⟩,⟨Z1756,(zp false [5,29,53] [] 0 0 (by decide)),Z1756,Z1756⟩,(R u116 (zu 51 1 [50,55,59] (by decide)) 116)⟩,⟨⟨Z180,(m.conC 2 (by decide)),Z180,Z180⟩,⟨Z1192,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1192,Z1192⟩,⟨Z1989,(zp false [9,39,53] [] 0 0 (by decide)),Z1989,Z1989⟩,(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨Z354,(R (R (R (zp true [47,61] [16] 1 0 (by decide)) u48 48) u112 112) u126 126),Z354,Z354⟩,⟨Z1371,(zp false [5,57] [40] 1 0 (by decide)),Z1371,Z1371⟩,⟨Z2197,(R (R (zp false [20,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2197,Z2197⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨(R u16 Z582 16),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u22 Z1536 22),(R (R (zp false [3,6,23] [] 0 0 (by decide)) u24 24) u88 88),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(m.sepC 63 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 33 0 (by decide)),Z35,Z35⟩,⟨Z992,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z992,Z992⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp false [6,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(R u116 (zl 51 1 [50,49,55,59,35] (by decide)) 116)⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 62 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u93 Z1286 93),(R (R (zp true [31,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2032,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2032,Z2032⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨(R Z402 u88 88),(R (R (zp true [7,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1418,(zp false [17,53] [46] 0 1 (by decide)),Z1418,Z1418⟩,⟨bk43.1.2.1.2.2.1,(R (R (R (zp false [23,24,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1592,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z1592,Z1592⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(zp false [29,53,63] [] 0 0 (by decide)),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112) u126 126)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 38 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R Z1091 u86 86),(zp true [22,25,41] [] 0 0 (by decide)),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1885,(zp false [9,17,63] [] 0 0 (by decide)),Z1885,Z1885⟩,bk113.2.1.2.2.2.1⟩,⟨⟨(R Z296 u86 86),(R (zp true [11,61] [32] 0 0 (by decide)) u126 126),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1316,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1316,Z1316⟩,⟨Z2062,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),Z2062,Z2062⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨Z483,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u48 48) u112 112),Z483,Z483⟩,⟨Z1434,(R (R (zp false [23,39] [40] 1 0 (by decide)) u24 24) u88 88),Z1434,Z1434⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u116 (zu 59 1 [57,51,43] (by decide)) 116)⟩,⟨⟨Z776,(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z776,Z776⟩,⟨(R u93 Z1612 93),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u93 Z1612 93),(R u93 Z1612 93)⟩,bk113.1.1.2.1.2.1,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 44 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1159,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1159,Z1159⟩,⟨Z1969,(zp false [9,24,39] [] 0 0 (by decide)),Z1969,Z1969⟩,(R (R (zl 53 1 [52,55,61,37,21] (by decide)) u86 86) u126 126)⟩,⟨⟨Z335,(R (R (zp true [26,47] [16] 1 0 (by decide)) u48 48) u112 112),Z335,Z335⟩,⟨Z1341,(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1341,Z1341⟩,⟨(R Z2099 u112 112),(R (R (zp false [18,23,54] [] 0 0 (by decide)) u24 24) u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u93 Z1507 93),(zp false [29,30] [40] 0 0 (by decide)),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk45.1.2.2.2.2.1,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [14,25,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1655,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z1655,Z1655⟩,(R u116 bk113.1.2.1.2.2.1 116),(zb 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 26 4 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z969,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z969,Z969⟩,⟨Z1772,(zp false [5,39,63] [] 0 0 (by decide)),Z1772,Z1772⟩,(R u116 (zu 51 1 [50,59,19] (by decide)) 116)⟩,⟨⟨Z185,(m.conC 8 (by decide)),Z185,Z185⟩,⟨(R Z1197 u88 88),(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1993,(zp false [17,18,29] [] 0 0 (by decide)),Z1993,Z1993⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨Z360,(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u112 112),Z360,Z360⟩,⟨Z1400,(zp false [6,53] [46] 0 1 (by decide)),Z1400,Z1400⟩,⟨Z2202,(R (R (zp false [20,23,63] [] 0 0 (by decide)) u24 24) u88 88),Z2202,Z2202⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1546 93),(R (R (zp false [3,17,23] [] 0 0 (by decide)) u24 24) u88 88),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 63 0 [62,59,55] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 33 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R (R Z1014 u24 24) u52 52),(R (R (zp true [19,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R Z1858 u52 52),(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),(R Z1858 u52 52),(R Z1858 u52 52)⟩,(R u116 (zl 51 1 [50,55,59,35,19] (by decide)) 116)⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 62 3 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u93 Z1293 93),(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2044,(R (R (zp false [17,23,63] [] 0 0 (by decide)) u24 24) u88 88),Z2044,Z2044⟩,(zu 55 0 [54,63,39] (by decide))⟩,⟨⟨Z406,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z406,Z406⟩,⟨Z1422,(R (R (zp false [18,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1422,Z1422⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp false [23,24,63] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨(R u16 Z683 16),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1600 93),(zp false [3,29,63] [] 0 0 (by decide)),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [39,57,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 41 0 (by decide)),Z87,Z87⟩,⟨(R u22 Z1103 22),(R (R (zp true [22,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨bk109.1.1.2.1.1,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(R u22 (zu 53 0 [52,61,21] (by decide)) 22)⟩,⟨⟨Z300,(R (R (R (zp true [13,47] [32] 0 0 (by decide)) u48 48) u78 78) u112 112),Z300,Z300⟩,⟨Z1320,(R (R (R (zp true [37,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1320,Z1320⟩,⟨Z2076,(zp false [17,30,53] [] 0 0 (by decide)),Z2076,Z2076⟩,(R u116 (zu 55 1 [51,63,39] (by decide)) 116)⟩,⟨⟨Z495,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),Z495,Z495⟩,⟨(R u93 Z1494 93),(R (R (zp false [23,54] [40] 1 0 (by decide)) u24 24) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R u16 Z782 16),(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1616,(zp false [5,17,53] [] 0 0 (by decide)),Z1616,Z1616⟩,bk113.1.1.2.2.2.1,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 48 2 (by decide)),Z160,Z160⟩,⟨Z1164,(zp true [25,31,41] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1975,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z1975,Z1975⟩,(zu 54 0 [55,52,62] (by decide))⟩,⟨⟨Z342,(R (R (zp true [31,47] [32] 0 1 (by decide)) u48 48) u112 112),Z342,Z342⟩,⟨Z1351,(R (R (R (zp true [47,61,62] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1351,Z1351⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u93 Z1514 93),(zp false [29,63] [46] 0 1 (by decide)),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨bk45.1.2.2.1.1,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R u22 Z894 22),(zp true [14,26,31] [] 0 0 (by decide)),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R (zp false [5,23,54] [] 0 0 (by decide)) u24 24) u88 88),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,bk113.2.1.1.1.1,(zb 19 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 30 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z980,(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),Z980,Z980⟩,⟨Z1781,(R (R (zp false [6,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z1781,Z1781⟩,(R u116 (zu 51 1 [49,55,19] (by decide)) 116)⟩,⟨⟨Z190,(m.conC 1 (by decide)),Z190,Z190⟩,⟨Z1258,(R (R (zp true [26,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1258,Z1258⟩,⟨Z2006,(zp false [17,20,30] [] 0 0 (by decide)),Z2006,Z2006⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨(R u16 Z368 16),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1408 u92 92),(zp false [9,53] [40] 1 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2206,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z2206,Z2206⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1578,(zp false [3,18,29] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u109 Z2328 109),(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zu 63 0 [61,59,31] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 35 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u116 Z1025 116),(zp true [19,38,62] [] 0 0 (by decide)),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1866 116),(zp false [9,17,24] [] 0 0 (by decide)),(R u116 Z1866 116),(R u116 Z1866 116)⟩,bk113.2.2.1.2.1⟩,⟨⟨(R u22 Z261 22),(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1308,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1308,Z1308⟩,⟨Z2049,(zp false [17,24,53] [] 0 0 (by decide)),Z2049,Z2049⟩,(R (zl 55 0 [54,53,63,39,23] (by decide)) u24 24)⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u112 112),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1426,(R (R (zp false [23,24] [46] 0 1 (by decide)) u24 24) u88 88),Z1426,Z1426⟩,⟨bk107.1.2.2.1.2.1,(R (R (R (zp false [23,27,39] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (zl 59 0 [58,57,63,51,27] (by decide)) u52 52)⟩,⟨⟨Z724,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨Z1604,(R (R (zp false [5,9,23] [] 0 0 (by decide)) u24 24) u88 88),Z1604,Z1604⟩,(R u49 (zl 48 0 [49,50,52,56,32,16] (by decide)) 49),(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 41 4 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u22 Z1113 22),(R (R (zp true [22,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨bk109.1.1.2.2.2.1,(R (R (R (zp false [9,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R u22 (zu 53 0 [55,61,21] (by decide)) 22)⟩,⟨⟨Z320,(R (R (zp true [14,47] [32] 0 1 (by decide)) u48 48) u112 112),Z320,Z320⟩,⟨Z1324,(R (R (zp true [38,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1324,Z1324⟩,⟨Z2082,(zp false [17,57,63] [] 0 0 (by decide)),Z2082,Z2082⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z505,(zp true [11,25,59] [] 0 0 (by decide)),Z505,Z505⟩,⟨(R u93 Z1498 93),(R (R (zp false [23,63] [46] 0 1 (by decide)) u24 24) u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [23,39,53] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R u109 (R u93 (zu 60 1 [52,44,28] (by decide)) 93) 109)⟩,⟨⟨(R u16 Z789 16),(R (R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u48 48) u78 78) u112 112) u126 126),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1625,(zp false [5,18,54] [] 0 0 (by decide)),Z1625,Z1625⟩,(R u113 (zl 48 1 [49,50,52,56,32,16] (by decide)) 113),(zb 13 5 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 55 0 (by decide)),Z165,Z165⟩,⟨(R Z1173 u24 24),(R (R (zp true [25,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1981,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z1981,Z1981⟩,(zu 54 0 [52,62,38] (by decide))⟩,⟨⟨Z346,(R (R (zp true [38,47] [16] 1 0 (by decide)) u48 48) u112 112),Z346,Z346⟩,⟨(R Z1355 u92 92),(zp false [3,29] [40] 1 0 (by decide)),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2155,(zp false [18,29,53] [] 0 0 (by decide)),Z2155,Z2155⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u93 Z1518 93),(zp false [53,57] [40] 1 0 (by decide)),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk45.2.1.1.2.2.2,(zp false [24,29,57] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨(R Z930 u86 86),(zp true [14,31,37] [] 0 0 (by decide)),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp false [5,24,30] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,(R u116 bk113.2.1.2.1.2.2 116),(zb 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 31 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z986,(zp true [19,22,62] [] 0 0 (by decide)),Z986,Z986⟩,⟨bk43.1.1.2.2.1.2,(R (R (zp false [6,20,23] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,(R u116 (zu 51 1 [55,59,35] (by decide)) 116)⟩,⟨⟨Z194,(zb 61 2 (by decide)),Z194,Z194⟩,⟨(R Z1280 u29 29),(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2021,(R (R (R (zp false [17,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z2021,Z2021⟩,(zl 54 1 [55,52,50,62,22] (by decide))⟩,⟨⟨Z386,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u48 48) u112 112),Z386,Z386⟩,⟨Z1414,(zp false [17,24] [46] 0 1 (by decide)),Z1414,Z1414⟩,⟨bk43.1.2.2.2.1.1,(zp false [20,29,54] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk107.2.2.2.2.1.2⟩,⟨⟨bk45.1.1.1.1.2.2,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1582,(R (R (zp false [3,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z1582,Z1582⟩,⟨bk45.2.1.2.1.2.1,(zp false [29,33,63] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zu 63 1 [62,59,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 37 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R Z1068 u29 29),(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R u116 Z1877 116),(zp false [9,17,39] [] 0 0 (by decide)),(R u116 Z1877 116),(R u116 Z1877 116)⟩,bk113.2.2.2.1.1⟩,⟨⟨Z277,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z277,Z277⟩,⟨Z1312,(R (R (zp true [35,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1312,Z1312⟩,⟨Z2055,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z2055,Z2055⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨Z472,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z472,Z472⟩,⟨Z1430,(R (R (zp false [23,29] [46] 0 1 (by decide)) u24 24) u88 88),Z1430,Z1430⟩,⟨bk107.2.1.1.2.1.1,(R (R (R (zp false [23,27,63] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R (zl 59 0 [57,63,51,43,27] (by decide)) u52 52)⟩,⟨⟨(R Z772 u80 80),(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1608,(zp false [5,9,63] [] 0 0 (by decide)),Z1608,Z1608⟩,bk113.1.1.1.1.2.2,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 42 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R (R u22 Z1119 22) u24 24),(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨Z1962,(R (R (zp false [9,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z1962,Z1962⟩,(zu 53 1 [55,49,37] (by decide))⟩,⟨⟨Z331,(R (R (zp true [22,47] [16] 1 0 (by decide)) u48 48) u112 112),Z331,Z331⟩,⟨Z1330,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1330,Z1330⟩,⟨Z2091,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2091,Z2091⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z509,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z509,Z509⟩,⟨(R u93 Z1503 93),(zp false [24,63] [46] 0 1 (by decide)),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [23,53,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [14,19,26] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1638,(zp false [5,20,53] [] 0 0 (by decide)),Z1638,Z1638⟩,bk49.1.2.1.1.2.2,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨Z175,(m.conC 9 (by decide)),Z175,Z175⟩,⟨Z1188,(R (zp true [25,38,61] [] 0 0 (by decide)) u126 126),Z1188,Z1188⟩,⟨Z1985,(zp false [9,29,57] [] 0 0 (by decide)),Z1985,Z1985⟩,(zu 54 1 [55,52,38] (by decide))⟩,⟨⟨Z350,(R (R (zp true [47,55] [16] 1 0 (by decide)) u48 48) u112 112),Z350,Z350⟩,⟨Z1360,(R (R (zp false [5,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1360,Z1360⟩,⟨Z2178,(R (R (R (zp false [20,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z2178,Z2178⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨Z565,(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),Z565,Z565⟩,⟨Z1532,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u24 24) u88 88),Z1532,Z1532⟩,⟨bk109.1.2.2.2.1,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨(R Z934 u86 86),(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1731,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z1731,Z1731⟩,bk113.2.1.1.2.1,(zb 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 26 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z960,(R (R (zp true [14,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z960,Z960⟩,⟨Z1768,(zp false [5,29,57] [] 0 0 (by decide)),Z1768,Z1768⟩,(R u116 (zu 51 1 [50,55,35] (by decide)) 116)⟩,⟨⟨Z181,(zb 59 0 (by decide)),Z181,Z181⟩,⟨Z1193,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1193,Z1193⟩,⟨Z1990,(zp false [9,53,57] [] 0 0 (by decide)),Z1990,Z1990⟩,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨(R u16 Z355 16),(R (R (R (zp true [47,61] [32] 0 1 (by decide)) u48 48) u112 112) u126 126),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1383,(zp false [5,63] [46] 0 1 (by decide)),Z1383,Z1383⟩,⟨Z2199,(R (R (zp false [20,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2199,Z2199⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩,⟨⟨Z589,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z589,Z589⟩,⟨(R u22 Z1537 22),(zp false [3,6,29] [] 0 0 (by decide)),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨bk109.2.1.1.1.2,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zu 63 0 [62,61,59] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 33 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z997,(zp true [19,31,59] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1833,(R (R (zp false [6,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z1833,Z1833⟩,(R u116 (zl 51 1 [50,49,55,59,19] (by decide)) 116)⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 6 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u93 Z1287 93),(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2035,(R (R (zp false [17,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2035,Z2035⟩,(m.sepC 55 (by decide))⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (zp true [7,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1419,(zp false [17,57] [46] 0 1 (by decide)),Z1419,Z1419⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1593 u29 29),(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),(R Z1593 u29 29),(R Z1593 u29 29)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [29,54,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(R (R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112) u126 126)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 38 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u22 Z1100 22),(R (R (zp true [22,25,47] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1890,(R (R (zp false [9,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1890,Z1890⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1317,(R (R (zp true [37,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1317,Z1317⟩,⟨Z2065,(zp false [17,29,53] [] 0 0 (by decide)),Z2065,Z2065⟩,(R u116 (zu 55 1 [53,51,63] (by decide)) 116)⟩,⟨⟨Z485,(zp true [11,22,25] [] 0 0 (by decide)),Z485,Z485⟩,⟨Z1436,(R (R (zp false [23,39] [46] 0 1 (by decide)) u24 24) u88 88),Z1436,Z1436⟩,⟨(R u107 Z2241 107),(R (R (zp false [23,29,54] [] 0 0 (by decide)) u24 24) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u116 (zu 59 1 [63,51,43] (by decide)) 116)⟩,⟨⟨(R u16 Z778 16),(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1613 93),(zp false [5,17,29] [] 0 0 (by decide)),(R u93 Z1613 93),(R u93 Z1613 93)⟩,bk113.1.1.2.1.1,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1160,(zp true [25,26,59] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1970,(zp false [9,24,53] [] 0 0 (by decide)),Z1970,Z1970⟩,(R (R (zl 53 1 [52,49,61,37,21] (by decide)) u86 86) u126 126)⟩,⟨⟨Z336,(R (R (zp true [26,47] [32] 0 1 (by decide)) u48 48) u112 112),Z336,Z336⟩,⟨Z1342,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u48 48) u112 112),Z1342,Z1342⟩,⟨(R Z2100 u112 112),(R (R (zp false [18,23,63] [] 0 0 (by decide)) u24 24) u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(zu 57 0 [56,61,41] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u48 48) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u93 Z1509 93),(zp false [29,33] [40] 1 0 (by decide)),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk45.1.2.2.2.1,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [14,25,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (zp false [5,23,33] [] 0 0 (by decide)) u24 24) u88 88),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,bk113.1.2.2.2.2.1,(zb 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 27 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z970,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z970,Z970⟩,⟨Z1774,(zp false [5,53,54] [] 0 0 (by decide)),Z1774,Z1774⟩,(R u116 (zu 51 1 [50,35,19] (by decide)) 116)⟩,⟨⟨Z186,(zb 59 3 (by decide)),Z186,Z186⟩,⟨(R Z1198 u88 88),(R (R (zp true [26,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1994,(zp false [17,18,57] [] 0 0 (by decide)),Z1994,Z1994⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨(R u16 Z362 16),(R (R (zp true [7,11,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1403,(zp false [6,54] [46] 0 1 (by decide)),Z1403,Z1403⟩,⟨Z2203,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z2203,Z2203⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨(R Z613 u80 80),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u126 126),(zp false [3,17,29] [] 0 0 (by decide)),(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126)⟩,⟨bk109.1.2.1.2.1,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 63 0 [62,59,31] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 35 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R (R Z1015 u24 24) u52 52),(R (R (zp true [19,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨Z1859,(zp false [6,29,53] [] 0 0 (by decide)),Z1859,Z1859⟩,(R u116 (zl 51 1 [49,55,59,35,19] (by decide)) 116)⟩,⟨⟨bk65.2.2.1.1.1,(zb 62 4 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u93 Z1299 93),(R (R (zp true [31,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2046,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2046,Z2046⟩,(zu 55 0 [53,63,39] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u48 48) u112 112),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1423,(R (R (zp false [20,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1423,Z1423⟩,⟨bk107.1.2.2.2.1.2,(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R u16 Z685 16),(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1601 93),(zp false [3,39,63] [] 0 0 (by decide)),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [53,54,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 41 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u22 Z1104 22),(R (R (zp true [22,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨bk109.1.1.2.2.1,(zp false [9,20,53] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(zu 53 0 [55,49,61] (by decide))⟩,⟨⟨Z309,(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u48 48) u78 78) u112 112),Z309,Z309⟩,⟨Z1321,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1321,Z1321⟩,⟨Z2078,(zp false [17,39,53] [] 0 0 (by decide)),Z2078,Z2078⟩,(R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88)⟩,⟨⟨Z499,(zp true [11,25,26] [] 0 0 (by decide)),Z499,Z499⟩,⟨(R u93 Z1495 93),(R (R (zp false [23,54] [46] 0 1 (by decide)) u24 24) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [23,30,57] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [13,41,61] [] 0 0 (by decide)) u78 78) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1617,(zp false [5,17,63] [] 0 0 (by decide)),Z1617,Z1617⟩,bk113.1.2.1.1.2.2,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 48 4 (by decide)),Z161,Z161⟩,⟨Z1166,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1166,Z1166⟩,⟨Z1976,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z1976,Z1976⟩,(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨Z343,(zp true [31,55] [32] 0 1 (by decide)),Z343,Z343⟩,⟨Z1352,(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),Z1352,Z1352⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [11,38,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u93 Z1515 93),(zp false [30,54] [46] 0 1 (by decide)),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨Z907,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z907,Z907⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (zp false [5,23,57] [] 0 0 (by decide)) u24 24) u88 88),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,bk113.1.2.2.2.2.2,(zb 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 5 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z983,(zp true [19,22,38] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1782,(zp false [6,17,53] [] 0 0 (by decide)),Z1782,Z1782⟩,(R u116 (zu 51 1 [49,59,35] (by decide)) 116)⟩,⟨⟨Z191,(zb 61 0 (by decide)),Z191,Z191⟩,⟨(R Z1276 u29 29),(R (R (zp true [26,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2017,(zp false [17,20,53] [] 0 0 (by decide)),Z2017,Z2017⟩,(zu 54 1 [50,38,22] (by decide))⟩,⟨⟨(R u16 Z371 16),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1409 u92 92),(zp false [9,57] [40] 1 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1579,(R (R (zp false [3,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z1579,Z1579⟩,⟨bk45.2.1.2.2.1,(zp false [29,30,53] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zu 63 0 [61,55,31] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 36 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u116 Z1031 116),(R (R (zp true [19,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1869 116),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R u116 Z1869 116),(R u116 Z1869 116)⟩,bk113.2.2.1.1.2.2⟩,⟨⟨(R u22 Z263 22),(zp true [7,31] [32] 0 1 (by decide)),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1309,(R (zp true [31,55,61] [] 0 0 (by decide)) u126 126),Z1309,Z1309⟩,⟨Z2050,(zp false [17,24,57] [] 0 0 (by decide)),Z2050,Z2050⟩,(R (R (zl 55 0 [54,51,63,39,23] (by decide)) u24 24) u52 52)⟩,⟨⟨Z455,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z455,Z455⟩,⟨Z1427,(R (R (R (zp false [23,27] [40] 1 0 (by decide)) u24 24) u88 88) u92 92),Z1427,Z1427⟩,⟨bk107.1.2.2.1.2.2,(R (R (R (zp false [23,27,53] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨(R u16 Z732 16),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1605,(zp false [5,9,53] [] 0 0 (by decide)),Z1605,Z1605⟩,bk113.1.1.1.2.1,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 41 5 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u22 Z1114 22),(R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨bk109.1.2.1.1.1,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,(R u22 (zu 53 0 [55,37,21] (by decide)) 22)⟩,⟨⟨Z328,(zp true [19,31] [32] 0 1 (by decide)),Z328,Z328⟩,⟨Z1325,(R (R (R (zp true [38,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1325,Z1325⟩,⟨Z2085,(R (R (zp false [18,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2085,Z2085⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R Z506 u78 78),(zp true [11,26,31] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1499 93),(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [23,39,54] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨(R u16 Z791 16),(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u16 Z1628 16),(R (R (zp false [5,20,23] [] 0 0 (by decide)) u24 24) u88 88),(R u16 Z1628 16),(R u16 Z1628 16)⟩,bk49.1.2.2.1.2.2,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 55 1 (by decide)),Z172,Z172⟩,⟨Z1185,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1185,Z1185⟩,⟨Z1982,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),Z1982,Z1982⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨Z347,(R (R (zp true [38,47] [32] 0 1 (by decide)) u48 48) u112 112),Z347,Z347⟩,⟨(R Z1356 u92 92),(zp false [5,9] [40] 1 0 (by decide)),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2175,(zp false [18,29,54] [] 0 0 (by decide)),Z2175,Z2175⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1519,(zp false [54,63] [46] 0 1 (by decide)),Z1519,Z1519⟩,⟨(R u45 Z2312 45),(zp false [24,29,63] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨(R Z931 u86 86),(zp true [14,31,41] [] 0 0 (by decide)),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [5,24,53] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,(R u116 bk113.2.1.2.2.1 116),(zb 22 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 31 3 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z988,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z988,Z988⟩,⟨bk107.1.1.2.1.2.2,(R (R (R (zp false [6,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,(R u116 (zu 51 1 [55,59,19] (by decide)) 116)⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 61 3 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u93 Z1281 93),(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2022,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2022,Z2022⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨Z392,(R (R (zp true [7,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z392,Z392⟩,⟨Z1415,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1415,Z1415⟩,⟨bk43.1.2.2.1.2.1,(zp false [20,29,63] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,bk107.2.2.2.1.2.2⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1589,(R (R (zp false [3,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z1589,Z1589⟩,⟨bk45.2.1.2.1.1,(zp false [29,39,53] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zu 63 1 [62,55,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 37 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u93 Z1082 93),(R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u116 Z1879 116),(zp false [9,17,53] [] 0 0 (by decide)),(R u116 Z1879 116),(R u116 Z1879 116)⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z286,(zp true [11,31] [32] 0 1 (by decide)),Z286,Z286⟩,⟨Z1313,(R (R (zp true [35,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1313,Z1313⟩,⟨Z2056,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z2056,Z2056⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨Z475,(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z475,Z475⟩,⟨Z1431,(R (R (zp false [23,30] [40] 1 0 (by decide)) u24 24) u88 88),Z1431,Z1431⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R u116 (zu 59 1 [58,57,51] (by decide)) 116)⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [13,31,61] [] 0 0 (by decide)) u78 78) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1609 93),(zp false [5,17,18] [] 0 0 (by decide)),(R u93 Z1609 93),(R u93 Z1609 93)⟩,bk113.1.1.1.1.2.1,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 42 3 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u22 Z1120 22),(zp true [22,55,62] [] 0 0 (by decide)),(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨Z1964,(R (R (zp false [9,23,63] [] 0 0 (by decide)) u24 24) u88 88),Z1964,Z1964⟩,(R (zl 53 1 [52,55,49,61,37] (by decide)) u126 126)⟩,⟨⟨Z332,(R (R (zp true [22,47] [32] 0 1 (by decide)) u48 48) u112 112),Z332,Z332⟩,⟨Z1333,(R (R (R (zp true [41,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1333,Z1333⟩,⟨Z2094,(R (R (zp false [18,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2094,Z2094⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R Z510 u78 78),(zp true [11,31,41] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1504 93),(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zl 61 0 [60,63,57,53,29] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [14,19,31] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u16 Z1641 16),(R (R (zp false [5,23,24] [] 0 0 (by decide)) u24 24) u88 88),(R u16 Z1641 16),(R u16 Z1641 16)⟩,(R u116 bk113.1.2.2.1.1 116),(zb 14 4 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 55 4 (by decide)),Z176,Z176⟩,⟨Z1189,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1189,Z1189⟩,⟨Z1986,(zp false [9,29,63] [] 0 0 (by decide)),Z1986,Z1986⟩,(zu 54 1 [55,52,22] (by decide))⟩,⟨⟨Z351,(R (R (zp true [47,55] [32] 0 1 (by decide)) u48 48) u112 112),Z351,Z351⟩,⟨Z1361,(zp false [5,29] [40] 1 0 (by decide)),Z1361,Z1361⟩,⟨Z2180,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2180,Z2180⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨(R u16 Z576 16),(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u22 Z1533 22),(zp false [3,5,29] [] 0 0 (by decide)),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨bk109.2.1.1.1.1,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨Z936,(zp true [14,31,62] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1742,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z1742,Z1742⟩,bk113.2.1.1.1.2.2,(zb 24 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 26 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z967,(zp true [14,41,59] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1770,(zp false [5,29,63] [] 0 0 (by decide)),Z1770,Z1770⟩,(R u116 (zu 51 1 [50,55,19] (by decide)) 116)⟩,⟨⟨Z182,(zb 59 1 (by decide)),Z182,Z182⟩,⟨(R Z1195 u88 88),(R (R (zp true [26,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1991,(zp false [9,57,63] [] 0 0 (by decide)),Z1991,Z1991⟩,(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨Z357,(R (R (zp true [47,62] [16] 0 0 (by decide)) u48 48) u112 112),Z357,Z357⟩,⟨Z1385,(R (R (zp false [6,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1385,Z1385⟩,⟨Z2200,(R (R (zp false [20,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z2200,Z2200⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩,⟨⟨Z593,(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z593,Z593⟩,⟨Z1538,(zp false [3,9,29] [] 0 0 (by decide)),Z1538,Z1538⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zu 63 0 [62,61,55] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 33 3 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1003,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z1003,Z1003⟩,⟨Z1837,(R (R (zp false [6,23,63] [] 0 0 (by decide)) u24 24) u88 88),Z1837,Z1837⟩,(R u116 (zl 51 1 [50,49,55,35,19] (by decide)) 116)⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 62 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1290,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1290,Z1290⟩,⟨Z2038,(R (R (zp false [17,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z2038,Z2038⟩,(zu 55 0 [54,53,63] (by decide))⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [7,37,59] [] 0 0 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1420,(zp false [17,63] [46] 0 1 (by decide)),Z1420,Z1420⟩,⟨(R u43 Z2225 43),(R (R (zp false [23,24,53] [] 0 0 (by decide)) u24 24) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R u16 Z672 16),(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R Z1594 u29 29),(zp false [3,29,33] [] 0 0 (by decide)),(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [29,57,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 38 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u22 Z1101 22),(R (R (zp true [22,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨bk45.1.1.2.2.1,(R (R (zp false [9,20,23] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(m.sepC 53 (by decide))⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (R (zp true [13,47] [16] 0 0 (by decide)) u48 48) u78 78) u112 112),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1318,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1318,Z1318⟩,⟨Z2068,(zp false [17,29,57] [] 0 0 (by decide)),Z2068,Z2068⟩,(R u116 (zu 55 1 [53,51,39] (by decide)) 116)⟩,⟨⟨Z488,(zp true [11,22,26] [] 0 0 (by decide)),Z488,Z488⟩,⟨Z1437,(R (R (zp false [23,53] [40] 1 0 (by decide)) u24 24) u88 88),Z1437,Z1437⟩,⟨Z2242,(R (R (zp false [23,29,57] [] 0 0 (by decide)) u24 24) u88 88),Z2242,Z2242⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩,⟨⟨(R u16 Z779 16),(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1614 93),(zp false [5,17,30] [] 0 0 (by decide)),(R u93 Z1614 93),(R u93 Z1614 93)⟩,bk113.1.2.1.1.1,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨Z139,(m.conC 10 (by decide)),Z139,Z139⟩,⟨Z1161,(R (zp true [25,26,61] [] 0 0 (by decide)) u126 126),Z1161,Z1161⟩,⟨Z1972,(zp false [9,24,57] [] 0 0 (by decide)),Z1972,Z1972⟩,(R (R (zl 53 1 [55,49,61,37,21] (by decide)) u86 86) u126 126)⟩,⟨⟨Z340,(R (R (zp true [31,47] [16] 0 0 (by decide)) u48 48) u112 112),Z340,Z340⟩,⟨Z1343,(R (R (R (zp true [47,59,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1343,Z1343⟩,⟨(R Z2101 u112 112),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u93 Z1510 93),(zp false [29,53] [40] 1 0 (by decide)),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk45.2.1.1.1.1,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [14,25,59] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R Z1673 u88 88) u92 92),(R (R (zp false [5,23,39] [] 0 0 (by decide)) u24 24) u88 88),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,bk113.1.2.2.2.1,(zb 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 27 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z971,(R (R (R (zp true [14,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z971,Z971⟩,⟨Z1775,(zp false [5,53,63] [] 0 0 (by decide)),Z1775,Z1775⟩,(R u116 (zu 51 1 [49,55,59] (by decide)) 116)⟩,⟨⟨Z187,(zb 59 4 (by decide)),Z187,Z187⟩,⟨(R Z1199 u88 88),(R (R (zp true [26,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1995,(R (R (zp false [17,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z1995,Z1995⟩,(zu 54 1 [52,38,22] (by decide))⟩,⟨⟨(R u16 Z364 16),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1404,(R (R (zp false [9,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1404,Z1404⟩,⟨Z2204,(zp false [20,24,57] [] 0 0 (by decide)),Z2204,Z2204⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1572,(zp false [3,17,33] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.1.2.1.1.2,(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zu 63 0 [62,55,31] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 35 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1018,(R (R (zp true [19,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1018,Z1018⟩,⟨(R Z1862 u52 52),(zp false [9,17,20] [] 0 0 (by decide)),(R Z1862 u52 52),(R Z1862 u52 52)⟩,(m.sepC 52 (by decide))⟩,⟨⟨Z244,(zb 62 5 (by decide)),Z244,Z244⟩,⟨Z1304,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1304,Z1304⟩,⟨Z2047,(zp false [17,24,29] [] 0 0 (by decide)),Z2047,Z2047⟩,(R (zl 55 0 [54,53,51,63,39] (by decide)) u52 52)⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [7,47,59] [] 0 0 (by decide)) u48 48) u112 112),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1424,(R (R (zp false [20,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1424,Z1424⟩,⟨bk107.2.1.1.1.1,(R (R (R (zp false [23,27,30] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 59 0 [57,63,27] (by decide))⟩,⟨⟨Z688,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z688,Z688⟩,⟨(R u93 Z1602 93),(R (R (zp false [5,6,23] [] 0 0 (by decide)) u24 24) u88 88),(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u109 bk107.2.2.1.1.2.1 109),(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 41 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u22 Z1105 22),(R (R (zp true [22,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨bk109.1.1.2.1.2,(zp false [9,20,57] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(R u22 (zu 53 0 [55,49,21] (by decide)) 22)⟩,⟨⟨Z310,(R (R (zp true [14,47] [16] 0 0 (by decide)) u48 48) u112 112),Z310,Z310⟩,⟨Z1322,(R (R (zp true [38,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1322,Z1322⟩,⟨Z2079,(zp false [17,53,57] [] 0 0 (by decide)),Z2079,Z2079⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z500,(zp true [11,25,31] [] 0 0 (by decide)),Z500,Z500⟩,⟨(R u93 Z1496 93),(R (R (zp false [23,57] [40] 1 0 (by decide)) u24 24) u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [23,33,53] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R u109 (R u93 (zu 60 1 [62,44,28] (by decide)) 93) 109)⟩,⟨⟨(R u16 Z785 16),(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1618,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1618,Z1618⟩,bk113.1.2.1.1.2.1,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨Z162,(m.conC 3 (by decide)),Z162,Z162⟩,⟨Z1167,(zp true [25,31,59] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1979,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z1979,Z1979⟩,(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨Z344,(R (R (zp true [35,47] [32] 0 1 (by decide)) u48 48) u112 112),Z344,Z344⟩,⟨Z1353,(R (R (zp false [3,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1353,Z1353⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 57 0 [61,49,41] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u93 Z1516 93),(zp false [33,53] [40] 1 0 (by decide)),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨Z923,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z923,Z923⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (zp false [5,23,63] [] 0 0 (by decide)) u24 24) u88 88),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,bk113.1.2.1.2.1,(zb 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 31 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z984,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u48 48) u112 112),Z984,Z984⟩,⟨Z1784,(R (R (zp false [6,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1784,Z1784⟩,(R u116 (zu 51 1 [49,59,19] (by decide)) 116)⟩,⟨⟨Z192,(zb 61 1 (by decide)),Z192,Z192⟩,⟨Z1278,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1278,Z1278⟩,⟨Z2018,(zp false [17,20,63] [] 0 0 (by decide)),Z2018,Z2018⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z380,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u48 48) u112 112),Z380,Z380⟩,⟨(R Z1410 u92 92),(R (R (zp false [17,23] [40] 1 0 (by decide)) u24 24) u88 88),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.1.2.2.2.1.2,(zp false [20,29,30] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z618,(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),Z618,Z618⟩,⟨Z1580,(R (R (R (zp false [3,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z1580,Z1580⟩,⟨bk45.2.1.2.2.2.1,(zp false [29,30,54] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zu 63 0 [59,55,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 37 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (zp true [19,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u116 Z1873 116),(zp false [9,17,29] [] 0 0 (by decide)),(R u116 Z1873 116),(R u116 Z1873 116)⟩,bk113.2.2.1.1.2.1⟩,⟨⟨(R u22 Z267 22),(R (R (zp true [7,47] [16] 1 0 (by decide)) u48 48) u112 112),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1310,(R (zp true [31,59,61] [] 0 0 (by decide)) u126 126),Z1310,Z1310⟩,⟨Z2052,(zp false [17,24,63] [] 0 0 (by decide)),Z2052,Z2052⟩,(R (R (zl 55 0 [53,51,63,39,23] (by decide)) u24 24) u52 52)⟩,⟨⟨Z459,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z459,Z459⟩,⟨Z1428,(R (R (R (zp false [23,27] [46] 0 1 (by decide)) u24 24) u88 88) u92 92),Z1428,Z1428⟩,⟨bk107.1.2.2.1.1,(R (R (R (zp false [23,27,54] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u52 52)⟩,⟨⟨Z750,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z750,Z750⟩,⟨Z1606,(zp false [5,9,54] [] 0 0 (by decide)),Z1606,Z1606⟩,bk113.1.1.1.2.2.1,(zb 3 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 42 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u22 Z1115 22),(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1939,(R (R (zp false [9,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z1939,Z1939⟩,(R u22 (zu 53 0 [61,37,21] (by decide)) 22)⟩,⟨⟨Z329,(R (R (zp true [19,47] [16] 1 0 (by decide)) u48 48) u112 112),Z329,Z329⟩,⟨Z1326,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1326,Z1326⟩,⟨Z2087,(zp false [18,20,29] [] 0 0 (by decide)),Z2087,Z2087⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [11,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1500 93),(zp false [24,53] [46] 0 1 (by decide)),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨bk107.2.1.2.2.1.1,(R (R (zp false [23,39,63] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [13,55,61] [] 0 0 (by decide)) u78 78) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u16 Z1631 16),(zp false [5,20,29] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,bk49.1.2.2.1.2.1,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨Z173,(zb 55 2 (by decide)),Z173,Z173⟩,⟨Z1186,(R (zp true [25,37,61] [] 0 0 (by decide)) u126 126),Z1186,Z1186⟩,⟨Z1983,(zp false [9,29,30] [] 0 0 (by decide)),Z1983,Z1983⟩,(zl 54 0 [55,52,50,62,22] (by decide))⟩,⟨⟨Z348,(R (R (zp true [41,47] [16] 1 0 (by decide)) u48 48) u112 112),Z348,Z348⟩,⟨Z1358,(zp false [5,17] [46] 0 1 (by decide)),Z1358,Z1358⟩,⟨Z2176,(zp false [18,54,63] [] 0 0 (by decide)),Z2176,Z2176⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (R (zp true [11,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u22 Z1530 22),(zp false [3,5,17] [] 0 0 (by decide)),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨bk109.1.2.2.2.2.2,(zp false [24,53,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨(R Z932 u86 86),(R (R (zp true [14,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [5,24,63] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,(R u116 bk113.2.1.2.1.2.1 116),(zb 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 31 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z989,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z989,Z989⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(R u116 (zu 51 1 [55,35,19] (by decide)) 116)⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 61 4 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1283,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1283,Z1283⟩,⟨Z2025,(R (R (zp false [17,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2025,Z2025⟩,(zl 54 1 [55,52,62,38,22] (by decide))⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (zp true [7,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1416,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1416,Z1416⟩,⟨bk43.1.2.2.1.2.2,(zp false [20,30,53] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,bk107.2.2.2.1.2.1⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1590,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u24 24) u88 88),Z1590,Z1590⟩,⟨bk45.2.2.1.2.1,(zp false [29,39,63] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(zu 63 1 [59,55,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 37 4 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u93 Z1083 93),(zp true [19,55,62] [] 0 0 (by decide)),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u116 Z1880 116),(zp false [9,17,54] [] 0 0 (by decide)),(R u116 Z1880 116),(R u116 Z1880 116)⟩,bk113.2.2.1.2.2.1⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (zp true [11,47] [16] 1 0 (by decide)) u48 48) u112 112),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1314,(R (R (zp true [35,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1314,Z1314⟩,⟨Z2059,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z2059,Z2059⟩,(R u116 (zu 55 1 [54,51,63] (by decide)) 116)⟩,⟨⟨Z478,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u78 78) u126 126),Z478,Z478⟩,⟨Z1432,(R (R (zp false [23,30] [46] 0 1 (by decide)) u24 24) u88 88),Z1432,Z1432⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u116 (zu 59 1 [58,63,51] (by decide)) 116)⟩,⟨⟨(R Z774 u80 80),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1610 93),(zp false [5,17,20] [] 0 0 (by decide)),(R u93 Z1610 93),(R u93 Z1610 93)⟩,bk113.1.1.2.1.2.2,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 42 4 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R (R u22 Z1121 22) u24 24),(zp true [25,26,31] [] 0 0 (by decide)),(R (R u22 Z1121 22) u24 24),(R (R u22 Z1121 22) u24 24)⟩,⟨Z1965,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z1965,Z1965⟩,(R (R (zl 53 1 [52,55,49,61,21] (by decide)) u86 86) u126 126)⟩,⟨⟨Z333,(R (R (zp true [25,47] [16] 1 0 (by decide)) u48 48) u112 112),Z333,Z333⟩,⟨Z1338,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1338,Z1338⟩,⟨(R Z2096 u112 112),(R (R (zp false [18,23,39] [] 0 0 (by decide)) u24 24) u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1505 93),(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨bk107.2.2.1.1.1,(R (R (zp false [23,54,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [14,19,47] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u16 Z1644 16),(R (R (R (zp false [5,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),(R u16 Z1644 16),(R u16 Z1644 16)⟩,(R u116 bk113.1.2.2.1.2.1 116),(zb 14 5 (by decide))⟩⟩,⟨⟨⟨Z178,(zb 57 3 (by decide)),Z178,Z178⟩,⟨Z1190,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1190,Z1190⟩,⟨Z1987,(zp false [9,30,57] [] 0 0 (by decide)),Z1987,Z1987⟩,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨Z352,(R (R (zp true [47,59] [16] 1 0 (by decide)) u48 48) u112 112),Z352,Z352⟩,⟨Z1362,(zp false [5,33] [40] 1 0 (by decide)),Z1362,Z1362⟩,⟨Z2195,(R (R (zp false [20,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2195,Z2195⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨(R u16 Z577 16),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u22 Z1534 22),(zp false [3,5,33] [] 0 0 (by decide)),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨bk109.1.2.2.1.2,(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨Z941,(R (R (zp true [14,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z941,Z941⟩,⟨Z1754,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z1754,Z1754⟩,bk113.2.1.1.2.2.2,(zb 25 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
