import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s37689 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 140748226986004) (lf 57349)) (node (lf 10847144912192639614982) (lf 86863432089616) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197744801) (lf 1080963973643681832) (lf 141300197744801) (lf 141300197744801)) (node (lf 794719) (lf 140752454991910) (lf 794719) (lf 794719))) (node (node (lf 109960357789828) (lf 3260741) (lf 828760198708920370) (lf 109960357789828)) (node (lf 12819193999) (lf 1008919572671741968) (lf 12819193999) (lf 12819193999)) (node (lf 8560262138234951729288) (lf 7600923349557583544374) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 6272523563778688778248) (lf 16443547813) (lf 16443547813))) (node (node (lf 15944596496389) (lf 3473785) (lf 6789203550022498926628) (lf 15944596496389)) (node (lf 101716973740181) (lf 1144001175226662940) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750412305) (lf 123158724870216) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203907735759) (lf 9002947931467330224136) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7969822186296669536392) (lf 131954482479144) (lf 7674674293757002055728) (lf 7969822186296669536392)) (node (lf 138001528610995) (lf 864777994169024542) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728711) (lf 1004393985898496014) (lf 1728711) (lf 1728711)) (node (lf 2023543) (lf 6789194529629104635916) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7158066364012550996100) (lf 3375385) (lf 7674674278363839266836) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 1144001175226662928) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 927851479636181032) (lf 1613893) (lf 1613893)) (node (lf 141302345474209) (lf 1098994318964588586) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1155085) (lf 3457359) (lf 1044939577892864062) (lf 1155085)) (node (lf 7583834161) (lf 918817891967795224) (lf 7583834161) (lf 7583834161)) (node (lf 44535388872717) (lf 131953610063926) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 792721504474628104) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 810731505810817156) (lf 107214463729680) (lf 1153035864822644772) (lf 810731505810817156)) (node (lf 34638441930803) (lf 900818886352863260) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178595533) (lf 123159127523406) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722695761) (lf 720657313635139596) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302559) (lf 12214255651) (lf 9003056039848619868208) (lf 1302559)) (node (lf 483357) (lf 8264961087021922041886) (lf 483357) (lf 483357)) (node (lf 794713) (lf 116009483894820) (lf 794713) (lf 794713)) (node (lf 1693417238545760312) (lf 8707718963693170966540) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 13221601413) (lf 3178789) (lf 936838893184614436) (lf 13221601413)) (node (lf 401451) (lf 864791188308672528) (lf 401451) (lf 401451)) (node (lf 8412670170696942895236) (lf 15033172008) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 1062965522482430002) (lf 1990885) (lf 1990885))) (node (node (lf 43432789811215) (lf 3375457) (lf 140753058922600) (lf 43432789811215)) (node (lf 133602945179827) (lf 1143997876691861528) (lf 133602945179827) (lf 133602945179827)) (node (lf 121509793800333) (lf 123157785346106) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 8781388844198808289288) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671546515) (lf 1080971123154092056) (lf 8560118003799113007142) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 927843783054671900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728707) (lf 1004396184519131144) (lf 1728707) (lf 1728707)) (node (lf 132507057856721) (lf 1071944681640542220) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 106113677910169) (lf 927851487487967304) (lf 8707800052675719594040) (lf 106113677910169)) (node (lf 11732696719620923932726) (lf 9371810767442782191646) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 680011) (lf 129756533358700) (lf 680011) (lf 680011)) (node (lf 14093884494345342271550) (lf 738678309348737038) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13356032135) (lf 3277107) (lf 855777398426681386) (lf 13356032135)) (node (lf 892965) (lf 927847081589604368) (lf 892965) (lf 892965)) (node (lf 57729259970569) (lf 8265069185507607035956) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 1044949469739245648) (lf 7852597349) (lf 7852597349))) (node (node (lf 44533509398541) (lf 3285391) (lf 6789167521225479897124) (lf 44533509398541)) (node (lf 64325255864371) (lf 8265042148516679974936) (lf 64325255864371) (lf 64325255864371)) (node (lf 131405532717199) (lf 8265096213702441074752) (lf 131405532717199) (lf 131405532717199)) (node (lf 131957302051044) (lf 7674638242969750470664) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 88520954929289) (lf 116561319460892) (lf 9002803834970951778346) (lf 88520954929289)) (node (lf 3825541145) (lf 1008918473160097820) (lf 3825541145) (lf 3825541145)) (node (lf 9003002017000365523092) (lf 950350790235832332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846332147) (lf 6789149493632830849036) (lf 16846332147) (lf 16846332147))) (node (node (lf 1400995) (lf 1144037463741677664) (lf 1153051260938453072) (lf 1400995)) (node (lf 140200551866527) (lf 819754091852234792) (lf 140200551866527) (lf 140200551866527)) (node (lf 1728667) (lf 1004417077119418404) (lf 1728667) (lf 1728667)) (node (lf 141304291786976) (lf 8707691943194918322190) (lf 141304291786976) (lf 141304291786976))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 6789140490831622602772) (lf 1106053)) (node (lf 1035927981061849222) (lf 102258473926672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 141300197630113) (lf 900822184887795752) (lf 141300197630113) (lf 141300197630113)) (node (lf 1843423) (lf 950360687853895722) (lf 1843423) (lf 1843423))) (node (node (lf 1006739467) (lf 3408201) (lf 1062947379332612146) (lf 1006739467)) (node (lf 16040583311) (lf 1080987063388209168) (lf 16040583311) (lf 16040583311)) (node (lf 5302231115) (lf 105565330604086) (lf 5302231115) (lf 5302231115)) (node (lf 7047274567) (lf 8559919828922833928200) (lf 7047274567) (lf 7047274567))) (node (node (lf 46731190509573) (lf 3219847) (lf 8707691955289546227748) (lf 46731190509573)) (node (lf 134702322573461) (lf 105557411561500) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535388905489) (lf 8855365009061525962828) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943823) (lf 1153051256106614792) (lf 16040943823) (lf 16040943823))) (node (node (lf 2080612379) (lf 1597480) (lf 1153022671488221232) (lf 2080612379)) (node (lf 138001260109995) (lf 1008893184392364062) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023647) (lf 1004407180038225934) (lf 2023647) (lf 2023647)) (node (lf 17114783987) (lf 8560081960708442816524) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630585349) (lf 3490073) (lf 8781587009179482718228) (lf 4630585349)) (node (lf 57727112224777) (lf 105557411561488) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115943859833552900) (lf 13422362664) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345375905) (lf 1004407182319927344) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 5167521805) (lf 3293521) (lf 140750240350270) (lf 5167521805)) (node (lf 62125695639569) (lf 6862900447727854010392) (lf 62125695639569) (lf 62125695639569)) (node (lf 100344827939109294114947084) (lf 8265006138411358617658) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129453998121) (lf 1062937482117349384) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 954862087049461892) (lf 112163272884240) (lf 9003074047650059616292) (lf 954862087049461892)) (node (lf 93696104730989123407855638) (lf 12080021532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556937) (lf 123159530176596) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510795824) (lf 8707529812508821061644) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10551960982613777399822) (lf 864793393975787578) (lf 1153051258790969392) (lf 10551960982613777399822)) (node (lf 434205) (lf 7084387480700872769566) (lf 434205) (lf 434205)) (node (lf 729113) (lf 116009886548010) (lf 729113) (lf 729113)) (node (lf 8523833403) (lf 9002893890470824935436) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 7231862348606289805445) (lf 3162407) (lf 1098968479770247204) (lf 7231862348606289805445)) (node (lf 2885984269) (lf 12214255632) (lf 2885984269) (lf 2885984269)) (node (lf 6912811079) (lf 6863008549512073887796) (lf 6912811079) (lf 6912811079)) (node (lf 1990887) (lf 1071979319209607224) (lf 1990887) (lf 1990887))) (node (node (lf 10671480967) (lf 3490145) (lf 140753461575790) (lf 10671480967)) (node (lf 102816619585683) (lf 7379508360984463310872) (lf 102816619585683) (lf 102816619585683)) (node (lf 8117504253868195217548) (lf 139650460008506) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 7674593206973476683784) (lf 15906726091) (lf 15906726091))) (node (node (lf 12282159239) (lf 1144021517937393688) (lf 8707800042780114944038) (lf 12282159239)) (node (lf 35737953558553) (lf 12482723868) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327135043605) (lf 855758701561626632) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057660081) (lf 6272631652368769122316) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 105563922088088) (lf 1144024269602144328) (lf 1153051259327840312) (lf 105563922088088)) (node (lf 140200686117051) (lf 112160789856286) (lf 140200686117051) (lf 140200686117051)) (node (lf 614427) (lf 134154579869812) (lf 614427) (lf 614427)) (node (lf 141304358985919) (lf 1044923084010487822) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 22541666230281) (lf 3211583) (lf 1062942981286101034) (lf 22541666230281)) (node (lf 12819243179) (lf 1144019866924613648) (lf 12819243179) (lf 12819243179)) (node (lf 99135754527523827993837576) (lf 123157382692916) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315693605) (lf 140753059340392) (lf 7315693605) (lf 7315693605))) (node (node (lf 10035389090457605750796) (lf 3457393) (lf 8707628904894762926116) (lf 10035389090457605750796)) (node (lf 29140480991253) (lf 7822347312344609701912) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125297806) (lf 131954281152576) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131957302001868) (lf 1153018270757289992) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 101715631349909) (lf 1597468) (lf 8707691958588081111082) (lf 101715631349909)) (node (lf 106115288703129) (lf 1008919572671741980) (lf 106115288703129) (lf 106115288703129)) (node (lf 680007) (lf 950357387305697292) (lf 680007) (lf 680007)) (node (lf 2007157) (lf 6494019602851450667020) (lf 2007157) (lf 2007157))) (node (node (lf 88255274414891845003001860) (lf 17046683715) (lf 1153051262549065832) (lf 88255274414891845003001860)) (node (lf 17114325151) (lf 918833285130780712) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956932425629850) (lf 1071979317867429924) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1157564758318907584) (lf 1153051256509267982) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1597573) (lf 3375377) (lf 1153014973027663892) (lf 1597573)) (node (lf 57727112241189) (lf 113254932381712) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231053472) (lf 900825483422728232) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1843297) (lf 950367284923760682) (lf 1843297) (lf 1843297))) (node (node (lf 11476770955) (lf 3391821) (lf 855785095008075832) (lf 11476770955)) (node (lf 1071961176731369614) (lf 17046683664) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 13893214411) (lf 8265069186607118663734) (lf 13893214411) (lf 13893214411)) (node (lf 16040927463) (lf 6493893499862860808200) (lf 16040927463) (lf 16040927463))) (node (node (lf 83418980840616371656237060) (lf 3408255) (lf 8707718976887310499876) (lf 83418980840616371656237060)) (node (lf 134702322458773) (lf 116553870016540) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192777) (lf 123158993305676) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017742) (lf 6272532573176966791180) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671579283) (lf 1008913530995081268) (lf 8707746005082144538672) (lf 10671579283)) (node (lf 1126004372998013082) (lf 6715425577628246376478) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2023575) (lf 1071979316391034894) (lf 2023575) (lf 2023575)) (node (lf 16577781943) (lf 1153018271025725452) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630683653) (lf 3440925) (lf 1153052356423565332) (lf 4630683653)) (node (lf 57728185999369) (lf 116553870016528) (lf 57728185999369) (lf 57728185999369)) (node (lf 125908377215173) (lf 13690830888) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397716005126304) (lf 1004417077924724784) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 112159649513604) (lf 3473749) (lf 1044949473497514064) (lf 112159649513604)) (node (lf 1466419) (lf 810731499300388888) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 109963645616186) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388489) (lf 6125057697579801018376) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3691192343) (lf 139651063988240) (lf 1153014974235623462) (lf 3691192343)) (node (lf 101717107957927) (lf 900819985864507420) (lf 101717107957927) (lf 101717107957927)) (node (lf 8855446076609906966728) (lf 139654083887216) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419363565) (lf 765699906978791436) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 88521357582479) (lf 900827140743299136) (lf 8707718984583891894322) (lf 88521357582479)) (node (lf 69823350956091) (lf 8855274911780210950174) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272265) (lf 122607895838776) (lf 15101272265) (lf 15101272265)) (node (lf 16846315707) (lf 1153035863212032012) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9597689991) (lf 3326247) (lf 936839992696242214) (lf 9597689991)) (node (lf 7315218445) (lf 918836583665713168) (lf 7315218445) (lf 7315218445)) (node (lf 13490512007) (lf 100067638165556) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 1044957721847988286) (lf 1925315) (lf 1925315))) (node (node (lf 9346855575561) (lf 3228003) (lf 6789149506826970382372) (lf 9346855575561)) (node (lf 8929061901273753084066) (lf 7822239225953552613400) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8707854109071898083468) (lf 8855337980866691924032) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943787) (lf 6494019600652427411464) (lf 16040943787) (lf 16040943787))) (node (node (lf 31337759285257) (lf 100066497314844) (lf 6567833617236861780010) (lf 31337759285257)) (node (lf 3825655833) (lf 1008911876090232860) (lf 3825655833) (lf 3825655833)) (node (lf 102762974708232082422267924) (lf 1044957718224109576) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419117745) (lf 7674584201973245181964) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1008911880453079192) (lf 1008919579315667022) (lf 1153051259730493502) (lf 1008911880453079192)) (node (lf 12953575583) (lf 8855392005370522796062) (lf 12953575583) (lf 12953575583)) (node (lf 1810643) (lf 1004393987374891044) (lf 1810643) (lf 1810643)) (node (lf 9445881521099733975230) (lf 6493992582353198022670) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 79790579942186610048679940) (lf 3408193) (lf 855780696961564720) (lf 79790579942186610048679940)) (node (lf 11879637135) (lf 1008916274136809488) (lf 11879637135) (lf 11879637135)) (node (lf 128107132035271) (lf 7084387493895012302902) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906709733) (lf 140753327775852) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403094675) (lf 3195253) (lf 7010555471708161441828) (lf 10403094675)) (node (lf 3825639445) (lf 116558433779736) (lf 3825639445) (lf 3825639445)) (node (lf 44535523156041) (lf 8265060189303468556360) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438291535) (lf 8707691939896383438856) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 119309428007061) (lf 13087522846) (lf 8707800044979138199594) (lf 119309428007061)) (node (lf 105565532897432) (lf 14227767324) (lf 105565532897432) (lf 105565532897432)) (node (lf 581655) (lf 950373879980359692) (lf 581655) (lf 581655)) (node (lf 13724904574675183108148) (lf 7231889365801174908940) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 125355399856260) (lf 83565568262160) (lf 1153055660864077932) (lf 125355399856260)) (node (lf 4362592305) (lf 12080021544) (lf 4362592305) (lf 4362592305)) (node (lf 6510321693) (lf 1004396186532397094) (lf 6510321693) (lf 6510321693)) (node (lf 3227907) (lf 792721505279934484) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204363) (lf 3522833) (lf 1153018271562596372) (lf 1204363)) (node (lf 31338833174537) (lf 86864103194640) (lf 31338833174537) (lf 31338833174537)) (node (lf 581699) (lf 1008911876090232872) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 1044957720505810986) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13624270987) (lf 3539277) (lf 1071957877122252856) (lf 13624270987)) (node (lf 4362477609) (lf 819738698689249304) (lf 4362477609) (lf 4362477609)) (node (lf 13893197963) (lf 9371900852629469298742) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 9002677715489687502856) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516071190661) (lf 3539327) (lf 1153029267752779812) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 139646432772124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 101553901350691461298487368) (lf 8855392031758801862734) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856946225) (lf 7674485122781442850828) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12550627467) (lf 13087703092) (lf 8781587024572645507120) (lf 12550627467)) (node (lf 532539) (lf 6863008537417445982238) (lf 532539) (lf 532539)) (node (lf 5973385289) (lf 950356288330924052) (lf 5973385289) (lf 5973385289)) (node (lf 1693418338862825560) (lf 8560117989505461846028) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 11074084997) (lf 3440927) (lf 801730904363253796) (lf 11074084997)) (node (lf 15772115115) (lf 139646432772112) (lf 15772115115) (lf 15772115115)) (node (lf 125907840311429) (lf 13825065000) (lf 125907840311429) (lf 125907840311429)) (node (lf 942183) (lf 1062972119417978928) (lf 942183) (lf 942183))) (node (node (lf 13691363460) (lf 3359067) (lf 140751448309840) (lf 13691363460)) (node (lf 92487031301390908245950482) (lf 900803493189976088) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306960662733) (lf 113262180548666) (lf 130306960662733) (lf 130306960662733)) (node (lf 128108541542600) (lf 7231862342004387381256) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10268893331) (lf 878304192119652376) (lf 8560081975002093977638) (lf 10268893331)) (node (lf 9076653869361651925158) (lf 12214255644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1080987069898670280) (lf 122606285029384) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192074417) (lf 882793497290637324) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8191210140627843104918) (lf 12885450816) (lf 1153055656971763762) (lf 8191210140627843104918)) (node (lf 34638576148511) (lf 7600923336363444011038) (lf 34638576148511) (lf 34638576148511)) (node (lf 761931) (lf 116012436684880) (lf 761931) (lf 761931)) (node (lf 69827243663423) (lf 9003074034455920082956) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 10134610055) (lf 3309867) (lf 140748629737510) (lf 10134610055)) (node (lf 401421) (lf 12482723856) (lf 401421) (lf 401421)) (node (lf 1646665) (lf 105565196386356) (lf 1646665) (lf 1646665)) (node (lf 1597603) (lf 140752455188542) (lf 1597603) (lf 1597603))) (node (node (lf 44531361898505) (lf 3178857) (lf 8707610890496253411364) (lf 44531361898505)) (node (lf 1482805) (lf 7379535382582227583000) (lf 1482805) (lf 1482805)) (node (lf 100948774286038799349235726) (lf 8265069192104676802624) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 8707628889501600137224) (lf 1941613) (lf 1941613))) (node (node (lf 10330573028832560988168) (lf 107215269134364) (lf 7674638261661448142890) (lf 10330573028832560988168)) (node (lf 3825639449) (lf 1080973869248479260) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834406084) (lf 950340894631034892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445818464107209818288) (lf 9002749775282748817420) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 352291) (lf 14228676692) (lf 8707908152260916215888) (lf 352291)) (node (lf 105015911309471) (lf 9371954882630858309662) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056415) (lf 1004399484933111844) (lf 2056415) (lf 2056415)) (node (lf 141304358904033) (lf 6789194530728616263694) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 110511187370119) (lf 3547567) (lf 1062946279820984368) (lf 110511187370119)) (node (lf 16040468623) (lf 927853678659469328) (lf 16040468623) (lf 16040468623)) (node (lf 128107132035209) (lf 102266795671606) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 5239505895649074839560) (lf 16443613413) (lf 16443613413))) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 8707655926492527198244) (lf 7748434236364146507923)) (node (lf 7852171301) (lf 139648178307096) (lf 7852171301) (lf 7852171301)) (node (lf 53331750412361) (lf 8855365006862502707272) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194347) (lf 1153029265873731592) (lf 16175194347) (lf 16175194347))) (node (node (lf 119309428007049) (lf 109964249595944) (lf 9003074050948594499626) (lf 119309428007049)) (node (lf 4228341803) (lf 1144046255204073500) (lf 4228341803) (lf 4228341803)) (node (lf 1827033) (lf 140751649472524) (lf 1827033) (lf 1827033)) (node (lf 134706416615604) (lf 8781415867995595816972) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10846928731713944436742) (lf 1008889885857349648) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 106115691389089) (lf 900819985864507432) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101305045) (lf 1004407181648838694) (lf 15101305045) (lf 15101305045)) (node (lf 3318163) (lf 1044923084413141012) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3178761) (lf 6272631656766815633428) (lf 90119)) (node (lf 12282290311) (lf 2684583952) (lf 12282290311) (lf 12282290311)) (node (lf 106115288670369) (lf 12214255656) (lf 106115288670369) (lf 106115288670369)) (node (lf 778319) (lf 950356289807319082) (lf 778319) (lf 778319))) (node (node (lf 109961364447366) (lf 3293509) (lf 855781796473192498) (lf 109961364447366)) (node (lf 16040583339) (lf 1080977167783411728) (lf 16040583339) (lf 16040583339)) (node (lf 8560262142083443769480) (lf 7822284278442500816950) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 6493884492663606050824) (lf 15369543845) (lf 15369543845))) (node (node (lf 29139004497941) (lf 3506553) (lf 9002812838871671652388) (lf 29139004497941)) (node (lf 134702591025331) (lf 98959536488476) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843434513) (lf 131954818023496) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114734831) (lf 1153035862943596552) (lf 17114734831) (lf 17114734831))) (node (node (lf 7969822190145161576584) (lf 327715) (lf 8560118009296671146032) (lf 7969822190145161576584)) (node (lf 105015911211163) (lf 900806791724859422) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023635) (lf 950352989393338382) (lf 2023635) (lf 2023635)) (node (lf 1040503) (lf 7010555458514021908492) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1089541) (lf 3408153) (lf 9002839851673342902292) (lf 1089541)) (node (lf 57727649128485) (lf 98959536488464) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734412161093) (lf 954873077803057192) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345441489) (lf 140751649718314) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 15944059559941) (lf 3490127) (lf 1062953976402378814) (lf 15944059559941)) (node (lf 7583703057) (lf 954846689523630104) (lf 7583703057) (lf 7583703057)) (node (lf 59928820162573) (lf 139650191573046) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 828750301493657608) (lf 1908841) (lf 1908841))) (node (node (lf 954846693886673028) (lf 107214597963792) (lf 8707908128071660404772) (lf 954846693886673028)) (node (lf 31339772796967) (lf 918833285130780700) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085573321) (lf 9371954909019137376334) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695729) (lf 6051198665889813790732) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 17044242358287) (lf 12215148598) (lf 1153049059767681072) (lf 17044242358287)) (node (lf 532533) (lf 8855256897381701435422) (lf 532533) (lf 532533)) (node (lf 6510288921) (lf 122606553661476) (lf 6510288921) (lf 6510288921)) (node (lf 2056315) (lf 1153025967607234572) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 1044925284241702948) (lf 11074183301)) (node (lf 3288686605) (lf 918834384642424848) (lf 3288686605) (lf 3288686605)) (node (lf 8412670172895966150788) (lf 16107044904) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 1004407182856798264) (lf 1876163) (lf 1876163))) (node (node (lf 9961593089371192508422) (lf 3408225) (lf 1071986464424575084) (lf 9961593089371192508422)) (node (lf 102816485367955) (lf 6715425574329711493144) (lf 102816485367955) (lf 102816485367955)) (node (lf 130305886822541) (lf 9371954898024021098554) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960491) (lf 1153011673687425032) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282159251) (lf 10200834072) (lf 8707691956389057855526) (lf 12282159251)) (node (lf 1515577) (lf 954865381221548060) (lf 1515577) (lf 1515577)) (node (lf 1990867) (lf 950356287525617672) (lf 1990867) (lf 1990867)) (node (lf 132507057856689) (lf 1098966279404814348) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 123705863954585) (lf 1008916280780783688) (lf 1153035866164822072) (lf 123705863954585)) (node (lf 106115691405495) (lf 7822320294045380313118) (lf 106115691405495) (lf 106115691405495)) (node (lf 1007699) (lf 129757338665068) (lf 1007699) (lf 1007699)) (node (lf 115457101795695841518534718) (lf 792721504877281294) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 882798996190953514) (lf 7305658333200028598407)) (node (lf 7315169293) (lf 1008911876090232848) (lf 7315169293) (lf 7315169293)) (node (lf 57729796874249) (lf 113261777895476) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258181) (lf 1062965524495695952) (lf 7047258181) (lf 7047258181))) (node (node (lf 44533509398537) (lf 3342703) (lf 7010528450110397169700) (lf 44533509398537)) (node (lf 3557187621) (lf 109961363914776) (lf 3557187621) (lf 3557187621)) (node (lf 131405532684431) (lf 116561118134336) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080994218402152652) (lf 8560081958509419560968) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 101715631349911) (lf 131952334995484) (lf 1153018273038991402) (lf 101715631349911)) (node (lf 106115288719541) (lf 13690830876) (lf 106115288719541) (lf 106115288719541)) (node (lf 729159) (lf 950352989259120652) (lf 729159) (lf 729159)) (node (lf 16443662515) (lf 8560036924712169029644) (lf 16443662515) (lf 16443662515))) (node (node (lf 1466531) (lf 16107044899) (lf 1153052360450097232) (lf 1466531)) (node (lf 12819292319) (lf 837768490630152232) (lf 12819292319) (lf 12819292319)) (node (lf 2056395) (lf 1044957720103157796) (lf 2056395) (lf 2056395)) (node (lf 141304291786944) (lf 1153022669206519822) (lf 141304291786944) (lf 141304291786944))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 9002749779680795328532) (lf 1138821)) (node (lf 26940786663461) (lf 105557411463184) (lf 26940786663461) (lf 26940786663461)) (node (lf 869299194036617376) (lf 1008908577555300392) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1827023) (lf 1004403883382341674) (lf 1827023) (lf 1827023))) (node (node (lf 2885804043) (lf 3424585) (lf 1071954578587369522) (lf 2885804043)) (node (lf 855780697633505422) (lf 15033171984) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 7181279307) (lf 9371810780636921724982) (lf 7181279307) (lf 7181279307)) (node (lf 7047274535) (lf 8707493781512778776584) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801187861) (lf 3416479) (lf 9002839860469435924516) (lf 46732801187861)) (node (lf 101716973625493) (lf 109955994943516) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192781) (lf 113263388508236) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 1153055654153191432) (lf 17114718439) (lf 17114718439))) (node (node (lf 3959660571) (lf 139651063988264) (lf 8707718983484380266544) (lf 3959660571)) (node (lf 855786745484361882) (lf 1080950779504033822) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826967) (lf 1004417075643023374) (lf 1826967) (lf 1826967)) (node (lf 16577880247) (lf 8707655913298387664908) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483134469) (lf 3522841) (lf 1153035863748902932) (lf 2483134469)) (node (lf 31339370061833) (lf 109955994943504) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111747322053) (lf 1144024264971190312) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397716005191888) (lf 950367285326413872) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 5167620109) (lf 3375445) (lf 936856485370658884) (lf 5167620109)) (node (lf 62126769446929) (lf 7822131139562495524888) (lf 62126769446929) (lf 62126769446929)) (node (lf 130306155323595) (lf 8855301948771138011194) (lf 130306155323595) (lf 130306155323595)) (node (lf 7047028777) (lf 1071944681372106760) (lf 7047028777) (lf 7047028777))) (node (node (lf 954862087250813060) (lf 131954482479120) (lf 1153051257985663012) (lf 954862087250813060)) (node (lf 93696104703966975552176150) (lf 1144013269854748700) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132505178579145) (lf 131955623329876) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488242360368) (lf 1153002877862707212) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10551960982613777367054) (lf 900827140340645946) (lf 1153052358302613552) (lf 10551960982613777367054)) (node (lf 1564735) (lf 7600896314765679738910) (lf 1564735) (lf 1564735)) (node (lf 15101272277) (lf 122606956314666) (lf 15101272277) (lf 15101272277)) (node (lf 17114816755) (lf 1153029266142167052) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1006706695) (lf 3211559) (lf 140748495519780) (lf 1006706695)) (node (lf 7315218469) (lf 1144014369366392848) (lf 7315218469) (lf 7315218469)) (node (lf 4899528711) (lf 7600878312461798129716) (lf 4899528711) (lf 4899528711)) (node (lf 1892547) (lf 140751649833016) (lf 1892547) (lf 1892547))) (node (node (lf 13892706439) (lf 3514795) (lf 140753864228980) (lf 13892706439)) (node (lf 133603213631667) (lf 8264952076524132401176) (lf 133603213631667) (lf 133603213631667)) (node (lf 8707800064226900869260) (lf 7600959383852160712768) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 8560036922513145774088) (lf 15906726059) (lf 15906726059))) (node (node (lf 6715326495144419672198) (lf 13086556188) (lf 8707908129171172032550) (lf 6715326495144419672198)) (node (lf 4362543159) (lf 900825483422728220) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726248130400632900) (lf 1004407179635572744) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419314385) (lf 6493992581253686394892) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 123156108132504) (lf 927853686511222860) (lf 1153052358839484472) (lf 123156108132504)) (node (lf 12953575607) (lf 8265069173412979130398) (lf 12953575607) (lf 12953575607)) (node (lf 1007643) (lf 134155385176180) (lf 1007643) (lf 1007643)) (node (lf 141304358953199) (lf 1062937482520002574) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 40133852274697) (lf 3244351) (lf 1098971778305130538) (lf 40133852274697)) (node (lf 11879669903) (lf 918844280247222288) (lf 11879669903) (lf 11879669903)) (node (lf 99135754527527676485877768) (lf 9371954894725486215220) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 140753059438696) (lf 7852564549) (lf 7852564549))) (node (node (lf 10035389090457605750792) (lf 3482023) (lf 8781415881189735350308) (lf 10035389090457605750792)) (node (lf 64324987412517) (lf 113259898847256) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125265038) (lf 139650862661696) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 7674647250169005228040) (lf 1957999) (lf 1957999))) (node (node (lf 119307817394325) (lf 139648916504604) (lf 1153022671085568042) (lf 119307817394325)) (node (lf 105565532897460) (lf 13825064988) (lf 105565532897460) (lf 105565532897460)) (node (lf 679959) (lf 950360685840629772) (lf 679959) (lf 679959)) (node (lf 7852679253) (lf 6567806579146423091212) (lf 7852679253) (lf 7852679253))) (node (node (lf 125906229436549) (lf 17047249022) (lf 1153052362060709992) (lf 125906229436549)) (node (lf 9371810785588751548574) (lf 927840484519739432) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1810525) (lf 140751649669156) (lf 1810525) (lf 1810525)) (node (lf 141303352131776) (lf 738678309751390228) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 1138823) (lf 3440913) (lf 6789194534027151147028) (lf 1138823)) (node (lf 31339370061863) (lf 123151744991248) (lf 31339370061863) (lf 31339370061863)) (node (lf 9445602264933327044768) (lf 918839882200645672) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 12986944728738600517712) (lf 950373881993625642) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624254603) (lf 3440973) (lf 936849888300892216) (lf 13624254603)) (node (lf 1071961176731336846) (lf 711652306021744664) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 15772262603) (lf 113261912113206) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 7674485120582419595272) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516071190675) (lf 3441023) (lf 1153025969217847332) (lf 99516071190675)) (node (lf 828761849185206420) (lf 123151745089564) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53331750363153) (lf 131955086458956) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974385) (lf 6493893502061884063756) (lf 1974385) (lf 1974385))) (node (node (lf 10671579275) (lf 12080021539) (lf 1153029268558086192) (lf 10671579275)) (node (lf 1126002723126591642) (lf 7600869293167915466782) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076798002143725928598) (lf 140752454795278) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1144050111280365750) (lf 8707664920497642422284) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 747687708834709540) (lf 4630814725)) (node (lf 1400875) (lf 123151745089552) (lf 1400875) (lf 1400875)) (node (lf 117111478853765) (lf 954876376337989672) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445746397715736690848) (lf 1044951123838697520) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 112159649513604) (lf 3359063) (lf 1062963872007028816) (lf 112159649513604)) (node (lf 32439284441139) (lf 819738698689347608) (lf 32439284441139) (lf 32439284441139)) (node (lf 130305886871693) (lf 112162668904506) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080992019110461640) (lf 6272631650169745866760) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2080563219) (lf 107212584583192) (lf 6789194543922755797030) (lf 2080563219)) (node (lf 105015777091751) (lf 918834384642424860) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008921229322191048) (lf 950336496316022792) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192107217) (lf 792721504743063564) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 105014166282391) (lf 918841539252813888) (lf 1153035865762168882) (lf 105014166282391)) (node (lf 35738356211743) (lf 102265185058846) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272217) (lf 104464342736958) (lf 15101272217) (lf 15101272217)) (node (lf 16846250171) (lf 8707908114877520871436) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10134560903) (lf 3162411) (lf 1044926383753330726) (lf 10134560903)) (node (lf 401445) (lf 927843783054671888) (lf 401445) (lf 401445)) (node (lf 15503843527) (lf 8855274923874838855732) (lf 15503843527) (lf 15503843527)) (node (lf 1925283) (lf 1062965523287736382) (lf 1925283) (lf 1925283))) (node (node (lf 26939175854093) (lf 3260771) (lf 7231871364596804927524) (lf 26939175854093)) (node (lf 8929043885775664726162) (lf 100065759117336) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1695823) (lf 109964048269376) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 6789167505832317108232) (lf 16846250155) (lf 16846250155))) (node (node (lf 10330428896601853558792) (lf 107214597963804) (lf 6789194546121779052586) (lf 10330428896601853558792)) (node (lf 4362543157) (lf 12885426204) (lf 4362543157) (lf 4362543157)) (node (lf 134705007206597) (lf 1062965519663857672) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445818464107210014928) (lf 8560027917512914272268) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 123158188531864) (lf 13826023502) (lf 1153035866970128452) (lf 123158188531864)) (node (lf 17114341567) (lf 116558836432926) (lf 17114341567) (lf 17114341567)) (node (lf 1810635) (lf 950352990869733412) (lf 1810635) (lf 1810635)) (node (lf 9445881521099197104318) (lf 8707601871202370748430) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 79791760533807327459983364) (lf 3440961) (lf 882802294725836848) (lf 79791760533807327459983364)) (node (lf 16040468647) (lf 1080973869248479248) (lf 16040468647) (lf 16040468647)) (node (lf 128107132035269) (lf 7600896327959819272246) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443580645) (lf 140753327874156) (lf 16443580645) (lf 16443580645))) (node (node (lf 12013707411) (lf 3277173) (lf 7231916400593078714404) (lf 12013707411)) (node (lf 7852204085) (lf 9371900836136794882072) (lf 7852204085) (lf 7852204085)) (node (lf 53331750412365) (lf 8855355999663247949896) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503521126143666995278) (lf 1153022668803866632) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 101715631349897) (lf 107214597963816) (lf 1153035865225297962) (lf 101715631349897)) (node (lf 105565532881048) (lf 1144030862041055260) (lf 105565532881048) (lf 105565532881048)) (node (lf 974871) (lf 1044951121422778380) (lf 974871) (lf 974871)) (node (lf 134706483601589) (lf 7674611223571009454092) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1026919682161262724) (lf 837753097467133968) (lf 1153055660998295662) (lf 1026919682161262724)) (node (lf 4362543153) (lf 1144013269854748712) (lf 4362543153) (lf 4362543153)) (node (lf 6241820749) (lf 950356289538883622) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 801728704534691860) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335435) (lf 3178773) (lf 6789203541226405904404) (lf 1335435)) (node (lf 57728185999399) (lf 819741997224149008) (lf 57728185999399) (lf 57728185999399)) (node (lf 1614019) (lf 1080969471201902632) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 1062965521945559082) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11476885643) (lf 3359055) (lf 1098979474886524984) (lf 11476885643)) (node (lf 3288670225) (lf 837753097467166744) (lf 3288670225) (lf 3288670225)) (node (lf 8634004080183119200394) (lf 8855446061760190873654) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911015) (lf 738678308946083848) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108257235077) (lf 13086457872) (lf 8560226089090658467876) (lf 117108257235077)) (node (lf 1098977826827436180) (lf 819754091852234780) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 101553901283135817486237712) (lf 116562057658446) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856913489) (lf 8707502790911056789516) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 837756402512576650) (lf 954870335600754742) (lf 1153035865627951152) (lf 837756402512576650)) (node (lf 4362559517) (lf 7084369466302363254814) (lf 4362559517) (lf 4362559517)) (node (lf 729173) (lf 1062965520469164052) (lf 729173) (lf 729173)) (node (lf 1693418338862825528) (lf 8707691942095406694412) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 13221568645) (lf 3473695) (lf 828752502127525924) (lf 13221568645)) (node (lf 15771984011) (lf 1008905279020367888) (lf 15771984011) (lf 15771984011)) (node (lf 8412670172896167502018) (lf 1144027563506122792) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 1098994319367241776) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1171471) (lf 3391835) (lf 1062977066146562152) (lf 1171471)) (node (lf 92487031319405306755432466) (lf 954846689523728408) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510062301325) (lf 9371873833230728282170) (lf 121510062301325) (lf 121510062301325)) (node (lf 131957033582792) (lf 7674584199774221926408) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 10671562903) (lf 878307490654584856) (lf 8707655927592038826022) (lf 10671562903)) (node (lf 9076653869361651925142) (lf 1144014369366392860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1080987069898653896) (lf 1004392885984198664) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419363505) (lf 936836692819181580) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 8191210140627843104910) (lf 13087801408) (lf 7674728341350577111096) (lf 8191210140627843104910)) (node (lf 69823216705591) (lf 7822284265248361283614) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007709) (lf 122609506451536) (lf 1007709) (lf 1007709)) (node (lf 14093884496544902529118) (lf 1153051256375050252) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11208351879) (lf 3162419) (lf 792727003643379754) (lf 11208351879)) (node (lf 892977) (lf 1144016568389681168) (lf 892977) (lf 892977)) (node (lf 57729796874311) (lf 8855337974269622157364) (lf 57729796874311) (lf 57729796874311)) (node (lf 8929278100447367282850) (lf 950373883738456132) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44533509398543) (lf 3211625) (lf 8781397866791225835556) (lf 44533509398543)) (node (lf 3825639475) (lf 102264782405656) (lf 3825639475) (lf 3825639475)) (node (lf 100949364644900102929465358) (lf 8855365002464456196160) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194637) (lf 1153014972222357512) (lf 7584194637) (lf 7584194637))) (node (node (lf 10330573028832560971784) (lf 109964249595932) (lf 8560081977201117233194) (lf 10330573028832560971784)) (node (lf 35737953443865) (lf 13422362652) (lf 35737953443865) (lf 35737953443865)) (node (lf 8117540287063797563540) (lf 122606285062156) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445818464106941382832) (lf 1153011673955860492) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 417827) (lf 1144030866671910996) (lf 8781695128555888640080) (lf 417827)) (node (lf 140200551866551) (lf 131951999451166) (lf 140200551866551) (lf 140200551866551)) (node (lf 1826971) (lf 1004403882979688484) (lf 1826971) (lf 1826971)) (node (lf 141304358904001) (lf 7674638246268285353998) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 110511187370117) (lf 3178821) (lf 1071953479075741744) (lf 110511187370117)) (node (lf 12819194023) (lf 1008918473160097808) (lf 12819194023) (lf 12819194023)) (node (lf 8560262142083443769540) (lf 9371783759039157452854) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 720652915320127496) (lf 15906676933) (lf 15906676933))) (node (node (lf 1220629) (lf 3408249) (lf 8781442902787499622436) (lf 1220629)) (node (lf 7852171285) (lf 86864103194652) (lf 7852171285) (lf 7852171285)) (node (lf 62127843434569) (lf 113263120072776) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735783) (lf 8560226073697495678984) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6789122479188201341064) (lf 116561319460904) (lf 1153051258388316202) (lf 6789122479188201341064)) (node (lf 3959840811) (lf 17046683676) (lf 3959840811) (lf 3959840811)) (node (lf 1777863) (lf 140752454778892) (lf 1777863) (lf 1777863)) (node (lf 134706416484532) (lf 9002776796880513089548) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 10847144912192706764834) (lf 1080947480969019408) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 141300197744825) (lf 927841584031383592) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305037) (lf 1044957720237375526) (lf 15101305037) (lf 15101305037)) (node (lf 3326211) (lf 1062937482922655764) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 548883) (lf 3211529) (lf 6493992585651732906004) (lf 548883)) (node (lf 15503646887) (lf 98959536390160) (lf 15503646887) (lf 15503646887)) (node (lf 141300197695665) (lf 1144014369366392872) (lf 141300197695665) (lf 141300197695665)) (node (lf 1040479) (lf 1004399485335765034) (lf 1040479) (lf 1040479))) (node (node (lf 109961364447364) (lf 3342661) (lf 936846589766008882) (lf 109961364447364)) (node (lf 16040419471) (lf 13825064976) (lf 16040419471) (lf 16040419471)) (node (lf 8560262142083443753096) (lf 8265006136212335362102) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9003074085041038983332) (lf 6789032397843495747592) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 46731190542357) (lf 3539321) (lf 1153019372147982372) (lf 46731190542357)) (node (lf 99517816152213) (lf 100059182333980) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 139651399532616) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194319) (lf 8707908112678497615880) (lf 16175194319) (lf 16175194319))) (node (node (lf 7969822190145161560200) (lf 1335336) (lf 8707691961886615994416) (lf 7969822190145161560200)) (node (lf 138001528610987) (lf 927828389891735582) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728663) (lf 1004396184921784334) (lf 1728663) (lf 1728663)) (node (lf 974903) (lf 7231916387398939181068) (lf 974903) (lf 974903)))) (node (node (node (lf 1409359877) (lf 3424537) (lf 1153022669609173012) (lf 1409359877)) (node (lf 31338833158153) (lf 100059182333968) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681079912863791333380) (lf 1008916274136809512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709622460577) (lf 140752455024682) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1946296333) (lf 3539279) (lf 1071961175657136190) (lf 1946296333)) (node (lf 35737416572945) (lf 10200776728) (lf 35737416572945) (lf 35737416572945)) (node (lf 59928551661581) (lf 7600923351756606799930) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584161865) (lf 936836692550746120) (lf 7584161865) (lf 7584161865))) (node (node (lf 954862087250813074) (lf 107215269134352) (lf 1153049058962374692) (lf 954862087250813074)) (node (lf 34638441930791) (lf 1008905279020367900) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178595529) (lf 131955220676686) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722499121) (lf 6272559594774731063308) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10551960965571011592206) (lf 12214362166) (lf 8781713125362212110384) (lf 10551960965571011592206)) (node (lf 4362510365) (lf 100066161770526) (lf 4362510365) (lf 4362510365)) (node (lf 729161) (lf 116009618112550) (lf 729161) (lf 729161)) (node (lf 8523833459) (lf 7674728317161321299980) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 13221666949) (lf 3309861) (lf 1062939682751217700) (lf 13221666949)) (node (lf 7315267627) (lf 1008906378532012048) (lf 7315267627) (lf 7315267627)) (node (lf 1630279) (lf 1144046255204073512) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 1044957721445335096) (lf 1876131) (lf 1876131))) (node (node (lf 10671480971) (lf 3440993) (lf 1099008062188847212) (lf 10671480971)) (node (lf 133603213615283) (lf 6862999526919656341528) (lf 133603213615283) (lf 133603213615283)) (node (lf 130306960629901) (lf 131953878499386) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040960235) (lf 6494001586253917896712) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671546503) (lf 10201096216) (lf 1153022670817132582) (lf 10671546503)) (node (lf 3825655861) (lf 1008908577555300380) (lf 3825655861) (lf 3825655861)) (node (lf 1728659) (lf 1004399483054063624) (lf 1728659) (lf 1728659)) (node (lf 141303419347153) (lf 140748226920460) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 123708011454623) (lf 1080973874818842696) (lf 8707908139066776682552) (lf 123708011454623)) (node (lf 12953575611) (lf 8855337962174994251806) (lf 12953575611) (lf 12953575611)) (node (lf 679963) (lf 130856044986478) (lf 679963) (lf 679963)) (node (lf 141304358985975) (lf 828750301896310798) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 1122313) (lf 3424567) (lf 936842191719497770) (lf 1122313)) (node (lf 892941) (lf 1080969471201902608) (lf 892941) (lf 892941)) (node (lf 99135754527527676485877828) (lf 9371873829932193398836) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258149) (lf 140752455336016) (lf 7047258149) (lf 7047258149))) (node (node (lf 10035244958226898321416) (lf 3375473) (lf 7674611236765148987428) (lf 10035244958226898321416)) (node (lf 3557187605) (lf 9371846792941266337816) (lf 3557187605) (lf 3557187605)) (node (lf 8781650092566125297862) (lf 9371900858127027437632) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131957302051020) (lf 8707655911099364409352) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 101715094462601) (lf 131954482479132) (lf 8707664936990316838954) (lf 101715094462601)) (node (lf 101717107974297) (lf 1144026463994478620) (lf 101717107974297) (lf 101717107974297)) (node (lf 974937) (lf 950356287794053132) (lf 974937) (lf 974937)) (node (lf 16846315699) (lf 8707610877302113878028) (lf 16846315699) (lf 16846315699))) (node (node (lf 1351717) (lf 16107724912) (lf 1153055658985029712) (lf 1351717)) (node (lf 17114325175) (lf 864790088797028392) (lf 17114325175) (lf 17114325175)) (node (lf 1663131) (lf 1062965521542905892) (lf 1663131) (lf 1663131)) (node (lf 141304291655872) (lf 8781587005880947834894) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 1153011674492731412) (lf 1204357)) (node (lf 31338833174565) (lf 109955994845200) (lf 31338833174565) (lf 31338833174565)) (node (lf 1153027620231119024) (lf 12482723880) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2089183) (lf 950363986388828202) (lf 2089183) (lf 2089183))) (node (node (lf 9597722763) (lf 3457353) (lf 1098976176351641650) (lf 9597722763)) (node (lf 1071961176731369638) (lf 1144037459110920208) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 5167996939) (lf 109963377180726) (lf 5167996939) (lf 5167996939)) (node (lf 7449927719) (lf 1152998479547695112) (lf 7449927719) (lf 7449927719))) (node (node (lf 83418980840614172431630340) (lf 3359103) (lf 1153022670682914852) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 112155286634524) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395921) (lf 116561923440716) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911055) (lf 720654015100207116) (lf 16040911055) (lf 16040911055))) (node (node (lf 2080595987) (lf 837768497676632116) (lf 7674728336952530599984) (lf 2080595987)) (node (lf 1126004372998078634) (lf 10603528222) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023623) (lf 1062965520066510862) (lf 2023623) (lf 2023623)) (node (lf 17114783975) (lf 8781442889593360089100) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630618117) (lf 3375389) (lf 1153049057888632852) (lf 4630618117)) (node (lf 57728186064937) (lf 112155286634512) (lf 57728186064937) (lf 57728186064937)) (node (lf 125907840344261) (lf 1008918473160097832) (lf 125907840344261) (lf 125907840344261)) (node (lf 8302034753247350751392) (lf 1004410480854859824) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 81000833945388945089052676) (lf 3391829) (lf 1062957274937262148) (lf 81000833945388945089052676)) (node (lf 16174817457) (lf 86871619387416) (lf 16174817457) (lf 16174817457)) (node (lf 114912724082829) (lf 105565599039546) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807456308923179341512744) (lf 1098966279136378888) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1237015) (lf 286736) (lf 1153052357497307172) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 837769590141796380) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132506252353741) (lf 139652204838996) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312604388730732592) (lf 738678309214519308) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 86441664369572064459407374) (lf 12483584058) (lf 1153055656837546032) (lf 86441664369572064459407374)) (node (lf 35738356244535) (lf 7822257243650597011486) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368585) (lf 116010289201200) (lf 14564368585) (lf 14564368585)) (node (lf 17114816747) (lf 8707800028486463782924) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2617319431) (lf 3260711) (lf 792724804620124198) (lf 2617319431)) (node (lf 352269) (lf 864793387331960848) (lf 352269) (lf 352269)) (node (lf 13893181639) (lf 8264961099116549947444) (lf 13893181639) (lf 13893181639)) (node (lf 1892515) (lf 140752455139384) (lf 1892515) (lf 1892515))) (node (node (lf 13892837519) (lf 3539297) (lf 6272640672762163413028) (lf 13892837519)) (node (lf 133602945163411) (lf 98966247473176) (lf 133602945163411) (lf 133602945163411)) (node (lf 8707854109071898132620) (lf 7822320312737077985344) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846282987) (lf 8707610875103090622472) (lf 16846282987) (lf 16846282987))) (node (node (lf 1253401) (lf 98966985670684) (lf 1153051258119880742) (lf 1253401)) (node (lf 31339772715033) (lf 918839882200645660) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762089264516544363790356) (lf 950373879711924232) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419314353) (lf 6789140486433576091660) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1008911880453079192) (lf 1080976073842098252) (lf 7674728344649111994430) (lf 1008911880453079192)) (node (lf 106115691372703) (lf 113260301500446) (lf 106115691372703) (lf 106115691372703)) (node (lf 104576584825608356753915930) (lf 17181179987) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204578889967) (lf 1071944681774759950) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 40134926016521) (lf 3350935) (lf 140748898172970) (lf 40134926016521)) (node (lf 16040468651) (lf 927851479636181008) (lf 16040468651) (lf 16040468651)) (node (lf 99135754527527676485861384) (lf 131953475846196) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564517) (lf 1071986467847127148) (lf 7852564517) (lf 7852564517))) (node (node (lf 10035389090457605734408) (lf 3506545) (lf 1153014974101405732) (lf 10035389090457605734408)) (node (lf 64324987412501) (lf 8265096191712208519192) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092016033906830) (lf 7600977402648716738632) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 7674674271766769500168) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 101715094446217) (lf 139651063988252) (lf 8707718980185845383210) (lf 101715094446217)) (node (lf 864792845495992472) (lf 1144027563506122780) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778263) (lf 1004407179904008204) (lf 778263) (lf 778263)) (node (lf 7852564565) (lf 6789167508031340363788) (lf 7852564565) (lf 7852564565))) (node (node (lf 98967120789636) (lf 83564762955792) (lf 1153055660595642472) (lf 98967120789636)) (node (lf 1581121) (lf 1008905279020367912) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 140752454975524) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 747685509006147604) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 8560081965106489327636) (lf 1204359)) (node (lf 26940786663433) (lf 229392) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027619828400288) (lf 927847081589604392) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 12986944728738600517712) (lf 1004417077522071594) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10403045515) (lf 3457357) (lf 1044936279357980728) (lf 10403045515)) (node (lf 1071961176328683662) (lf 83565568294936) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 13758980235) (lf 9371873831031705026614) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 8781289765007005958152) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108257235091) (lf 3473791) (lf 7674728330355460833316) (lf 117108257235091)) (node (lf 1098979476296319140) (lf 131948911853596) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 62127843385361) (lf 139651667968076) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946281) (lf 6789041407241773760524) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12550660251) (lf 12080930868) (lf 8560226095687728234544) (lf 12550660251)) (node (lf 9224227823600260169882) (lf 8264952079822667284510) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777753) (lf 116009215361044) (lf 1777753) (lf 1777753)) (node (lf 7986815033) (lf 7231952416195958210572) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 9463472261) (lf 3359007) (lf 765702107344224292) (lf 9463472261)) (node (lf 10994736881380117200906) (lf 131948911853584) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 125908377247941) (lf 1008919572671741992) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 1044957720908464176) (lf 843877) (lf 843877))) (node (node (lf 13691363466) (lf 3424599) (lf 1071971071261786192) (lf 13691363466)) (node (lf 92484965266054652776169490) (lf 837753097467265048) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 130306155323589) (lf 8265069188806141919290) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957033582820) (lf 6493992579054663139336) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 2080563207) (lf 878300893584719896) (lf 7231916401692590342182) (lf 2080563207)) (node (lf 101717107859607) (lf 954863182198259740) (lf 101717107859607) (lf 101717107859607)) (node (lf 1080978823360118984) (lf 1004379691844468744) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107185) (lf 828750301762093068) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 105014166282383) (lf 12885426211) (lf 1153049059901898802) (lf 105014166282383)) (node (lf 69823350956087) (lf 9371783745845017919518) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564270233) (lf 122608298491966) (lf 14564270233) (lf 14564270233)) (node (lf 1144052310303654074) (lf 1153049057351761932) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 11208302727) (lf 3244331) (lf 1062940782262845478) (lf 11208302727)) (node (lf 3288637453) (lf 1008908577555300368) (lf 3288637453) (lf 3288637453)) (node (lf 13893165191) (lf 102266661453876) (lf 13893165191) (lf 13893165191)) (node (lf 1990851) (lf 1062972120357503038) (lf 1990851) (lf 1990851))) (node (node (lf 44531361898509) (lf 3309923) (lf 7674593222366639472676) (lf 44531361898509)) (node (lf 8929061900174174208146) (lf 9371765728147973521432) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 61028331806735) (lf 8265060184905422045248) (lf 61028331806735) (lf 61028331806735)) (node (lf 15772246187) (lf 7674611221371986198536) (lf 15772246187) (lf 15772246187))) (node (node (lf 10330573011789929414664) (lf 102265520603164) (lf 7010555475006696325162) (lf 10330573011789929414664)) (node (lf 31339638497305) (lf 918844280247222300) (lf 31339638497305) (lf 31339638497305)) (node (lf 134705007206549) (lf 140752454746120) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445818464107210014896) (lf 8707601870102859120652) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 303139) (lf 1008922877850550356) (lf 1153049061109858372) (lf 303139)) (node (lf 140200686117023) (lf 8855446048566051340318) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056413) (lf 1004396186398179364) (lf 2056413) (lf 2056413)) (node (lf 9445881518900173848766) (lf 1153011674090078222) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 79791760605864921497911300) (lf 3506497) (lf 936845490254381104) (lf 79791760605864921497911300)) (node (lf 12819243151) (lf 13422362640) (lf 12819243151) (lf 12819243151)) (node (lf 128106595131529) (lf 8264979114614571089974) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 140753462091886) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013723795) (lf 3309941) (lf 7674638258362913259556) (lf 12013723795)) (node (lf 31339638464533) (lf 123155503644696) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843434573) (lf 112163608428616) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735787) (lf 7674701293364533772296) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 119307817394313) (lf 107214866432040) (lf 8707908131370195288106) (lf 119307817394313)) (node (lf 1531963) (lf 15033171996) (lf 1531963) (lf 1531963)) (node (lf 103367511432038938879508502) (lf 1062965519932293132) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 134705544077493) (lf 8560054939110678544396) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1026919682161262724) (lf 918817891967762448) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1441187619047669808) (lf 837769590141796392) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241820701) (lf 1004399485067329574) (lf 6241820701) (lf 6241820701)) (node (lf 3285391) (lf 828750302298963988) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597579) (lf 3277077) (lf 9002812830075578630164) (lf 1597579)) (node (lf 57727112241161) (lf 837756396002066448) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630403) (lf 12885426216) (lf 1630403) (lf 1630403)) (node (lf 141302345474257) (lf 1071972721200316458) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13624500363) (lf 3408207) (lf 140749837697080) (lf 13624500363)) (node (lf 7583703081) (lf 864774695634042904) (lf 7583703081) (lf 7583703081)) (node (lf 1679437) (lf 123157516910646) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 747685508200841224) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136316053) (lf 10939072528) (lf 8707800041680603316260) (lf 117110136316053)) (node (lf 1098979476296204436) (lf 837768490630152220) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 114912858317001) (lf 9371900865823608832078) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913457) (lf 8781289767206029213708) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1946329101) (lf 1008913531129298998) (lf 8707908134668730171440) (lf 1946329101)) (node (lf 483381) (lf 7600878300367170224158) (lf 483381) (lf 483381)) (node (lf 5973385241) (lf 1098994317488193556) (lf 5973385241) (lf 5973385241)) (node (lf 1693418338862694456) (lf 8781478918390379118604) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 855774099891798052) (lf 10000375941)) (node (lf 1053944578863022218) (lf 12080021520) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7822338331541218279556) (lf 14227767336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 140751649767472) (lf 1892581) (lf 1892581))) (node (node (lf 17043571204107) (lf 3490139) (lf 1071984265401319528) (lf 17043571204107)) (node (lf 102816619602099) (lf 1008889885857480728) (lf 102816619602099) (lf 102816619602099)) (node (lf 130306155323533) (lf 116560715481146) (lf 130306155323533) (lf 130306155323533)) (node (lf 131957033566408) (lf 8560027915313891016712) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 10268893319) (lf 954870333587488792) (lf 8781442903887011250214) (lf 10268893319)) (node (lf 9076626847213796245654) (lf 900822184887795740) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 696403) (lf 1004393985495842824) (lf 696403) (lf 696403)) (node (lf 132507191877809) (lf 1044923083876270092) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8191210140627843072142) (lf 1144019869408149568) (lf 8707746009480191049784) (lf 8191210140627843072142)) (node (lf 69823216705567) (lf 8855301933377975222302) (lf 69823216705567) (lf 69823216705567)) (node (lf 761883) (lf 127557510103144) (lf 761883) (lf 761883)) (node (lf 14093884496544902398014) (lf 1153052355886694412) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13355835527) (lf 3195187) (lf 801734202898137130) (lf 13355835527)) (node (lf 7315267597) (lf 900825483422728208) (lf 7315267597) (lf 7315267597)) (node (lf 57729796874309) (lf 109963242962996) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876069) (lf 1062965523690389572) (lf 1876069) (lf 1876069))) (node (node (lf 26939175837705) (lf 3309929) (lf 1153012775078117412) (lf 26939175837705)) (node (lf 31339638579237) (lf 105563317338136) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644900102929432590) (lf 113262583201856) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873101) (lf 6789194527430081380360) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 88520954929301) (lf 112163272884252) (lf 8707655929791062081578) (lf 88520954929301)) (node (lf 4362543145) (lf 1144024264971190300) (lf 4362543145) (lf 4362543145)) (node (lf 9003002018649834406036) (lf 950349690724188172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679219) (lf 6272640659568023879692) (lf 7852679219) (lf 7852679219))) (node (node (lf 1351843) (lf 1080987068958376032) (lf 1153049061915164752) (lf 1351843)) (node (lf 12819325087) (lf 9372026940224896368670) (lf 12819325087) (lf 12819325087)) (node (lf 1728715) (lf 1004407181514620964) (lf 1728715) (lf 1728715)) (node (lf 141304358772929) (lf 8707655914397899292686) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 83572078723204) (lf 3195205) (lf 1098975076840013872) (lf 83572078723204)) (node (lf 11476983951) (lf 1080976068271767568) (lf 11476983951) (lf 11476983951)) (node (lf 7969930299079227113608) (lf 7379562420672666271798) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 6051162634893771505672) (lf 15906676901) (lf 15906676901))) (node (node (lf 15944596496403) (lf 3424633) (lf 9002803831672416895012) (lf 15944596496403)) (node (lf 64324987297813) (lf 810734797835190300) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523123217) (lf 116561655005256) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192058063) (lf 8707800026287440527368) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7969714099905612644488) (lf 123156241842216) (lf 1153055656434892842) (lf 7969714099905612644488)) (node (lf 8254873651) (lf 810734797835272222) (lf 8254873651) (lf 8254873651)) (node (lf 2023641) (lf 122606285078542) (lf 2023641) (lf 2023641)) (node (lf 1103514964915290292) (lf 1153014972490792972) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10847144904496058220550) (lf 10200743952) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 106115691323553) (lf 954863182198259752) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832804045) (lf 1062965521677123622) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 1071944682177413140) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 6567779561946705330196) (lf 77978150488493595035746308)) (node (lf 15503515783) (lf 100059182235664) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695649) (lf 864793387331960872) (lf 141300197695649) (lf 141300197695649)) (node (lf 778271) (lf 950357389318963242) (lf 778271) (lf 778271))) (node (node (lf 1138699) (lf 3375433) (lf 1044932980823097394) (lf 1138699)) (node (lf 16040386703) (lf 14227767312) (lf 16040386703) (lf 16040386703)) (node (lf 1663051) (lf 8855301946572114755638) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 7674476113383164837896) (lf 7449944167) (lf 7449944167))) (node (node (lf 46732801155093) (lf 3187075) (lf 8560118002699601379364) (lf 46732801155093)) (node (lf 134702322573477) (lf 102258474024988) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843418185) (lf 8265069198701746569292) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718443) (lf 1153049057083326472) (lf 17114718443) (lf 17114718443))) (node (node (lf 1269787) (lf 548904) (lf 8781478938181588418608) (lf 1269787)) (node (lf 102816351084699) (lf 954849988058611742) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827015) (lf 1004403881503293454) (lf 1827015) (lf 1827015)) (node (lf 8523800631) (lf 7674638245168773726220) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2483101701) (lf 3473689) (lf 1153029266679037972) (lf 2483101701)) (node (lf 57728185999397) (lf 102258474024976) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115941660810297348) (lf 1080973869248479272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345441441) (lf 1004403883784994864) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 42333143965709) (lf 3244369) (lf 1098982773421408318) (lf 42333143965709)) (node (lf 62126769446953) (lf 6641539518842936737816) (lf 62126769446953) (lf 62126769446953)) (node (lf 100344237589254090412032012) (lf 7822284280641524072506) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584161833) (lf 1044923083607834632) (lf 7584161833) (lf 7584161833))) (node (node (lf 7822230218758660702340) (lf 109964249595920) (lf 8781713118765142343716) (lf 7822230218758660702340)) (node (lf 34638307680295) (lf 1080962874132037660) (lf 34638307680295) (lf 34638307680295)) (node (lf 132506252353743) (lf 139651802185806) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 6493920523659648335884) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10551960982613777399830) (lf 13087719478) (lf 9003074054247129382960) (lf 10551960982613777399830)) (node (lf 532509) (lf 9371765731446508404766) (lf 532509) (lf 532509)) (node (lf 5973286937) (lf 122606687879206) (lf 5973286937) (lf 5973286937)) (node (lf 8523833451) (lf 8707745985290935238668) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13221798021) (lf 3326245) (lf 1071946882005975076) (lf 13221798021)) (node (lf 352293) (lf 1080963973643681808) (lf 352293) (lf 352293)) (node (lf 5302198343) (lf 17046683688) (lf 5302198343) (lf 5302198343)) (node (lf 1925351) (lf 1062965522885083192) (lf 1925351) (lf 1925351))) (node (node (lf 13892706443) (lf 3473761) (lf 140753327358060) (lf 13892706443)) (node (lf 133602810945683) (lf 7084360455804573614104) (lf 133602810945683) (lf 133602810945683)) (node (lf 8707854109071898132676) (lf 9372026955618059157562) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846266603) (lf 6789149491433807593480) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282224791) (lf 13087473688) (lf 8560226090190170095654) (lf 12282224791)) (node (lf 35737953558569) (lf 1080966172666970140) (lf 35737953558569) (lf 35737953558569)) (node (lf 1744981) (lf 1004403881100640264) (lf 1744981) (lf 1744981)) (node (lf 141303419347121) (lf 6125057699778824273932) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 123708011454617) (lf 13423370312) (lf 1153049060304551992) (lf 123708011454617)) (node (lf 106115691405471) (lf 109961766567966) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007691) (lf 130856850292846) (lf 1007691) (lf 1007691)) (node (lf 141304358985967) (lf 936836692953399310) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13745036271621) (lf 3506487) (lf 1044928582776586282) (lf 13745036271621)) (node (lf 11879669927) (lf 12885426192) (lf 11879669927) (lf 11879669927)) (node (lf 99135164195684672269221896) (lf 116560312827956) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693637) (lf 1062977069569114216) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035389073414974177288) (lf 3441009) (lf 8560054952304818077732) (lf 10035389073414974177288)) (node (lf 7852171315) (lf 112160387203096) (lf 7852171315) (lf 7852171315)) (node (lf 8191291231262545068174) (lf 123158187999296) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307833233612) (lf 8781442887394336833544) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 88520954912905) (lf 1335324) (lf 8560118005998136262698) (lf 88520954912905)) (node (lf 106115288719513) (lf 954876376337989660) (lf 106115288719513) (lf 106115288719513)) (node (lf 729111) (lf 1004399483322499084) (lf 729111) (lf 729111)) (node (lf 9224480056519836713138) (lf 1153012773467504652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3557105701) (lf 17046683683) (lf 8781713156148537688168) (lf 3557105701)) (node (lf 140200551833759) (lf 900818886352863272) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056347) (lf 1062972118612672548) (lf 2056347) (lf 2056347)) (node (lf 1157564758318907584) (lf 1153035863346249742) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 6494019607249497178132) (lf 1335429)) (node (lf 22542605918217) (lf 112155286536208) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231119008) (lf 1144016568389681192) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1826975) (lf 1004407181917274154) (lf 1826975) (lf 1826975))) (node (node (lf 10403029131) (lf 3375437) (lf 140749435043890) (lf 10403029131)) (node (lf 1071953479747289230) (lf 16107044880) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5302214667) (lf 112162400469046) (lf 5302214667) (lf 5302214667)) (node (lf 6912794663) (lf 720654014831771656) (lf 6912794663) (lf 6912794663))) (node (node (lf 83418980840616371454885892) (lf 3383707) (lf 8560145024297365651492) (lf 83418980840616371454885892)) (node (lf 134702591025301) (lf 113254932480028) (lf 134702591025301) (lf 134702591025301)) (node (lf 62127843418129) (lf 8855446073854818779212) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718415) (lf 6051171644292049518604) (lf 17114718415) (lf 17114718415))) (node (node (lf 3959676955) (lf 954870335466537012) (lf 8560172052492199690288) (lf 3959676955)) (node (lf 1126004372998078618) (lf 1144001175226744862) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1630359) (lf 1062972117136277518) (lf 1630359) (lf 1630359)) (node (lf 17114783927) (lf 9002803818478277361676) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2483200005) (lf 3391773) (lf 1153051256911921172) (lf 2483200005)) (node (lf 57727649128457) (lf 113254932480016) (lf 57727649128457) (lf 57727649128457)) (node (lf 112713432342661) (lf 1080976068271767592) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445746397716005191840) (lf 950373882396278832) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 9463480452) (lf 3424597) (lf 140750643003460) (lf 9463480452)) (node (lf 16107700401) (lf 9371657641756916432920) (lf 16107700401) (lf 16107700401)) (node (lf 130305886871749) (lf 9371810782835944980538) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789404873) (lf 140748226887688) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2080579607) (lf 1597456) (lf 1153055656032239652) (lf 2080579607)) (node (lf 105015777091763) (lf 864791188308672540) (lf 105015777091763) (lf 105015777091763)) (node (lf 132506252353737) (lf 131956428636256) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107241) (lf 747685508469276684) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88521357615247) (lf 13087752250) (lf 9002839868166017318962) (lf 88521357615247)) (node (lf 35738356244511) (lf 8264979101420431556638) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368537) (lf 122607358967856) (lf 14564368537) (lf 14564368537)) (node (lf 17114816699) (lf 8781587004781436207116) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 828753601639153702) (lf 2617368583)) (node (lf 892971) (lf 900822184887795728) (lf 892971) (lf 892971)) (node (lf 15503794375) (lf 8855256909476329340980) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 1004417078864248894) (lf 1990891) (lf 1990891))) (node (node (lf 927828394254614662) (lf 3162467) (lf 6494001601647080685604) (lf 927828394254614662)) (node (lf 6863008549520194945170) (lf 7084369463003828371480) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8707854107422429315212) (lf 8265042170506912530496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 1153012773199069192) (lf 16040943819) (lf 16040943819))) (node (node (lf 13745439023113) (lf 107214463729692) (lf 1153055656166457382) (lf 13745439023113)) (node (lf 3825655849) (lf 927847081589604380) (lf 3825655849) (lf 3825655849)) (node (lf 102762974726248130400632852) (lf 1004417075240370184) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132506789224625) (lf 7010501415318493364236) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 123158188531870) (lf 13691805772) (lf 1153035866567475262) (lf 123158188531870)) (node (lf 140200686117047) (lf 9371873817837565493278) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827037) (lf 17181696160) (lf 1827037) (lf 1827037)) (node (lf 9445881521099734106334) (lf 140748226936846) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 40134926082057) (lf 3375425) (lf 828759099197292592) (lf 40134926082057)) (node (lf 12819243175) (lf 954873077803057168) (lf 12819243175) (lf 12819243175)) (node (lf 110514274869385) (lf 139650057355316) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778560549) (lf 1099008065611399276) (lf 6778560549) (lf 6778560549))) (node (node (lf 3422724115) (lf 3178869) (lf 6789194542823244169252) (lf 3422724115)) (node (lf 3825639461) (lf 8855392002071987912728) (lf 3825639461) (lf 3825639461)) (node (lf 1712209) (lf 7822338331533634011208) (lf 1712209) (lf 1712209)) (node (lf 69826438324303) (lf 8560117987306438590472) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 119307280490633) (lf 10940039198) (lf 1153029268155433002) (lf 119307280490633)) (node (lf 101717040857240) (lf 1080980466318344220) (lf 101717040857240) (lf 101717040857240)) (node (lf 974919) (lf 950367282910494732) (lf 974919) (lf 974919)) (node (lf 7852433461) (lf 7010528436916257636364) (lf 7852433461) (lf 7852433461))) (node (node (lf 125356406513826) (lf 711652306021711888) (lf 1153052362329145452) (lf 125356406513826)) (node (lf 4362592313) (lf 1080962874132037672) (lf 4362592313) (lf 4362592313)) (node (lf 6510321741) (lf 950352991003951142) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 765699907515662356) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597575) (lf 3490065) (lf 8707655917696434176020) (lf 1597575)) (node (lf 57727649128487) (lf 139646432673808) (lf 57727649128487) (lf 57727649128487)) (node (lf 565315) (lf 954868679756480552) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 1044951123436044330) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11476787339) (lf 3490125) (lf 1062950677867495480) (lf 11476787339)) (node (lf 1450033) (lf 810731499300290584) (lf 1450033) (lf 1450033)) (node (lf 15772278987) (lf 116560447045686) (lf 15772278987) (lf 15772278987)) (node (lf 15638257831) (lf 7674512142180183867400) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136283283) (lf 3506559) (lf 8560172045895129923620) (lf 117110136283283)) (node (lf 1098979476296319124) (lf 327708) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 62128917192721) (lf 8265096221399022469198) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946257) (lf 7010402336126691033100) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12550627475) (lf 12080144436) (lf 8707800048277673082928) (lf 12550627475)) (node (lf 4362559541) (lf 98966650126366) (lf 4362559541) (lf 4362559541)) (node (lf 6510288981) (lf 950352989795991572) (lf 6510288981) (lf 6510288981)) (node (lf 7852597305) (lf 7674674273965792755724) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 10000343173) (lf 3408159) (lf 792723705108496420) (lf 10000343173)) (node (lf 12550758539) (lf 327696) (lf 12550758539) (lf 12550758539)) (node (lf 117111747289221) (lf 1080977167783411752) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 1062965522348212272) (lf 876647) (lf 876647))) (node (node (lf 112159649513604) (lf 3490135) (lf 1098992669026058320) (lf 112159649513604)) (node (lf 92487031319406406334308386) (lf 864774695634141208) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912724033677) (lf 8855364999165921312826) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080992019110461640) (lf 6789140484234552836104) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3691241495) (lf 878301993096364056) (lf 7674638259462424887334) (lf 3691241495)) (node (lf 7010591510958326464662) (lf 1008906378532012060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1080987069898670284) (lf 116009215262728) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 141303419363561) (lf 855771899526365196) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 8191075032088930599054) (lf 12886237248) (lf 1153051258925187122) (lf 8191075032088930599054)) (node (lf 69823350956063) (lf 7379562407478526738462) (lf 69823350956063) (lf 69823350956063)) (node (lf 761939) (lf 116011631378500) (lf 761939) (lf 761939)) (node (lf 2089087) (lf 8781713105571002810380) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355786375) (lf 3260715) (lf 1071947981517602854) (lf 13355786375)) (node (lf 7315267621) (lf 1080966172666970128) (lf 7315267621) (lf 7315267621)) (node (lf 8486430125394151096454) (lf 7822284277342989189172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990819) (lf 1071979319612260414) (lf 1990819) (lf 1990819))) (node (node (lf 26939175854089) (lf 3342691) (lf 8560036937906308562980) (lf 26939175854089)) (node (lf 8929061901273685835922) (lf 7084387477402337886232) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100949364644900102929465414) (lf 112163071557696) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 8560054936911655288840) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10330573028832560988180) (lf 107214866432028) (lf 7231916403891613597738) (lf 10330573028832560988180)) (node (lf 3825639465) (lf 954873077803057180) (lf 3825639465) (lf 3825639465)) (node (lf 134704470204565) (lf 1004380791624548364) (lf 134704470204565) (lf 134704470204565)) (node (lf 8892402629997261095088) (lf 8781388846397831544844) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 319523) (lf 1080980471888609364) (lf 1153051260133146692) (lf 319523)) (node (lf 12819325111) (lf 123155906297886) (lf 12819325111) (lf 12819325111)) (node (lf 1810587) (lf 950356289404665892) (lf 1810587) (lf 1810587)) (node (lf 9408965512754617893054) (lf 1153014972625010702) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760605869319544422404) (lf 3522881) (lf 1044931881311469616) (lf 79791760605869319544422404)) (node (lf 16040583345) (lf 1144024264971190288) (lf 16040583345) (lf 16040583345)) (node (lf 128107668971721) (lf 8855274924974350483510) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241445) (lf 140753864646772) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013756563) (lf 3252619) (lf 8560081973902582349860) (lf 12013756563)) (node (lf 3557072917) (lf 131951596797976) (lf 3557072917) (lf 3557072917)) (node (lf 44535523155985) (lf 8265069196502723313736) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192090831) (lf 7674728314962298044424) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 119309428072601) (lf 109962102112296) (lf 1153049059365027882) (lf 119309428072601)) (node (lf 4228341811) (lf 16107044892) (lf 4228341811) (lf 4228341811)) (node (lf 1777875) (lf 1098994316951322636) (lf 1777875) (lf 1777875)) (node (lf 134706416615636) (lf 8707628891700623392780) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1368103) (lf 954846689523597328) (lf 1368103) (lf 1368103)) (node (lf 106115691389105) (lf 864791188308672552) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241755165) (lf 1004403883113906214) (lf 6241755165) (lf 6241755165)) (node (lf 3293443) (lf 936836693356052500) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597587) (lf 3293461) (lf 1153019371074240532) (lf 1597587)) (node (lf 31339370061861) (lf 10603446288) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663171) (lf 1144019866924613672) (lf 1663171) (lf 1663171)) (node (lf 123709890896033) (lf 1071979318270083114) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7453250302387237781643) (lf 3440975) (lf 936853186835775550) (lf 7453250302387237781643)) (node (lf 4362477585) (lf 900803493189877784) (lf 4362477585) (lf 4362477585)) (node (lf 59928820162629) (lf 9371954895824997842998) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 765699906710355976) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136283269) (lf 13086556176) (lf 8781587017975575740452) (lf 117110136283269)) (node (lf 1499191) (lf 864790088797028380) (lf 1499191) (lf 1499191)) (node (lf 123709085573325) (lf 8855446074954330406990) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856716849) (lf 1152999579327774732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10478164980977407000588) (lf 1080971125167358006) (lf 8781695110963702595632) (lf 10478164980977407000588)) (node (lf 3959857181) (lf 7822239229252087496734) (lf 3959857181) (lf 3959857181)) (node (lf 6510288969) (lf 140751649538068) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338057388088) (lf 1153022669072302092) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 11074117765) (lf 3522847) (lf 882795697656070180) (lf 11074117765)) (node (lf 3288686629) (lf 837769590141796368) (lf 3288686629) (lf 3288686629)) (node (lf 8412634141899923931268) (lf 1144030862041055272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 140752455073840) (lf 1925349) (lf 1925349))) (node (node (lf 17043571204103) (lf 3318163) (lf 1099005863165591656) (lf 17043571204103)) (node (lf 100617462112403) (lf 10200875032) (lf 100617462112403) (lf 100617462112403)) (node (lf 130306960629957) (lf 8855446063959214129210) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 8707601867903835865096) (lf 1925227) (lf 1925227))) (node (node (lf 12282175639) (lf 1008913529116033048) (lf 1153018272770555942) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 918836583665713180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1745107) (lf 950352988990685192) (lf 1745107) (lf 1745107)) (node (lf 141303419347177) (lf 1062937482385784844) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8191210140077751713934) (lf 918844288233209928) (lf 1153029269094957112) (lf 8191210140077751713934)) (node (lf 69823216672799) (lf 105563719991326) (lf 69823216672799) (lf 69823216672799)) (node (lf 778267) (lf 127558315409512) (lf 778267) (lf 778267)) (node (lf 14093884496544365527102) (lf 1153055654421626892) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11208417415) (lf 3227955) (lf 828755800662409258) (lf 11208417415)) (node (lf 303117) (lf 918839882200645648) (lf 303117) (lf 303117)) (node (lf 44535120437257) (lf 112162266251316) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726437) (lf 140751649931332) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361882121) (lf 3342697) (lf 6494019616045590200356) (lf 44531361882121)) (node (lf 31339638579221) (lf 7822320290746845429784) (lf 31339638579221) (lf 31339638579221)) (node (lf 100949364644899552838074382) (lf 9371873836529263165504) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057823949) (lf 7231916385199915925512) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 84122774184073) (lf 116559171977244) (lf 8781442906086034505770) (lf 84122774184073)) (node (lf 4362543129) (lf 927853678659469340) (lf 4362543129) (lf 4362543129)) (node (lf 9002984002601856041108) (lf 1004392886252634124) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896691) (lf 6494001588452941152268) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368227) (lf 15033983072) (lf 8781713142954398154832) (lf 1368227)) (node (lf 17114325179) (lf 139648580960286) (lf 17114325179) (lf 17114325179)) (node (lf 2056403) (lf 1004410480049553444) (lf 2056403) (lf 2056403)) (node (lf 141303419248833) (lf 7674674275065304383502) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 900803497552822404) (lf 3227973) (lf 140749300826160) (lf 900803497552822404)) (node (lf 16040419495) (lf 13690830864) (lf 16040419495) (lf 16040419495)) (node (lf 8560226109437932765320) (lf 7527136373262611120182) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 6124949611188743929864) (lf 16443547845) (lf 16443547845))) (node (node (lf 46731190509587) (lf 3449251) (lf 1153018272636338212) (lf 46731190509587)) (node (lf 101716973740197) (lf 10603446300) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192783) (lf 8855446071655795523656) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 8781587002582412951560) (lf 16175194343) (lf 16175194343))) (node (node (lf 7969822190145161576596) (lf 123158389325864) (lf 7010591507102250238000) (lf 7969822190145161576596)) (node (lf 105015911276715) (lf 837756396002148382) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777815) (lf 1004392886386851854) (lf 1777815) (lf 1777815)) (node (lf 134705476960436) (lf 6567833600744187363340) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 88859811120682653817520134) (lf 1143997876691730448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197744817) (lf 1008906378532012072) (lf 141300197744817) (lf 141300197744817)) (node (lf 123160135106764) (lf 1071979318001647654) (lf 123160135106764) (lf 123160135106764)) (node (lf 3514795) (lf 1098966279941685268) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p37689 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9e477f86c30d1a000a31bc08b009e18dc11a4e8781723bac2218f010eba1fb475d82eb1a9a3bd40ea826b04ce09b47498ec91dfe0c9c027868d056e49cc10044438fda3aec221865d0cd2199477e8efb0e8649e49614d4f84ce09cc94e8ed4890b1a1c77d8e9704963bf2221d2cb0886353c77d8d4d1dea02e477587ed1d76075417182471daa09ac1338e931d92013c1938211090a4b140f44d4f8e863c0c15740038402000c11a4d4da5861fb475d82691dc102e605c92ae83f7026c2f440b9a5664b1c74387ed1d7635346a78261048e3bf476a838707124afc9638e8724ee3bb43f68ebb03aa024405982ef0046010477b866f04ce07ec7648849041a4b3a05ac0b5001602e2781cea508123c0a74bc7431d2d4b460f192d0a5a719fc3bc524b8af615f492552d181e60c2440d52b58bf215720fdc7ed1d76099c1348ec91dea08340fd5277a55e4ad493b52cf920e21040f45277a5964abc93b82aea5971fb49658eba8c6f18dc10052cd8ce61de2965c2611df912c62f491f7096202da964c1e306061d8c1694883917e220a963c7ed04be3aea962d28f10814b0e3f68ebb048e3b5293ec67124f94b0605b92bf896613142f452bd8cf21de295dc44f09054ae607992b7807a048295ac4051e054ace0f187ed1d76097c12382611d0e3b5477e92b181221b2c11e529388a20082213c4170a92109a74bc6712525110e33c87ed1d76008c019802f00563bdc74b8e870836155c22152af8fda3aec770c2531dc14ab62d68592a55719c435a52a98e5e1ada030c06104114a9e36286e0a54b06640cb8020a5470f141c552a189a6033a94fc90f11f14a763618efea537065c1c7529983ae0c8c15b47ef8fde001a94bc67d0dc107ee0eb832503f607e4346804f1dfe0a1474948f191e2242446d528b8836110e26184428853105c335854908514a2625f84af0bd11fb63f68ee103ba4a2c94481f0a5171fb49458ee090b7241c42d529582b22006400882a91eb178c266410f8ee2043c3fcc7f911e9316e62d86ab17dd4a4e34b86b480bb01742c952918836110a479c0610b2521ee47088f290a7214c483887aa51f241c424528d83ba011c34181f291af1a4435a47fd8c761ff446b528b8cfa096c77e5289807e096474344e3883a0174271869908ad4a1e36386c90bd107d60ee86810ec607d400682d2a5031d8c3bc47eda5023b543f68f010d024a1c74382651dfa3c0c36587470dc11fd63fa8860a50f1fb478092858d0249fe0ee927ea5031fb4780868103ba4a02941c1dd03e14a061268e8724ff00fc0f852778e8e3c0a93ac41b008e1a0c21f52718836011c34184408fdb1fb4776927524e1207e0eb81fa8ff31fe440f527583ba19dc0f8803f24ee49d474352778cee07740f8803f1d0e49dc93c824d1da949f6371927b8c8e1ad293cc6cb0dc149de743874324eb099477e527390962176484885ca4e31e5c77d48ef808607b60ee81ec89a315fc19f44cb89a2174c26548cf8b6a120a405c80b10ff23dc43f481b8ec60b523f6c1dd24de3bdc4778023007e010c7438e970fda07bc16c82ff061a3bac78081db01de1d742a4819d021e49c440d47ed80863a5c01f8e870046003420b81dd0c82197433b867d0d0207ac77d8efd1e0212942a4842910f61fb442488cf24e6094476a527384da09ac1338eff1d263b243608687009e075c31d82010eba0c7c1698eea91df49bc77b81dd03da07c416c830b05fe0c3432e8e971dd63c04077854903b61d743b888ef24e31fb442d82bb06f60ddc76a82691de949be0ee80470d0607c2936c6d5013a08f2374c5f90b5618b2372c6e50c7e1ba2935c81124d3243c41a52678aea20e447f88b4a4c31d8c92fc3070ef929b6536926124be141c2788a8294db499c92f8a7309ea29b2933d26719e613dc67c52678a1e140c676526586ba0d2c1af8ab2959f0d3c1b08acea4c7470c1f791cea4c3145428484fd1a1147ce8f991eca4bf29e453e84fb14d54976026868b03f947ce8f8871523e5496e04e85e8a4b31d8c3398776a4af1e0c92ac79f24a70fd4928c8fd11fe21ca925c6090c4e18943e785e309c92f169258b830d4e2f12927c901249b23ac446524b8d561a945c546bd8e961aee35e863d0d75492610b820b1d79491e304851f0922139a922c60b2449490e04880aea48338b47158592a47f1ecc3d8865aa47b48440df86cf83260082242c68b03fd11fe242857b08fd1b3636786cd0bd148ee2da8180a47316d40c15237918648d648588ac813f064c04f52338bea15340cf88af246323fc418522f8be2067c30a922d905e242c461522b8912129a451c49909d91ffe3ff88a28adb15cc2b687bca453182c22684910a3a139a913c6090a46489622684eaa4471134304852309cd48863d787d2a43f182429485fb0c55487624884c6a43718343c787af0fae48661428390a42f3b1476e821b1dc548560ac9213906a243c410438d8c0e063c3d481a9030b1ef441e88cb122d05ee0c2857f02f50e2e1c685e7071548460a08191037d483e33986b2a41b0e9c1cc8b44a417181c0c49202a41306540dc42b385660ca2903c4170a22142c21252058b520d443ce5203876647fa900c6010b2e17b430b51ff826e069a8fec6010a2e168c30d51fb8bde180428691f98b46184a8fbc08f012617a28fac0f305a5) (ReplayFast.packedGroup 6 0x4f269e48158a44b1c1491253e78f3e23e4486c90f0c0a24343de53d78c1a1c0c9eb53e59d921e7a9f1ce2f226e01842c953e18f5218141dd87870f793bfe2f887a903160ef477f85670aca06129e0c06d27814f7e2d087a9077a3bfa9eec34f27b71e143cf53d98d5601b4211846c909b183c1f3884ca7af0fa43e953d581d208ac07352258c1e0334912454d8a7a15329e9c559260210c437153d1820617d49e7c76f1e054f360828f02a79701b4076536d8c0e4db241ac60707ea21bc439890f11fe20d447e81a7279315cc3cf53c7854e1a9c472872aa78b0d741fa53c382e63b8a9e0d3a901d6204e44588ff10254e162fb9384a77f1cb447e88ff11cd4e7e0ee831483e30c540f88316a6ff0edc3c1835d0c0e04bc2d4939f26fd1fde00388bf0fed4e661ed9398a77b17c40c4932b8c0e4caa9ddc12f02ad4ee60348158a3ff181c1df91fea6df18349b753b784623b0a9dac53d01f6153a0f8c04303e14c4e2269312a767493441353b18f3e1bb49d3d3a71201206643c88189137243c44d415b806a02ba0a9c15b0ace054a415c82b0c06136c43c88a4a62b18240e19314a75f14042f8860109124eac4088815121e23ac44d88c709b2158c30a53ad8a7a166c085876f0bea153a980c53f26014eae05384f701d1218629f8860a7531aac2d2806d088e13f423553a78e5623a647588e8a7330af49cc520987b2051c30781d32411218e431890f274b21bc1fa53518b3a4d429d1c27d067d4e8601c831ca42f44e41189216a73f243c43788f910420fd43cf822f02b14e762929244a73704c4195821d02b14e661b28d4e8abb14fc2ae53978e1e489a9cac3db032a486c9c553938f524e461de81858c0a06129bec5a926f948c62fb80a7104a48c40cf538fa6d61e729c6c11f022e00829c5c60f028e06540df53898d4a11aa9c3c58f0b1a0cea9c2c0a7033d21563c7860d10a94e0e24885e890ab0f6c42a87af26961f5a9c0c79d05f6055a76ac5a124021dbc76a537f906a24340d385cb0f794df60ab84430f394dee1e186090fba2152417c82f121623ea19cc38b04ce0cde19b859106714de62fa8105025e3c0a9bbc7db081d06160c281a6a6eb04fc9b9c5af02fd4dc62ea85d7071d4b3e30792cea6df0f6c42a536d834e3a4e74983f4a5c7175c2e792e2a6d748d447d53698ede1e7299ac367030605fc01b9334a6cf00d4059529fa53e0ca29b2c90f10c54d8e383935ca53f4a7c4315361a5ba23e29afc4471167243c4598574a6bb1e243c6865aa6b7172c96b53598c1214bc2d8862aa6af0b8c81d487790f221da9aac915114323ac450535380d605629a8c10502ad0ace3c2834505654d3e2d085f10c2d4d3630087850f520eec3de92df0c2d486690c9306a6971c0c3f553498c1e0f84904455d823a15729a3c5a5268b1a943cf5341a47e4d02309c59f0a22184a9a1c5430bd14d061eb838f07220b2c96a533f8d2e1ada99ec5fb0a5a18aa99dc06b02a94ce61e8840ea66f19dc0f7532f8c1e4cba99ac60f079a4cd402881bca66b183c1e692e511a2064401053338b3e144c30a53318b121644997c3c724114cb62f892c6a5e321bc43a890f119620d446492f1034d4ad629f92b4a6574b1c09788cd034e20fe43c883ea6530be4882532790720ca4432c8ff10c94c962f885a3258e055c991c8c5264323fc412531f8aea208448788b2a63b0f74158838ea63721bc43a890f119620d446481a70b7a185a743ce8712194c6630783dd24114c5e307931587ba241a989c70109c94c4630683d50372179c3e852e7a5ce20d2987c5a30c02063c97b81a6a61b1eb43d5865aa617150c3d58766a61319c435b53078c1a1ebc1f087d6a60b14fc2fe855ca60714fc2ae53018856156297fc6710dc14bf629f8558a5f7232c46452f99dc2208a97bd21302ad4bd609792b2810b18341f487030fa9020e041800901094aa6348867125514bce375872aa5e3159c30b52ef8e0e1c2c32d52ed84fe0e2a975c2bd07154ba615e838e8df71bd437d865a9dff181477f52e7921e2302972c60f079a4b8e0a381b89dff185c460890f106a243477f4f038b3a14f478152e19192232c43a52df91824b76487890ca5b70af419d52d98c0a1e1c1da87bca53b042c94e52d78c0a1e1c1df87bca5ab08e432d52cf87b2051c90452cb840a0d02963c5a30c2d4b0e2268482a567181c1d7818f034d4abe053806b1cf522b6456888992162222457c8ff115d4a762fa92778a7a165c2a7923724013c0e2a781571e0322b448588229dff069c2b987bc9dfb0f7c3e84eeb827e05fa41ec8cb10793b86485882e9dab1e74764c8c91196240a749c8351d0f243c4374d4f827e1e3c19d4d4d906a243c416490782764822374c6090dd123460c981b890c317f4215855a90bf0d7c2d48158909301d442489071005215e34f869d0b2521563d7884d8f1e1f42030c1df0d3e018231bc64f0ca603dc16a40038fda3aec0018ee0890b00f405b444392060bae4658828817319cc35a40059dea02e41bb8eea8007353477a80b91dd60ddc05c8eeb08863c043ae87ed1d7619b417581d51d0e3b540018ec904e609c46a78eff1d26022c11a885511ee217c46882bb000a121431d40039d0e3b5405c8eeb08863c043ae87ed1d760bac6a68ef503aa0c9c15b886111c2213442b86371d26)) (q (ReplayFast.packedGroup 6 0x525e09780c102aa5256990922ea92716440dc5491828e0f8c0dc548f888e0304917888b08d5523621080fb0ab5522e2b88158a913178c26754878f1e0f9c3eb5435831e50d2a3dc78328f552161f494838f5e1f42a40c8a110754ed63b493b4a8ff0d640ab947d8ae61e72a3dc6ed0f7551e601d803509954e8601b93a0a8ef17dc7708891033e17242535475807a02baa39c4930cb551c69d6876f271d51be2e387baa8db172c3de546b846e0e42a34d26925ba4d6e9ad91fea4ef16ac93b5467892e1bdc27254658f061eeaa31d45508864f6aa30c195037d517e01b807ea8bb0064090545b8c921ddaa24c70f09d148be41c889f245d4b5e1df944925ad5166009807ea7d71e0c3de46cd8ed24faa270c6cd09c2126a9edc35127b5515e24a84c8a8ab04c41a88158a8a7111c26c5451807610f2a27c57f037d513633c86e0a897023405b524982924922a24c917107a06aaa23c12f03120692a22c70509d1510e91b854aa88317c430b8189118249a40d24d4d9a9a0692a1fd2351186185aa17c5ed0ede50baa1ec54d246a230c30a45cd8b9a245a3ffc7ff11d94e262239388a877050401054398bca13b2a1bc67f087d4dae9b5854a8eff1244272477b8efe19043bd54358f520ee40c2543389121362a18c5c909b150be30a92370a9d50b60a080f8915b22b4233534f8bee04149a88423269d50ae3fb88b8a8531e3c3e854278cea10faa08d4110f315096368823ca82b3b2415c54118ade11929f1d26911820ae29efc56f0f3d4f6624484d6a7a717c4a0f53c1857a0cda9cdc045087d4d3e780854c895712ac2f4534d889a11ea999c34d28214c9601b803b0ab54c6e0a4931380ae164a978c76901f6157a93bc5f90c554976021855ea493050c010523d9c624f8a919c34d273548be3019414a43714fc9e94acf89fa4f02487c6012649242e300931a9213180497848ff8c1e48f247ec53d246523de300922e91d7063c9ef48e38b324f62470c5ed24ed237e2d0934c91ab0f5c90d438d877a0e32469c5252625232e3009332917f18049a747c386ba2b3a30dc21524910aee10e925c8353181c0d441f983ae07e215cc6010c35076e0ed82b8856f076c15b42b583b60aea11ac1db056907f60eb81fc8403075c10041d983b208d2212c4170849154629e855089b3180c26c454f8a7a153a2a5c53d0a95186630086188f7b18143de41ad8c0e06b20d2c607034906ae30381aa8f7f18143df47bb8c0a1eea26fc6050f85137630184de89b7180c26e44d78c06135a0f4c60309b507560ea81e88b9b232c2e647fb91961fea40bc8cb102d1fc647b87f08fdf24243f7487d921221f2421c909108522564758894902b23ac40a457591fe15d245ec8ff11f922d648588b49123242c44848b7921e22da436c86d11c522ee43688de910b21b444248a9917e22a2406c8bf1019201e45f8806903b238440e463b91a618ea45cc8d50c75173645e85cc916f22e42e648b5917617322bac8b50ae91fee45b8574800f1fec00347f38fe6001a3f8c7f1000d4e463d4818f2721508e34581ff83ae07fa309c6010c25508609b81a78c0e069aa0fc5a30c2b180430a541d80320b52980c5ad0bfa4c02a0dc13b03711f0630287c0a40b1e1490252038c0e480a912c5252449234630788d0920f183c4834429806210a2930c68124c1206e0f1881a83eb0c1c0fa52218c1a4882451c60b114507ce0ee81f28877106c21d4441883611023b3c5430ecd03e62a280f883df07740f7420983be0822318c6090c6118be304862e8c5b1824316462b8c1218aa2b0c53f0ac1156e29f855a8abf14fc2af449b883e126a21ec41b087910fe20d843e89cf182c27346338c1218ca22bc41d08ad08f60f0823c89d3182c27444e58c161392275c60b09d513b630584ec8faf18343eb47cf8c1a1f3a3e9c60d0fa53aee3f68eba85ab078c16a42d783c60b5a169c1e305a50b3e0f182ce85a3078c16851f583c647d20dec60f037906de30781b68373183c0dc41bb8c1e06ea3e8c60d0fa11f5630687d49dfb16c477e538b87b24e2a985c78926154ac60f092b0a4db0784936521f8b62487a908c60f24214f6628493d8a833051c1f181bf8c1e06faa0bc44f0b2550560d285c909b1504e00a8126a82304c48fcc5a30c02056499191f8a81f168c94a9200a80b12442665295a52a2332987c12f261d4f3e9b0879ca79300d403e533d8c921ad2996c107279d11a63558468a58f182c22685929c77152471d4efd8c1217ec294862c91930aa439548979196225a446c60926792226223922b08ce222444846b78cee1ada414c60d0f5e3bf2412c601258e232446288cb11fe240c41293c88ab3180499644698a7e01bc2d48361280a15cc2b78159104e20a447588cb111a240c23487a108421da42ac540d857a4dc29e4c5a906c201bc35593c8a81704ec9a446178c02185aa04c58f0905501e1a787850f39501629f85a906c21aaca01879f0ae2240448188eb11962234414846902a6108407d855aa80716a41b0806f0d5650060ac93ff88861e7a9fec49127f717ec28f84c6a7f3070c96753f7a4de0c4a9fac6090386241a9bac365023a4dd29f9c607025e069a9f8c5110e554cde0ee9336a7df4c840ac53ed9d0e0fd29f5c0fb26054fa62b38834911723fc4454879a646054a419c8791065) (q (ReplayFast.packedGroup 6 0x4f9430b5617803204a2b0ad1f72ba602ba490c94f014a2482b09c67d03dd584601e8128ac1f17e42d5862eac1b1a4c3c94ad58f6e2b52b05c5a10c2d58260f485b90c29581e07d95d8ac0b1f4c3ea878d2619580e2bf92fcac0317bc30a55ff816a3d12afec041289557ee2d1851300d60ae49919454aaf3010c2b055778086011c2ad5539826e1e142d083bf2af25056a9c86168d9b22f499086cca68b16842889415268921862d6930110c21da407d9576abf31b6c62f55f79076228441c86072bed4ece2d486a500d605649d9846cabef030422385752beb170426c55f38e1e4882af8c5a902ad545e2d495168d9b16a43669204abdf171c26b46cd8d9a055aaf6c5ab0bf257943b191f52bcd55de3c29576abd71d8c95e55e38b5617e497e95e3260557a60ca81caabcf1de433f855aabcb4c0c97e80f32bc7011409055e18baa175c1c855df8e061f543e9857d0f1a17542ad93030cfe4c326a4c60302621e142d4844700d6569c6a4931eabbb126401055db89d613a42c785e5037d57662d68860abaf143c0538f86abab16b424155d3807a01042ad46cfab7a06f40dd81450d9d57469ae87d4ab9f00fcac653638fa24d8c3e951f98a2647e2ae6c5a30c2d572e3d783c90fb61f42ae4c7a92ad1571e2f184c6ab8b0f1c0ca838eab8706540dd55c18afe163c24055bfa40a3b242ac55a1ab7e0b94ad055bf9fe60bdc81c541f850a06fa973d2e7283d4e0630b88c5117a4c849c055bd832205040dc454f8bda153aaddc787065150b60c8942cab730f1c0dd48dd8d5a01d440388dcab6f04c448755a58ed24df2a38c59b28e15386a70883885670accad294b0ab6b178c3e9543b828a50eaad9c59b0b4a2b7aad8c3c5082156b63ee95acab5f1e143c18b3aab5b56b4317857d0afe4c423fdc7fb0f3d56b62eb85d507aa524c1ea87d0ab570f440de535f8c064d7aabac5fb2ae94f362fa8131279956a62d8852f0c65569e2d4806b28a94e3e9c7854a856704dc15955a5907a219aad1c3d30fa956861718fea85670ee41595497888e525aacfc7850f06328aacad59519855676ace8253048e097c7b4559dab3a3d2c12690deab3b090412c8f48ab373e3c1269160a8270024a0955998086565e34081f2ab2b0ee45ec55918b42564297bc12f25ee4fca8fcc06b23f1525e0359496ab2716ec30b55918b3616a4576447188ee11c42c9558f8d2a1a4c2c9477d8d021df2994c24704a6458a8dcd1b905ce4ca28dcd1b9225d55a6ab48614ab1b19f40f9558b8f061e1452554a18bda5282ac4cc9717a60efc69655878ede17cca50558588461532ac1c76f147956063c18785193155fe3ce957d9d92185256ac7830f0a2b52abdc5270c6155e62de85bb030946e617191b8aaef04c49be55758a5a18c2ab9c5b10c5d55c63b78af0a6c348149b093e0a79f1e149e793e0aadf3c3474780dd1f8555b628b861891ef168447b556b8206243aa06c3c328194e4e3c1812f03124e4aab4c90d118148de91b93acaacf0d84095c06902a50496095800d0249559628680a711ed558e066922886730f0c1b18338aac3529caafd21323fd55760818359121d556e01f80aeaab301a40755557812e0082aaac0cd09d9554e1e683632aa34e2c15e833704fa0e2aaa7c6cb252d55363a4862aaa97149c382875aaa931e3ca955547a902136aaa2c7df2a45550e38187d2aa83174c315553f86b23b52a9ec7630ef94ee61b093b8aa774804a9cd469118154de1949365104154d629084e8aa6701549e45531883e17a2a97c237004154b63408776aa571c0c3ea55298fb60f24a93c7032441549603680eaaa470ab4a90c3c50819547e2f68614aa3b4b9c900551b87a61f4aa8cc591037d545e03586a528c554561dc818f118249a4a1052db8afe15f41e192daaa27219c432883d26b7244c9ad5511807e07caa87c7830f3954367649204aa170f4c3e8550980d20d848fc4339857a0ce420648b99172220c2125507857a54163d7838ea95b0304a5681e8aa0708e41c855018342072aa7fc0c101cd4cce06081a4a31308848c4519380d24cca80cd1930a92406221fc67b087d53f63e787d10dd60eaca7a84daa3ff06248ff54fb8312069aa7cc4570b2550d609b9434a9ef0304a2954f5914a20fc0d447fb8ff6240aa79d269113652d6a5a81a4a9e311540659246a9df4eac38c84a8a9db19cc90794eb8c921de2a74c83f120948b69168616a9cf1d843bc54e5811a02baa71c3450f39538645e879ca9bf1ebc3eb54dd81f60602a6dc13f0305536622684e4a9af1a9c1ab87a0a82322f44459410a9ab122445b54d38afa16440be54d1808210f2a67c59102fd53362f284cca87f19fc220543d8bda165c28284232879153ea1f854ea997110433d84cca99306fca63c0c501920082a62c797212d50ae35593dc891b1484248944489171234245942aa43b148490e54c3a5ce1852a60c57b0b1e0602a5fc49109d952f63419290a9770c4c92c831ca97316440c154b78276060aa5ac57109b152ce27993d8a9630ee40c79420a95f1bb426d81e90ae252b62e481a4a95710843b492fca95316342765477814e51daa53c13106a24d42a52c3e70371528e21084a6905704bc060882b02ad52869c7854ea93f010421f549d8c0a04c43c387fb122e1eeaa4dc70509c9526626b93550f75) (ReplayFast.packedGroup 6 0x93c1268aa99b46356cb768dc2943b09c4b484817852e182c30686090b16183c2bc8bb517622eac5d78a1d049e093427f86ed0e5223b497d881723fa2aa41b48d5f0812060c6bdc06501d9357e30586091cca39ccb1a8d7a9a77176c2ec83ab04660e442c4858b183e2dfc6c7833f06820bfcb4c8295048e093c1268de71abe5b347228d3aad3318343048247049e379c39a96989b1f5b3c2ed85d9075608cc1c882711aae0de45d44d7f8c16183c1de8bb90dda2ef25d4c60b0c1e29365d48ca5018229326abc247049e09346bf8d8f2dda355ab7ec24d1ab537b66f68d6cadaf0c141c74dfb84ce1a826f6c2651ca9374636b865a857736bc1298da283af075c15d4d558bb6176417f8d51adae0e3a69ecd3b0e9a38046f6820f1aa934ee69e8dd11bc6087469d4d3d9bf634f41088d509bf7083c1148dfaadf7015403e56c389861b9a713ce271b5d5adeb5b96c2adf3176c2ec838f04f60e4ab7bc60d0c125bda718c2531c615bde3f28e3f9c7e094c6f656f5874e2c5ab79ce011c7e082c10a82171cd737b46aa96db1cd55bc60f0823d0ca20082b77ce25049e39cab75d6eb1caa4ac470782471bba5bb601f89d0add7093c1308e0f1bba5ba6048823d007e18fc94156e78cee49fab72c75d0569359eb728d6704a6357ab72c25f04b23762b71d53912915b86304860f18e55b3eb6783ed2d095b7e33986b8ad8b5b1471f56dd831e4fcab6dc6772db15a36304858b0c1e15e4b4656d980724a0ab6bc26907255b56422880700e15b4e32386e2ada349bc26456cf9b9e0fb4b5356cd8e860abab65c4d514c15adeb5b8d510442378ab5bc2232d6d5b2634b8d46ad8f1a6c1044e279b46082c1118da72d7636fa6edc60b0c1211e429c4d478e7e4aaa6a2cd471bb637641128d449bb708ac10f8d3a9a8f389c6ed82211a8d5b16726822d1cd528065008a07142e54e450942078c96081c01056c39bb235141148e34ad831a5c10456bf8b0e15e434b874108fa1ae2b5ec0c11af9307e306860f183e5af4b528caf995e2f02b5ecc1f0c1a183c5cd8c8b1bef0ef46384df59bee389c6ec820d1be937deb5e8dd1043e37dab5ec2130416376ab5dc6972d7301541045401825e5002b5bc22f1a755ad61fe83ff1b9d5a462c4858b2d215aceb598df51a8a083c6ec56b3ad66082c10a8d3aad6734f41108dd09b6b39642048db4ad631bb473a84091b8d4ba62ed85d925d15abe01b8080ad5b38c43a28e3ead5754e457d54358f0e50d2962d2c5181d5aa63768e74ad4f183430487e4999b167c6664c1f8c1e307c5ccc3b7076a0ec45cc4c1f8c1a183c60f8c7b075e2e9a60fc60d0c1e0eb41d98bb496ff18343078b7f0c1a183cb538b81077a307ab53c60d0c1e0ebc1d88b8ead4b0efc1dd8ba8ad470134b4a4caf877232bab50c04d03fd3916305860f011a3912b4fc6090c1e36d46a58e4318e705cc0e84c0f809e5a525e7c60b0c1a183c6078bcf07762e72607c60b0c1a0ef41dc8c94980f182c3068cbb077e31ca5bfcc0716fe0edc607569d809e07f2b4dc6910c161834362872f0e215a663f48decad2f0d940c156958d1a07f2b49c08d019d5a461b1833ead1f06242f8819e986f140428b8c36ad1b06040e6568b8c320ae42dc856309b15a263c1838cad0f168415c551f8b2e547ab42c6090c1e073ab41c0c117f55a060fe967f8d5a22ec4284e4580a2033a405c80b1c8a389c1118ddaacfb16cc317480b901638d41138dd89017087c1168de2815b0c542ab8312805b00b4212880b015959ee33e86e6a03759ec80d82f7220159ee17282e3201159e60818355121d59de22384f909b159d62d981c702fd59ce066938aace31d8c169566f806a512ab35d66b19e613e46844ced8a1633b2b36c4f509f633c2676c4ff0a2233b2b35c4f30a0a33e237ec6fd08a61392b34c5fd0922148436f8435098d599e22286eb09d9599623a867500761102a7fc4f729fd025607880950041598e2cf82b8acc316943529410acbf167c2889568a5331d7494c565d8d9619f4371565b807e02da9e6c357068a0d64559499f85ae0c6a4b2c99f12820d444b249d793ae441c86b82191d79275e4eb820d044a3b2a4ebceef041e45024b2c9d7133e25049e68964acb323a44635657801e006c0574b5996b21a9c5855653962a1a94585561b97de1a945f34ec59d8a088c10b822f1d613b16b0d822904223b12b27d64f2ca5586eb0d8eb4acab097c1088f5eaca743fc12f8f90aca343f412f8f8eac9f094c12c8f5aac9b5934120825321cd593687b824722b5592eb258f8904a63d4ab25c25f04b243dab24d64721da097c7be5647849a091c7ad5645849a091c7a84f739ee6097c8725643863a03cc16b5641ac82093412f90e8ac833ddc1238f54ac7f002c00c8122ac7b002400a8122ac7745dc1239124ac73007400880b6ac6f58dc8b6824d1f4158de12782651edd58d625e8536ac67059c03e50f1a2aa091c8785631ac62094c12d9110ac6343c4130918a93a319f494149c393ba270c27d89d0ac5f2064466562d838206e2627cbe10d4e313ab15c0a701d958a61a79618ac4f147c31556238d0207ba528d6230156029452856259e62091c7965623941202a459f4a43815602945215621807e07b2b0fd4c3034958768fb9474aafb55f43cf561b843a433ab0cc5a10d4e)))) (q (q (ReplayFast.packedGroup 6 0xcc0ea88451106481c21284fb1869161e40b81cd14a629546b38ad725622abc9748a5b081a2dfc36580910b0e1834304860f0af21cfc3a296ad1c6a2e2c261847b170638b25c5c6e70cf2121418e4b7f84a6359c52a8ad7155e291c365860b0c1a2e2c5808b7f1bd25a6c3888de30c7a1c9c37184bd14492e2e52a8ad70d96359c39f8745144a2e2c33d96c29717378c2c3860d0c12183c2bc847b1bbe2e0e22e8c2b17063094a9c8bf896ff29546b3860b0c122c0438f963514492c06306860f18022e2c1df8c4495af2b5c12082531ba92b5e6ec82471c092abe1e292b094b7296c40b8e3e94b7073440b84070575294e0e6881714a637d4b59836314b6101c7134a5b902e5bcc529c1cd102e359c52a8a5306c6351440583cb1c8a5a6c97492b10521294e40b8a551ace296cb5b86970412294c554c009151b004c0594a5b839a205c01a80552d7601f41b4880a94ab295412982611c7129566ec825b1bcd294e34b86712556130cb5f4a4b808219ec94541cd839a205cb7b4a479bba094c7144a259c623782510c6ff0df2196a50ec4d5190107360ee881724de287451082ff06160734941863f0c8619f451296e11b5e096c6e14a258b16176c07c8817148e024451285cf2d9e15e42ad8a4b19c5291e2ed85d90b0e162c010823d071e5be41408062839b15e493785cf14420c2c2ad96cf102e1824307803f007228940e68365148e292e304860f039a0d941a196cf0c1a294c5258cea94a71824b678ce69497166c3c185870c1e15e490088c5117a1e7c3518481149654e45fb86ab18f9292e5c086ab176d291e30686090c1e33946708bbb2a72320a510d6cf102e2884941803f008600e4b468a259b5e09646ad4a218cee5a9cb628c1c943b287494196a71449287650e804300725a345104a1d8c1a18243f28a250bb2176c17f83931496291c60f860906ca183c941803f039a2872525c5d905fe176c1c9860d0c12183c1f583330fca205cb6796f31839289633e96ee902f205cb5a881704d25a14510cdab049a289240bca212d9e292c40b860b148e09ac6c48a5314b629543a48a611c9e0364b4f4a5b94a6205c5258a4704d636241368e5709aa393c52bc749055d294e40b8a211c8639546f682612dd635546ee4a21ad9e292c40b860f148e294c13582671b1237e45108b81018228a252aca4b102e183430487e91cb1294eb678a4b102e182c5238c1504ce28846fc4a4b902e36d2523c5db0bb2383c1c896eb049a35b2512cdab049e091c5544a218436083410c8e511bba5b6c6a54a1dadfa36aa40bd6cf0c1a28743058a2119be183c5e0881714d25a1452a4a21943a205c1d596cf0c16176c2ec860f144209cc13882670722361470f8ba91afe0ef47128bb90ea2135470a4a21943a288430796cf177d288650e83ab2d9e1624304858b0b9e15e41de8a2125d20cfc1a08ca906862dfc1b282ff06020c0c56b93030f0604bc65385ed281e58640328d3d195528861df83ab0c16176c2ec8609183e3204642839104da09ac5108c87148203042808d8b0ea2364a510c3bf0c1632043768d910182290250ec8170756291c50e8a532d2228841de83bf180e28fc52a840308122ec45124a218756294cb4882ad0c16183c525826d173928765238a1d102e2884529c267149736ac2048e2494430ab41d5860d2d2228845298a4b0a0229542018a5708122e8a52bc2ad0c1a09ac70a8e0b1be20c946028219043635046ed8e189497296c1dc8a4a94ab5af41358daa94a7182c3068bcf197528861d596910c1a183c5c78bdd14422e9c52a8a5706d22abc35385a100d2518a523ca1d055a0eac2ed85d90c1a183c974839104ce291c5468a53171e2f745108ba709fe295452b8369155e2c0409885f12a11294e5468a470bb617641d5839104ce09ac974860d14a61024b5e8a551495294e2ed85d907560e44133826b25d2294c5d1ca5714492a3652385db0bb20eac1c8826725d2182c3068bab192929562028a8c948f176c2ec83ab0722099c135826d25d20ab43058ba3077e295451284091b8e291c5fd8db11b4e0864106821b1a72368cb6d8dbe948f5af43768a46944b182c6c98e011c9a2f2cb418a2497970864106821b1cd52e8e305860f173b2e8c5d58b9c9747183c5d596b117452eae52a8a57151b10246d883251b4d295e72683251c0129562028a538806373a50ec2ad102e0eac30585db0bb218243078a1d25d20e44136826b04ce294c52a8bd517962e843768dff064a39242028e7494ab182c30483bf1936324452286ed01823642529c60b0c1a18243078bd9151a348c64f80c11b020c946c384031af928761d5860b0c1a18243078a1d17b22a34aca8d23193e0304b48827104ce361250ec2ad0756182c304860f143a2ebc5ea8bcb07761bb45d0969104e6099c70f4a1d855a0eac3058609077a0efc52a8cbf196a31d437680c12d2209cc1388d90902f0eac30585db0bb218343048233072234ec1568379102e294c6618a55196a0efc0608c75143a355a529c5db0bb20eac11983911a760ab41bc860d17561024127824d14a6331c63b8a5a94a7176c2ec83ab04660e4469d82ad06f2205c5d58409049a093c3058bb11aae32dc5298a5709fe357a65bc60b018232dc63bc5171abd2ec61df82ad075609e41389691180e5aa463b4bab848e) (q (ReplayFast.packedGroup 6 0x55ab48c6a50a0e1caaa75c63d29d55a3617b910aad0b190c32a8778ad071dbc695566d90ae0822b35c6430c961ad2b2dc63d2da5594e32586550f26382ab22c6430c961acab21c6bb216158d609f833ea53f0b9494f5633867e0cdc3c582d493ef2aec03689f6a97b011ca5e562d86b20d4462853e78f061ea41de93e6a4f718fc93d5629808607cab13c6db0e594fce3ce88f924d24b74a3693f29c4f01a4713447988f21aeab0dc0432b195806b218314abbb18fc32087b4ab9303cc16a55b3a21a091c8b554eda84e53b45e755ada34e094c89455998b564ad4a1b8a5aab2b1b6c15180a91f15330e365823c98eb31d41de83b9193d31d666183bf18e9476e3ee83c923b618ba568cad106c20d445fe530b8fba4c2a6bfc0690d4e35faac2c6a71845552638986a72c35509e2399426aa7f080c1a053b9a772240aa84c6712da6351aa83c70f29bd2b4655d834f15a1538e2be857f06754df61a8937ca9af1d843da54cf825e4df2a3fc12f28fd52963278778a8ff1e0c9be546380a201f2a2ac7dd28530f3ca14542fa85e425a602c7850f063012a21c63f0c9e1ddaa17cffb02a23aa20a1c337067e050c16a540f84060cfa948c67f00824a42a00c78f0fa94fee2bc85e8a7d3183493680910bd21eb411e51798ec645e29edc6790cf615829dfc2ad08294ee617593ba9b8f19e43bb468f86520cb415a868f1b8d4d6e41c935aa7630d443c288bd10ca48141948769274f0ac418b538fa2c6094c8764c7b8f0631ea9bbc0970525228e45184eb26d7032c0105369879248829a6ca591b023032996c0bb1b4714946d1532b8fb64dba622cc452a5513462be84d0a6170f2420752e99c1e45d296dc3ab25af0ab420552c3879e4dda956c3cf0fb6552294cd173049e4782945c2ad0821496e1e494829b7f14946df52578fb6486e1e9840ca4271f6c1e4840ca40f168430b88c5117a4c84a3f51db8afa520a8d9c78529c546c602a8080a30f141421194430c2945e63408778a2cb13a4276844d0a7543ce30687af24b60e426c9c3591b253f660f3904a9f1f1434b004f7383ba0c4a749c50514e539d62d6921a9ce717bcae64e49a64a05f26d8c2a7055628da63dc12f27212ed63b78db0974f0ecc1d78c7a97332e645d38bb49b27364c2b98e489cd716c429192c29ccb3a4c0d54e59876e24342b392569caf063c1d793e91c9d395624480c1034a520426c4e51a77e1e7a722c12f0f063914721d26925ba390a727c18f075e4db2726d0790c52465a724c5f3265939161af85a911f220843ce82fb170524363c183b707ea4db443785cb1219390e1db93eb0b964fca71cc3b127da325271ac3af025e5b74909885e9c6349a496e81a90b964faa716c3d7278138a636d8cc49c4f16a4a004897912e23b2712c0910041387e87c824722b9386662c876f19c5385670a916d06f646c270ac37906ee4592707d1690f2e45e2705c41d0a82164a702c6db0e512d665ac86ab2ca53806139826f0fad37fe1348267067d37e61618dec9beb3e3c2a48f269be346047ec84d5230d37b609c80f89bd343cc13091909bcf15f4a674de3827a018a6f0c45100c52e9e1d78ba69bbf0f7c414934b29bd37768b9837b2365376e2cd93689503143c28584f515013766317862d0a5e1f8a6eac53d0be622d24afc95f12c200826e7c7832761371e3fa863a9b8704fcb4b479b8f3615943d04dbf8e0a53626d8c5f30b3636c26dac76f0b360a9c35393a729ad36c6352842326d61e826d7c31d06261d8c16b48a3818e228a4b7c96f12e200826d5c5a50be6108c3b7938e9b4f0f74ae14da38e0a49126c9c5a9020e561a6c8c14707c606f26c7c57b0c59362e30292dd1166170c9f54d898be65612326c64d03be0784329871105192ae635386a515712e9e1d683b1174d361e2f894149b0b1e14b144d818b524ee26bfc5a928c535f609b92d69adb1684a174d5f8d961b8a103c1df040d356e1da96a49aaf33b4b354d5589fe59b26a5c67311ad351601b963285c30b8494c4d418d9659ea69ec3db2a0d34ee2d493da9a7316a4a2a4a538cfe294a691c5fb2c4d339609d962c99c30244b2d4cc7807207b265fc5a92b6532de1b192da996b051ca5248d38c1a234a63bc13b18ed296e2d58a5a99570714ad64c9b8622566264ac7a907624faa648c2c52615321e1b3813f2ce91efe37695ef0f7d320e27584e908aa577263ec7db081931de0e0932e988b1e343c4930d0df61f4a270c53f255902662f4809909c111be02b846f08ad161e2c3831c983f1224b3b4c0793321dbc4ec4c018f0e597a5eec36908152f5620d841f27f52f3e2d585f925f92f2e20d86550c8616bc2ad92fd023a1de25dbd1d9232a1c648ed4ba38f06572230dcec51746186c86b82211d952ec6ae09238975759147b94b9d877a069e3de8573034d272e0f282612c810e0e1c185e893831e3c5ce49bf937e13cc28289c0937f272c27c89be975316d423e4ba39d8a3b8c87b820f22712e7609f8592971f051c19f4b8b812208f25c1c35f2be12dfe3c1953e960314949a64a5b8bf2156a529c5570881291e2ac92df27c128962dd85cb2655220e18e86790b0f0c4c3b18776839b205c0e68d6714aa2b5c5578a4714b6103495892e914a60b645bf858716021b946ec8a551ace182c304849d097a130c5128e2d0cde) (ReplayFast.packedGroup 6 0x1ffe38986bb14ea33ec61480c10d4e3f2234cc72b0ffe136a221c55106a60fb440084430ef61a641b6909b0ede55c494f8c968d33200477e8551088632fc389835307b61e3ca6f86eb1046217c35286990a2a590a411ccbf06a613bc28f88230d4a1a64155872b11da239c17588bd0f360bec9dd95708d332a1c34c89fc904732fc5718a7519f633f4097876f020e3c0c2dc882a888717ec77e83530dd213bc28f90b708864a7c4fe8ae310462baa221cc8d14922b4c0978442a16f1ba427785ab06a60f6c3c794df0dd6217c352846511ce1cac482c2ab074a285242fc3a516b520065da83a516c51a663b7810727721e6a2a8cbb50aa216cc4008efd0bf659f431687d909de147c6818a8f1a4a03044118ca10d3214fc3bd96831b91208e06085a50f0a0ecc09b95f703551a66681860d07b61e3c09f94df0b26138c34c845726363a3c0368c4290035afc689455186a62ed4a7a8efd0bf6217c37486310ef632fc3ec8d2b15ee340c08393bb1046200491a89052d0642dc2a8845d0f35217e277852d0a3e2a3c57b8d031a4a04bc42f54f586a6344c57394ab253e323aa79c78f2a7d53b6473872aa8fb159ca3e54e18e1e5a9a5dad4e1176a5c4a969c55b25a64c0aa70cbb5258d4f161cb8b4898b7552462d520ba0fe3abc110904a9b970fb46ef4bb587da2ed430885a10bde185c46092691b9653849058b289b970e946e552b589c6164a6e5cbb50bde168430b88c126ca231445e8dcb06a618441f692b50fca427459c8b7b0f060edc3ce90a905ce0cbc84752b5976a17bc2d0861711824d9446288bd1b964f1459c4dcb86a616843c29710976b2ed41f683a318d22ca4374960f0b5617e40c48dcb0fc631bc6ec8527147a0edc62e94f518c5372e5da83a318d21ba42778b290bf216acb0787d918da53cc62e92b51b96314295ac34b2416119441c4dcbac1e1f646368c5d07b61e3ca6f86eb1b961a9437484ef0bf216ac24e84652e3a239c95a92fd2d2201141f894ed214153ce27781890a4628f463180a70556122406080e929e62042232c6a50b4a22f4232856f268d5c76352876929d61e6c9078901214223a41f89690ae370e945ba4bb5976a5c66963971396520e6c62a52c7872e0e945a44bb5976a4b1a6c9c5911bbd2ed65da85ef0b42185c46092690c220fb46c983a52416538662893c529c1561e1f694e18fca31bc1db93df87ae42a29e2c611217d364e6c98b28a17f0fb442a4d93976a1dec1a9876f1daa1e14b898b38976b2ed496346bda16e1af485f4bb59b261dec1d38bb49b970d745f84bb596b62ca45ba83530ede36ac5da90cb0f062ddc3ec8b7a9b274b1c6e5812507da364c5948acd020a0d7c1b98ff49b27364c1d28aa49b97372c963cc67074a2dc26e5c59b0ef6372cb79876f165206249638c510f0a0d2c1d9813724164db441c88bd10ca1e7c196821717e14b1e5f8835d258e31b415386a71cb220d463783ab0f1e537c375870f18c613d439588e511ce226c45e93df27b14b1e5f895a90fb231bc1db92c71c6221bc14c93c4a58f16d4297862d0ba602ec9118c63018228f26e5c59b1b964b1c5948c5124161e141a594e0a58f0fb41a9836b2135372e6e48dcb219616d409f958718d22fc4b8c8c6f0fb21e3c63692c70d4e318c85f84f508e242dab8cc3b707ae429aac3cdc921960e945ba8b172b0e2dec3ec83db0f1e2ddca6f92c70dd62dac27a8db4ab0f0d4c84d859b0f060edcac390a705ca0cbc846571387da1844b8990caae2f0d7415283f4a86713cca1957158e62537ab88c3b3026e5c44194571390aa1f92b88c2e70f39495667e8c970b4a1a943c292549ccb0ecc09b80c11cc956163529584aa0f1e3c1ed9506ae1f111ca404df7877e37dab81c3b72e055c3622387faae170d14644570987e64632b83c2a52e0b1aac72c57038f0624342b39252ade75bcc6345701826e2432a0bc791282d5206060848929015bfe9928180adfb1e3c1ed94deadf30a9c353835d1cad10ee33d843aadef534c6ef56f38ede34a292ac3b324a95bbe3c18607031e0ef43d4838d27d602ec4889223090e22d2b4dc78325ba38c4b4d87c0ad6b143c05496b52d3d5bae291870f2d4e178ca6c56c38db63cfaa7bc5b10a4618aaa7ac0c129ea53daa40c1ab29025b0ab70c78f07ca5a92929d2530f395b4e1c896cf8daa126ab66c4f724555b1691f85e8ad8713dc26c54f78a121224a7b56bf8fb2549e1ef9526ad7b16ac95a5683ad0631b2b5dc5b1089a148c23e5293883a4a4ab5ac0e910322262b59c81101d55ac640880e8ad5b16acae99598a9571f649b747a18cf619c423d4465917a222c3d094ab08c95aa653a82ab1a055a9e3c783e50fad217e03580c1088e525442f53f386be16a43c183b727e5228e22688a2ad4b1f64a95569f8a1e02a436d84a8ad3702ec3759226aaf749ac074539781764e5a925c7d90e02149cabd924b0c5539563038489018213dc72a81a50ad222d441b53b38fb24d62221d3b3088610843b48bce888716a403586a502b2110c3cd56998f1e0f943ea55378f0a0d2c3ce54cf86be22f499088651a7648145c1885f06520cb43ae80ef056a49cc0eb534b8fa24d2c3eb529f87661e14097929f05f60b9ca9b95f0a53f1e140979205253e533ab4bc7850b5221bc4399365117a4c84194920505da))) (q (ReplayFast.packedGroup 6 0x2d24a1a8b3887e7029c21188fc87372dc45ad842316c50db65438a75084629fa0d1c1a327725bd41b681a3106a0edc14c83f5121a396443781370d5638c4646969b19260304524436d834620d4199835d106a068c19983b705320fd4486886f10ea159c09b92dd25f63274ac993ea8667300ca9c8c40846b065c6fc41a3906a0edc3db836d07da0ccc0d1834306ba0d7c4c28989157e08d42d98dcb1b8604640898e73181a0af41eb90a9066e41c43f180550ea24a94010862d046e17541ca423583460d741b6835f157e4dd461e8835076e1edc1f687e5188242a42f688eb1c69068e1998835076e1e0c3db836d07da0fd471c890d2e063964437887110ea159c09781330cc24b747188ee125f64fac3e080bb034616ec3d387a50dd6185c11a8365213a41bc3f287e30ea21d1c2d9862d2126425c6e58e450ba6135407d84e916d64d1468542358d0e1bac05d831f05b22bd455f8adb1286251435386ab057a18ec57b8ae30fea14bc9138235210a1354575433387e60e6c41a836d06660d941db8e4f21210cce19988350d7a04bc2d493f326fe390c3b48821277603ec58b93512d7a30f235ec299157d0cce1f98835076e1edc1f687e521520db484e83650666416435e937f042e33d457a85a127cd1af662086bd157d33d69bf8cf49c9f0a6471ac3d7181920d641a929f1c9e4ee49b68e4f106a063c71a8e572696300c35386ab19423234a09c7d92b514ee61ae834b18054db641a839b87364b1a92ac2a5142942fea6584c89c9f393c1ae88351ce70e6c58b4e4f906a4a7c41a83af06da39cc41a8e3524aa395c727812f0f1e0f94b5290bea4ab1e3c41a8e3507ca5a941cd8b17054e2dda41ac83506ba0d2c601883506be0d74623836d24aa2afa9a5c3b3026e4db29a2c4a3033d42fe57b86a7157d428677e8a7e906b0e9c71a883516f62d2459c83b32141429e2e99222a1435afc1ef8b7721522c5c35390a10d763bf45b195090db6428a41ace3516f60db485f90a7169252ac5bb8aa50b522c5c15386a7106a061c69e50a787561e3c1b68b49057a52aca6f8b770e1e2dac150838b04da0a147e180c1142938d671a83a716e939ce1b290a69c6b38d41d38e72a61f51ac0104e739ce60d2c59c4e739ce6168459c813712160fd4963c299162d23c63b888f10d5939ce1d98b389c6b0db41f68e3506ca39cc3f2909d06ba311a94fc39b16f539ce1d38e7324e70d7458b5255a7323032739c36d06ca39cc85fd399169138d61d38e35217e2dea71ace3516920ebc5528b712a3a5b7271ace3501f62a945a4835f075e4c3a925d57b035139ce1d790a69c6b2d241d78aa5162e5b7471a926900de23045ad8e732bb22d8a85bc5e71e05429e1f29090856b0ad493981fc9f93190c0104f038f1e0f949a54eeb967a1aac58344358eea10d42b04ead8ee61d9a732c7af08c939162fd852d0c59376614c829f054228d26e5c3651dd536d61ed82bd29be4bb41a04db3aba602c25dac433264a574cabb80488887492c38085270ba61754272858d0f9d0e9697796a686db0db42218c6f074a31a4a9c8c51165231a46378eff2b0e315235ec5a1076e1e0c0978e43144a230435e8184874b2ed41b68c5f08860fb42fd83a51b6a2b321d2c36d176a317c1f684431b96319c637835f025e390c410935116510db622183ed06da1f946d983b721520e5cb8d9539074a2d241eb8b389b67110c6d94cf587ae2b6a1b6c44307da33d42fd8db507da110c67a8dcb0ef63bf41b68e451a5a3414548876f020e01ac7ff8ead2826517a67ac35308862ed453f8d150f060edc722839715ce32cc67a877b1a1a1dbc6ed90a7117a0f5c9ad8c8e99eb16cc5da84431a2a0fb42fc8dd919ea5c1c6184db58b6659f46da862c9b971ba4b078db58a5a1f8a1b6c77b06a6110c1f68af92ae20edc1cb909b214e2b6c1eb836c9b670e945bd4d8f80ca05f2221c4431a230e9c59449058e1e318a473c5fb0a3e363c3bf48678a3e18b242fc5b30c59200677e86ba8fff10d45e746fb827e060c0bf833f04065aba221d2c708860d4c5da87ff0ed21dbc85f88010b4a5c6c37d83a505ce2ce43cdc785026e1e6a37dc7af07da0ecc64789a3134e325c6ef85fd0afa1e043c4878d25fa4d1421a8ca10df620ae32d86dd1047124c11c86d690031dbc3b48353100216844118785076604dc173879b8652219c97d883d0f35208e6478c9726023232400c7691a22340498096f28fff110c1a987ff0f021e3c1d28b750b421e7447c890324d24bec30b85bd24062ce23ffc4431b951feea9b88f9120649a497d879ba4061af62de86168d331dec2f185d529ce10d433c84c68aa31684abf44658e065a9a221d2c706a6154438984430b66200477e85fb2cfa18b4277851f08ca1dec34c88230d4a1af41d587fb055649541fa876f10e622f43cd47fb8b4a181c5438a49150a14f43c281372e191af61a9871310461a9441587fb10e60aac45e92550ede1e6a34cc3db0f1e537c37587ff0d4a1af43b78a871a360aac22380c10d311ffe67e8db51851119638983530ffe208c232887310560eac48283f490571a941a987fb05560fd41d983a516711fee2d2860714922a143c283b3026e111c6d987fa90475aa453a8cfb1cca32323ffc53f0c1a0f6c3c7813f29be164c37584e31b621ffc352846529d9) (q (ReplayFast.packedGroup 6 0x4beca8f4095830605fc028803701293f260ee8fc903e55dbebb791a30e36466abb7c71f0e3a4772bb6c7d70fc15dae0e092e5032204ec1e681bd18ee0d9cb198271081556ae09d81c12b5539262d7811b1c915da633181d72eaf109443e884aaeab5d5cbaa409981325462bb3c5670ae211aa9bbc06d0a121fb290cd377047946be0ca87af243115762d7855c976b16b45da510b8da608f26ddcdbb22060bbc8d74dbb85b60b8c8854db99b7236ec2f44cf98a0233e2bb2d68725be3252bb1d39903915d8644d92dd03d1579e2d785fd2bce4c12bafc6cb0d8e0e42baec30d2b2d5d6e8779107042e4342bacd037207608b4821575784a6098412f8f8aaeab5d5412d82651e955d5687c82591ea95d4eba98223043e4252ba9d077044e41baba8d0491fd6152481f54f990ae53e2196c78706595d1644d9269296953be2f7850d0c31535630185ef29a951be295842f098e132439f803508fd136e3c787d683d3136c0f4856f28dd4f8e33886b88f7b4f8c3de8913122e15d441e81ad8b8a06b29f1c5cb0b86499c0d6535591824b7464a88c50f0604c41da94ce89bf1404b7988c12e8a4f8a26ec1ab035215c42b985c90b9613749aa84de99eb122427b80c10bee029c0c481a519ea20dc41d8891102a53baba7c13b038606f2ba6c4610849402681182f920115d2e097955caa5b54b418b57478be2185a66fc7dd081d32ee3768fcc874b4c341d24ca5994a0ef41d78cde994b32941db8cbaade7226c934970cadbb0a94a92560990765824450856309b54f8e30c82b90b725d1a5d3c0c124d2226ca1883ab0faa1bacb794b99a7c65b72512cba717311fee1e98a24832f065c3fd454b8b2e152a6c4c5991b11352e39b8d4aa703168c9c046cd86a21b32b0ac53f2c295956129965490c30d4443055f789fa57daa50c59b294150462d29410a69f16749a7488989e2222267cc5170a2633e25fbcbf709915d26a5487d4981301a46044b9d831e4b7493487a917395cce09b9732ae8f159c67a57458b7a186267ac0c119ea07a2ba0c70f2e7552b606085012e8218641d588c10fae49a444d86eb2959308ea348c22ae871404a1856638a26598aba0c5010c3250c4460573f8e961cfc265573d829653e2b9dc3df29bd242e1db886f10ea242c96e92fb2b2615b2611c8c10c3128c6518806b18455ce6b9c8403080e43fab9cd10d081243ba7edc41f0836133a78ccf1901ba3f6ab9bc5450a860b4a1a3c34707e91efe3e0856f0f7d5cd63b488e0ae6348a413c9690aa8701a4b984a258fb6550a0c2c5a3025e0efc3c39415144a16f40c257338f0e0612b98c34d02b150c644d9269018206ac0d4857128615cbe8df8461238d5cb62c684eaae571ac4b9553bb8b6a57040c053758b424eea0c6d37503190a862bf8340831b0a840c652f38d4e0aa4979572b8d5e196ab94c34b07660fd2a98c5412a615c9e14f80e8aa5b54b418952038a2e0ae27b9c089005937b652e8a618a02332a478c51309f229823fdc2c91bd91e6e1018e2c8d13078c7b945b780f248ea22dc49109d10ad63b791b285430d2c2d081370766242c15083f4831b16843fd834b07661e6c3ae813712160fd43c28607031a185c90082b90b7a16dc9018839117a21942ba879f065a116c3308689042e23c20c6c34b07660fd43c28137118223149349365117a52c490181ab065a1e7c0c6804f05321a2c15a481d903a22022a5c5ed0a9559a61a88c88aa6b1244a9a460b8a7e182c24885210dfa59a29c1c60b27055c9621b855aae474724127916aae4312446df571f8c16124429086fd243a1b7c36e9342a95f0304a5755a581f656929b5c4bd09661392063c0c726d55c768e4826122195b161028292a95b5b14a56571b8d5a1094b88c87d11b552b628094acae1b0304b79570786c25862b81c2a31c095bcea5696c58ae2136ab54c70f2d215a6e036846aad23124428e94d8a7770d649dd56838c161bf49a15669acd25b12a33c52109221bf4305844d28ce4d0c36f842d24394d0e32d923f268559663c783cf0fa9590e24494b5818252d2b04c83b24d22284460960891a7124446956278d5e11fa5f2c6a717c93bee77d911b041e451aac3c3e51c020cfa916c5f1245a5a3a6f1c2031bc548de91b9200aaff1aac1ab879eaaf7563c35a54b98afa52e2987d2a5261d552635393dca5970f5c96553d1825e4f42654c3a119514f461ac93d0816f47dc05b553f8bda041c3b7920697cb0a74b134ac797ca2adc1ab8ac697cb0d641b08be4aa6f41b412790c6aa3b412c1059058aa1303cca7ac0430251294e0228a52a9e7098c83c54ed88462ccaa51c6eb2945532e4368850a96715142f453f18d4a4fc2a1bc55b286e4c0aa51c4472cc6230444d94b2a8d70d4c1ae835f1561517e757904b041e416211ac11304692e9e1db8ba69cb30a9c3538e58a857596439553f38312040c97b53e7842a5a8a0a4c14929e54dd61a985a107661fec173879aa6db42a41f8907e9683078c0f0838a967f2d042798b3ea68b361460e529f8baa1f4290ac3a918b142461cf8cac9ce706747a24e5787be4882727c05b0411390e11b82949c6b19ec33c92fc9bf300f40914cf5914a20fc0d24bf78cf61b824c2c35117ed251624494a29287191c3704871917a1e62329c6530dc120d6097921503491af62d2942a8c77) (ReplayFast.packedGroup 6 0x7b4835830b0f2e417a214c4291d3e605481a926f20c6118401486d91fde109cc00475d8bfa55e2213d26f20c6199c01f928503da41ac16c8549084e220443d87710f2e1d7482f82ff20b910a6c0a903500721b64c009103015d044621480310a920442c0ac6d930195a06108868b009e5a02c09c49d08495b9607796e4900b01dc402880910fa22ec21286db0d596006c008f31049e3cfac08d035049e4112c07c549215d6036130824720d1602e126825f20692a863cb906693eb4a3c0eb49ed93ea02a405589ec93eb27d40528aa0b0135a5cc0086e50e8e601e126906cb00b093483354c5a18a531485d580184ca0934834509da1821e5c84e5697816a6004b4b5803b0063cc411f8f2cb00709541219034b00309641208f30ad2f02d482d824d1e65207632786e682232074088410f8a9200c4077875d05da043a1a3c2a5068d533e3c29697299d5d9ebb39352ad2f04c4b4b57ffa98e23fabfed26f0abd5fee08e96bc8d9b04c436641e9907e246441d88a101821bb40f4530b8b62148caa094d8a567071c1b4930a8adb244441b87a90ada4aca209c367038e104aabcc0472af15fe665a85e7290d5fde0e981cf027651829e1d183278641daab4c3670f1e0cfa485c90b2a3d171e2f68c668b73168427c85b92cee226c45088c1122a18542dd93ea8b7316843c185c70b7255a2a86d50d2c155fd62f880a5053e1862bf9c1050a995fc61db93bcafd706542f45749823e5faaadad5b52e9153fe053913f102253fa5dac11f17692a3601a8a8d00fd5fbe2fa8105033d5fb62d6855eafd7045ca6357e98bee029cb6657e782765f961ee9460afc7019491d56a188b2108c2848f3b29a242aa9e5c29b27951866b508618afc344fc41657df825e0d7c48657dd8d563a9abedc68107160c1c940576182765d82abdc6772af55f660f181df066d5d36331974cafaf06543d783e107215f56bea90d5043a3beabeac1e504523bea41ac189018220d2be9c35d0d561e0cabe57d187d203343eb85e30bce13b42c781beaf9f0f3c206827328015f36a6382812b7921e643c8616af4f0af41e193c12f4e0e2abe5d26d0d9607ec11e48c98d4e23220aac0d102a9373e2818dceaf93078c0f08394af8f150c16a57c580aa5aba532cdd914ca306c1518a2894cb0a6c14e8a64af871dbc5e957c19e6603447504073910a202403949c18c1a2702bdfc13d26255ef6bde903684a3094486f49438c7a250abded05b04923ccabddd4432899560eac18a86af73077c0f0828e9bb71e0c6ed4e278d4e0d8471357b7801a0b5ab46c3c7079a0b5a804d00905f65a32880c2f922015ed61738dbaaf67140cb7957b183865e5abd7c17702c6164aadcc1c52b715eb62b787baaf571e0c76448678bf6219abd4c26b08155e9e133840aaf4b142c30c57a38fbe56a2bd0c351268d4a2e1e8928aaaeb1f7caba579f828e0f2c0e08ce5081606f404a82710afa0cfa232ccb50bce119272cc1cf034522961ae8e58835b181c44f88a50aea20fc0d65761838616ccba78095037151b6143938a92175d84460490990de242c48492dd0aca51b2bcec3dd071d48e609e80792471055e098835102ad3a1e74393e0aa3354643eb579b87ba06faa1bc6df0cb54c969929436a13317e49929598a0df051c45cc1d30371105e20b88b89fff0f1411e4fc59f8a41bc205824104b6096482f9097155e3cd27e2cfff20760984123825f212e417c79a826b1f8a099c136904f213202d492184bd096600d484984e91d46036426a820f145d3ffebcd8ff5033a3cd401f8ffeaf37010c7ffd2830cfa425c127826520be490c79a4dd1a7b6158498184c30b5a527a537c5410a8617742ef8dd0946328c47fa82f31ffd28c617882fb213527de4fb8a3100de01a453749f793ee2b7a220c67508815e6624f845f08495e5e2d98632af2b0e1c95f451b8e2e135428d52c58e9e11c435d43358afe0cd402f506186ee0dec830405f80c2082402f859283ab4b140ea5793815e023c0db5791999e13f466c51038026002c0404feda2063fc47f5820b1fd9440e881819d1e59440e0ce8f3304163cba80ed10305ee0be4171901ca2075e4417282fb22055e4680382e720155e3e06a8f32af1b004c005807cac835904132824f1e91216601a9242901b030c4068858af17002c94157898cca07520edc32303b559be10681d4abfb57f4b37847caf0f051c26d97858bce06fabc1c3e90e1e0334aed53538b4e4d4abc0c5b52526008403c847caeff03340e98d90ad630304b7996b0ac87071cb3e513f913649a40c496428ff31d0c35d410d81de15243ae810d0ff21dc2882c20f044244fa80fd01f201a0b94882501f85ee0b8c80f577d861247d2539c72708c629cabbdc0f103355de63769760ad1f2e945c6954917b5353691685671a9955f62d0957c9a9b06246a6968eaeef17c4b478ee111861862bb5cb03117a5522b0fc1890b4217c4b0f57598b425102ba9d4ef2d4358bc0745619aea65d62a0fc3e1032a520c9108591283d076e947885b2d4218e40ed5311838204ec65583d50372179c988857d0f022ca46348999132a17c404a834317e21fecb0c8c6ca6234c445944ec98b421a943098ec90f314c46bb581c102764c443ed8cab18d2314463685f12eeb1684bba88c5117a55245f857758c2a5dce28b8a3caee3))))) (q (q (q (ReplayFast.packedGroup 6 0xae418cd877135d0ae64dd8d9313d60c646c985a10c1e274c15c85ad0b7204ecc328bcb2ca617ac9c580bb0c2e233440c8969125e273c4c482a5275516e6308860f03a64b3cb29812d12d2251c4d388bf2aba4d5215cc6111b260c643f289d30022005c2dc82b903a601fcc2b8eae857316844e985010572230444d86110c1e004400e813b0b5e6194b2980b10a664e2c7d880bb12b6029c4e7495b92b6307c4ae45b9832a184448d8927117e230444d83dd2fee02ec2dc8c1f076a24a4491986520dd0c6671683192a621e8c4dd89d312d222fc46092dd25b25fd2716cd9313d50c6618c89d3137625a42bf819507ba626218cc3190c2217fa18cc5eb1b26274c18c89eb1376271c27c97d313111e061b28e2c86334b7c6c989d3063214ac4f586ed13c90c666c9860f0836004420e801708fa0c649679653027601f218cc41d083611f423d85eb1b2616843088617118a22f41ee86a30caa190c3bb860f2fee074c0d8817302ce594c70587810f32301c15e96db06314b7e6c985eb13a627ac96f87830f8226ec4b483b52feb269cbfa938a9b2725a4c4d8611029a364a978d20525e2055ac4fc59111716276a5389a6b13726ec4a383e1032a274c09d9899837e5fd605d892f0a025fd2c4bc2852fad625615e83632a59623e1e487dd311e0e2cc49c26d081962462d8841b0022107400b97a30a5e11f40e3807cb11f1f749b4588d85a64dc2c45c50309b907a628181e8b113109c83c588782620d243c386030a7a16749a888211166111c4e35885934e251c1a487be9f7b3ef42048f8cb10708b41138eb4b103233440c80e6afef5fdc6d347bb8dda1e1c3dd5827832a56e2b04c5f10312140406096092de6609ac3fd66b08f551ee3d4947aa0635fe414381bca053274c328864b0e2227ac37690311ffa18a4814587d8f463952c3dc90f06c22622c3cc369073e4c42c3bc3a112d1524e3ed9492b0eb0f5467258698afa5a961e996a4930361a43528980b0d361a44e258738182118449358718fbe59f28afd15f04a643aa8acd15904a64392c37c2ab07e961b6155834b07e961ae28084ff12554ece2fc93b2b0c3106c008841d002e16c42979860938316d44e049818d562602c34c6a712f14d4e1a49352b0cf0304498585b8836004420f801d30b561962fe8bcab0c7150420e85af1381618603e847cb0bf0aa4567585d94b6326c5e7578787ce5e1ac2dc5fb0a5a02bc264585987ce21340a39784a30f165c8c35857928e01ac4e35641a0c2420a4e5c9cb2c814406104828a9b7736ec88082f31b7553ee1048294a987530ca7d585587a2339272ac12f1ca9614e2d7855aaa63183c0ca9530b083071c008801f190e5e9c09458118bf22f2ac06c5af3081262ec0698108bb3177c2ec859290d7262c1b089488fe31fc44355851818220449d554f98bf618aa360c12f29f1030e36080c2b09f4a1c97f5027a04e06747d5584d823a5762c25c0d31cf5225644a84a691fb062c2d38423014e041447e584986d24dce08e9372a5bf4b7cb05537d82621e1c9be54cf9ebe3e041068f4a83e34e7c0f8490b89fe1bb44854d8b876a04c49a98d8b10414e96439834b299d1efe15583b50f7e4e92928c78506960aac9a392512e5157be241847f085e4a4aa32c44709f61bb4af79464aecf0334246490180d61a9428a93471202240c92682eb2ecd611e1069182b08b09c419f58438bca131a85bc3e7028e42dc45c4d9387c206546c988b888871f6422142cb8f160b2c19d5841823a157a9fbc3670b5e0af4a06811d27ee156aa50c76f0f0a0d14a50583f86ce536aac3c78f2b0d4bb61e496fd057a0d8c97693c0a35f46bca30432d826e544c196583d8a0660f23dfd2dd11361bb428187bea9ff13dca7f583d876e1372c1dc88f0951137637681e901821372c1cc19526920f842c89837a35e06eac1ac0cd1b4d5e9e1b197a6915b17d42d388ad2fe5551e22386ed0182551c99945c5abee15d42e29332afc30624bf09384a677169c99d583387ce5002a4ac0c109fa111c097949526a54d3e097934eac8717ecb215831aaee565aa7cc5a7291f01aca4748f391e653e2bdfd7bf01015df63b1977cb05f414c1139032a5ab4b541485357a6ae4202c16c6490f220b5419d52f9a5f24d42ba6c0292e991bd637a86d6b0570f3c19f5829a282088c8995827834a2304c12c5670c29608e27181be9113108c444443d808a10f2c10c5a32a8704c4aa1460b8bfa182aa49c3d50ff602142f39492ab630ab4ad8581f8a4a5362c0ec6490d71606e2869192ad670304b7996b2b03307149675817ac4655e40f65815a83e5f5a97bc18925ed59fe0e4960ea84f14bc93b505f8ce21cbc37049f5896e509a258c0410961203604584d5101a0762436c151004a01da407c6870d5a27d446c40c38e2e1a3426a80c30de621b44074073809600a4333845f2f320364039410d8cce0432550c5af25f9220610e904e88530874214487b916620423b8c03529c9109e127842688531a2c23080290cce5da40eb86db2cfd109ec0a86d9206a10a422c877120c621ec82f9801007e109c0f6830b1fdd21ee36c9815206a21ec83598012dce2a82213d6e720ce00c4213487b8d024a0c01f98008ee36054937903483b703bc0ed4429b02a40d436c842920ce5b9cc004429b02a40d421480431936) (ReplayFast.packedGroup 6 0x153c097886b13be55744cc486b883632dca06855b01f64bf43b4812f30f62784438947e8b7301fc18c85b9265627922dcc31907921ebc4e981b312d2192c03f854f083616e42d4812f12421f6c4ee8ca1117e21ac1a888c50ed2243c45e932101f64bc42b0857d0b5a17f43eb89c5137e528c4e649218f5e16e42d483c90a9e106c92d857d12ba248445f886b118a1da445e93210abe4bf4978937119420c04a9149218ff62772435d5bf0ff632822dcc7fb1281153e2dc886b12ca153c49f89372a7254a44a4486b8022007c0918655312a24822a7d5910a9d16e6008801f0246195460389e5128e277cc4a88bf118a4c84c4e899b2a7254a44ed407f8c9606cc4b483190022195400f807f02462484c4a894713be17c445f88c5264262744cd8d8512f5153e2dc854f10d64de2490d591180e24844ec854f27a22642490c93f127a48dc49a45b98b72275203fc7130c9601fcb3585ad0836004420e801700fa120203fc1b30342072c00b801d019e1c4c4e9841b002201fcb22853912423a948588fc730e642aa490c71313a613fc4e1487192a624fa435c3511339192e32a864312421de420d877714b60c2407d830f063260442d58769036606844e98651083a00743258017019e5514c47871110e224bc060886b30fe253a435c5031fca3f7c376886a90e3194432587110366005c0d0801d019e274c008893b0a5201fc4ac8927125624c42d286a50a661e0c4384959818225644a786ed30ae3a524a7c941129e27124acc9c91292253e2d2894e927713bc4b481b313a624bcbf089ce9243106c5e78969063206cc0d089d30ca2007432580171242624406789e5125e03044ac893b13d61c440e38cba92b362444f287dd26f6487c4d389cf026e33d2490c41b179e276420d8bcf12d20c644e981b312426104301853d0b36271c22389a70f0a04dc4598575115620e49d691ff13324acc4f54921938e106c5e7892112b2616c4e74959997e279435284fb12b224f4097948f150d25664a38105129e24ba490c41b179e24824abc8f92f41248624e892092a70d844bf494f89fa525a49cc7770629249679382531e45248e2d981c8923f029407442b986c6102a0d9c319057225c448f841b03660f649c58925124616ac52d8bcf12ba0c24187838b04fa4f02492c147259e183c3d7878f109a189c705492393a624ecc2d98611243251c497896913b2273c4e3985709ee111c21188ac836724944e98971123e24840d9857f032a248c65583c72b7224e449dc011003e048c4e98947125e25a44f289d90a060414814493988362f3c4b6895c9247248c4dd492593a625c448f89210afe06cc4918e4530c224943ef95b0924b004400b807f003a02c449d89b312b2249495789b0924725c449189d3123e0f7449c492393a625c448f8921036616440ca83e1306d06ce2c881b3124624e43d794830c4254c249cc9470022005c49789a713d662141da89e530c201fc6a489c69267296cad28bce924325c449083e10f5e4d24a3095310c42625c910492192e22484491932f1375248e0e289ba924325c430796530b5616c448f89d3128e27644d389eb310e25a248fc9710c1e04ec18c891f057216cc9fc965285730ae44ef491f92e20c6415c83e127ea277a299c89f1226519215cc971057261dc2998c77135d18560e094928a671854c3b8533135624e44ab85f1104a25d248dc785026222ca299c5332aa62482299c6150a6624cc00b864b0412247a299c91b0a6624840088407003e048c32192830b0d24862998c07129d14ce48d83c70c2a184420d8011003e007449181472716554cb42895d024215f42b085fd137e14cc0588921080e4e8caf049218c8600440f98fb123ca40ac89082fd1241248e48d861512461024499c61113a6192c32182ad0d72260429c986b23b9248e1e381950836004400e80af124651842bf895d12665d544a585d526e25b5c183855e92974bf4188855a9267106c20f86510c861b8437385fd09924bf42ad8745061e1032491c011078e065400e80af1246106c49995e1071624a4ace49338836004432a801f2d0a0b4c09083950baa1582494c305060e1582491c61504fa247e008801700fe192c32186b92506186c4b98979126657ec48f491b878e570c9678615002e004403f861113a6192c321891b055a09c435c8989130214e4c3592831df5246e008801700fe192c32182090d722624941861a8c2b256c30a8c070b5a257230ac94712b61da418c85a113a6106caa9891b0b5a4c0497e85eb1246185446288bd26424bc44d349238a0213cc494491b93a6246c280892e92370c644a38011003e007400b892312be246caa985ed12a6464c4a549238632554c4a38559118a4c844b08a87294e248a4b0c559118a4c842f89553313a266c8c9897a92b70c644ad85ad12ba25844a3496d8836007c4b6855b06120c3cbd4838a92db57849b8826b2592102a4b0c5ad078e06542d0860f0836554c4c7896d12c2156a4b6c0fb06120e3c3d79653025a307c4a9937d12d9307eadf890f06c225ca4c7c5ad0b42106c97e89618bd6185c46288bd240a269a4aec41b0022007c09096850abd256e18c894f928e253c4b085b90be2554c4c78103240d253e2d0854f2a7e48044a788c52aa622f490289528b73266cadf89608a9f04142a742b992e2)) (q (ReplayFast.packedGroup 6 0x7fe6cb802b1ba6049c704926f1c2215240388d3f004a16042c285770d46118424081ff029a05f420182dd1ac600fcb7681ed1c360b6417f810d1c0d0b7629f85dd0ba2028416e8cef0992295c26742dd81562d5a0ffc5810aee01c435184811a7e14fc4fb412780e2365c2c28577068606040388d3f02a200ac6e981dd0bbe177429f85810b0649bc7088549157608641188def1c2e19dc138869704e638040ff8e1d09da2bcc57786ed15d101c60158dd3024e01c470442b78f2e385a038d6d92db61a0403841278056374c01c85e10bbe14fcbae8e21024e365c663926f05fe384470383930a92043c144c3a11979049e01c853f0a8a0c2c0b6812684af1994108868b0d5907fe3a1873914dd00ae0158257055e388c12b87470a3501d6230866a8057095c01580751c1107e62e885770e8e553203ac4031b5100ae12b802b158e36a2015c02b1bde09bc70683ef0bc2177c1c8858504e206fc6c185810bba09cc2768e1d0b063804526807517022ee45e082270dda385c711874d177901d665283bd018229a2038c8431c2d00ae17781ff041a14fc15b8845100e07e433786690cda19947088e1b1c42385c52596651ac634fc015804d0c6a01d4038845902a2294c6cb41f983fe07e413a825784a6380a0fccda904be358c12b8035041a0adc6c181f90646381c2a1831f0a8a0b4c420928f0686079429f8a832d3a1a2ca5d8e1684af083415b82dd1c2200cc6c1804f04be358c42288071082216c9478d3f04ae035c2204257841a095c5ea807083f30adc420928f03fe083440f81f90d1a013c70e82891b05110631c8e0285bb110416e463581a203746c182751c05110642388bb108a201c106853f008227d470986351c2e59942208d3f08b2009c0268077129e2f560a682f51b2d27d6020853f13ea12dc70b929110871e5c71046358a7e292c70d80410d161c8435684590f2e50fc71042b7856e14fc31a41ff8a7e07fc31ac66f0cd2384470d8a4b05bb097c6b141ff83fe212c4218583068616140fb833f05ba0adeb378023004e00bc69f8d97150636a20ffc583068616140fb833f05ba3834192820d0a7e0adc42d884117aa508c0ff8e170c6a59bc01980271c22599469f4bd5841a14fc000804d2cde5e2469f866f1c2e599470842dd85b20b74b9b8e06856f38341928583068616140fb833f041a17842ef85430a8a0bbc1c882d7056d18e60fb83430bc2177c2a185450b0616145ea8391067e383416b8325056f381c40f83770c720ada5eac27504ee360c6078e1c958f10247114a838a7e15140b3812294e7146c6f2824f1ba5146e13082471c350bd629f85451bf109762bb93fa84af083c01382f502a25b54b37424581b20912061c0d50185091624f851a8487090c122825b04823dda122c2590487090c132824f1ed1090e7c5824d22b908fe11f825504ba090c874423f848a3d5411f8f76848b091412b8f4893cb129472d44a3894639724f0c5130a2e33ca4eed14f23da087478549db93b6143c2858a7093b729ac28b8cf093b327647d591d30946475a4ecc9d923c212847dd49d9893e12947d849d58a123bda453cf97114e3e6a4d8ccd30846338a453c49f1f2921febda8dba870b402417882ef05e6402a1c1c3850705030e02780c28a3726c422f887f114e146a061c0890185274e0798122939f37d47c249cdb0065ef24e4c1952a09247e151891e92130edc48443358b220cd24e3c0e314e519ae014976882af16a40ab410f8cd6043a37ac7ad0de927162f7981a938704fcab449bf8b3a5fca4d9c5ab213126c63339798935717bc8c3499d85da5b924cdc6c520bd26663af92cc82930f940a4409d813a5b3a4c8cbd500fd1a3e2b8868e931f04c49d8498186b24e024bfc503295d25ee15196b492f31694abf49758a1e5c0a4b9c78f1b6925c60cc90f2856b166c15a496d8f224b2a4b2d46b158d25862fc96ac92bf0edc6fb495d8be2530a4adc50d2ea52566155934b07ea16f443a92fb2ad9254e102833e929f054403b494980860c2c0f649478b661faa21fc0411496130caea843e9283095c12e8f2c927f17f4b92493da03246b2116c22d127a43d410b911a927b08441059194845b451c89b822321a9084e109893d242e08b41158eca927b084c7639133045e4502109c213127a085410b8eee927b084c76e821d2305084e109821b04323b8a49dc93d12765d6c109821b21ed24f649e9829043e089c89c493da1a2433c11690d69277082c1089846925f0784ade892f2de2005c06486ce926f3bcc107910c926b183c2f48585037124c62798a82925f0784005801d012e1b3a495c1ef03da18fc005823c924f16d403d817c92433ec48f082632241243e0a3963290e343247e784d5217121ae320933c8f8b4d242c893068c971c3cbe8454f87d21c3c06695b52fa21f14a8c43198e1e04ec1f480cd2fa206fc084c58d2871028e2fa80a30212067a03fc96900fe06ce1d389ba80ff25a403f83a9133101fe2a7864b036625a44e9807f026e277ca9c98672eb101fe18c807f134e16e61b480110caa190ca0682bd17961ddc94183148a9f25a42a783190f5e06cc4e9892f117e230493485f1031252b4999878f026e269a2a7c64b13bd01fe0d9831912d2192c03f85b90a9e21ac4ef85a913d6361c4d3486b927e5b8c49b454f928e) (q (ReplayFast.packedGroup 6 0x21e69678a870f6e408430888790fc2404a810c3430b4617c463390571879404e633810306b2409243cc5a30be2319c081835910f24094035840919fa404c29580e32041437e84190df0c2243a60e597a6a1bf2bc4633855917a6040c462932126e9435e0e5840ea1370e9c6715083a106325a84cd78d02b5420e8418b70a11b163ca305083a1062bc2845c6110fc1420e2ac88c526422a1cc108c3ca10317c45e993bd2b1254a4834cd2b1b0a30f2830c42f2b81417e6c28b86a0bb0d9cbcf5057820601a443c4cef919a2064677504f854602947c05039a4064b84c375031a6921644a4240998f5e0262209c3cb082540a6382930a9a73557c69c4099832a183c1f0948501324882811c34b2e01406696c834927d930c636d8c309ea7406413082651ea540667d9825f2245402e3729754a01349d44a545c1a9321704a4e4ffd8b66070c09d817c92fb17ec9c1497783c2078c951491d83ba077c23f861b123a25dc289897c9ff3296c25b92769feb5c4c62c4ff38c1e0b4c16797370eca5faa7f5c2d320393f9649d8213007256327efc3dd0e0a576a7e7c5a310f13dde2eb83929ec71e14abe4f599eb2094cb284f59a1fa09647ac40b78a7e574c05b4ecba2b2091c7654f498ebe1e4a793c64130392376026868b11b93c2e123905a9df7091c7684ef78af615f43504eef9e4e3a0c0a88f809dc73e1412691569c233b8c70891629dc7090412c8f7c843f087c88690ff04563b0a10fcee31de6087c7744ee3844a4622765d159048243d2752cea51d8f091c129905a9d4b40dc12090349d2b4e3c994824121fd387e20e841f09ca01fa63acc751c3e090412d90e89c3f43e412790de98eb094c1308e1e97b32f647c0825b1f352f66132825923092ebe161929a974331d45d08baf07762f62562c3a115891abe37f86af0eb53a261b7840c9cff3e0c1298f4e9cc7097c8024e5b81223ffa716c5a927e5388e33781d49c4338848a9825321c13886123824121dd2036361880c9c3b1c1403f8a209c37062409792f92fdd385eacd825904823dea10bce17042e08547444e179cfe08bc7b14e139d063d7c10e8f889c2309347c842cd8cae1e2c01082cd0ecd3836a8e907e98770244b7846cfa98e1b3a4a0c42720d1098e0c28bf284ab098c4a0904504aa3cfa131d03729e63cca125c0350ee25e4a11fc23f0495094609f81810afa0cea125cc3b0496098c128424b9e96092c7b44e0b801a03dc9604e09ab1e1ae2703c8572b1e24ea701c019001a02ba6fbc00b2c2d37d631f8641283a08f26f7c29701c6035c78c4dd38c7a516a6ddc2a3147936d619190829b531e147644d97861a588a385c70b0f1a5cea4e1c3cf1385364e6c9982f209d364e6c99095041a410a6c9c211043640ea4aec12f0b4625726c1c7151e79358e7fd8ffd0e2a3fe26a4c78f028e40c419f4d3f8a2e1cb269dc7ab0ebe1f5a617c19507210bce62186a518510b9e09b961e85cb0b9416d8c2f05de0bcc81c8c9b21190b96840935705ca0b9c7fa8c9b213530be84082f11fe50bde617903b05ee3fd2617c2ef05e23faa17ccc2f05f20bcc81d4c2fa1360bbc8244a2d985e28d42858a2c985f145c2868c2e99e75904830837920b926761b480828b6f04f42db47f7857a080c19b47f58fea089411590f68feb460c11091068fe70bec8d9432b8f0a56fc1a88d3b01fa34e402587f30fee1fd4427899d03ae0caa678c10524624d42677c0a52795152e46288bd118648d42cf854b08c21e6265dd8812a3d3296408881524d2231cc1281a4987708fc87c915d04923e2a60fd57703d9263e990898f01f6055a4e9c12513a60c52607d08b214a0c9c82b4485a3ee121204cc5830131301e5e7939b2d79119e2d3888b2642522c23349c987c227225fdcbfb01b6038c7474bfb9d4203647e14bf7a0ea3a9406e8f3a956f1ba42039276930b26149328ab6930b49944c24bf58fae1cec3e848498cee1ad2012c04d03ae118c012884897872a1ca8b8bc297ab1dd49814bc18f561eb497795d0977b0d346504bb9870a572443f4b8583be07841464b81abee4cca579c00b28b92ba6387930a957738d4563875489bf1c3c26f8b6a93eb2aec3d78b49073a27d2563c6750ce64bf255dc3a913e92a6e08192f72f86408a541cc930a022922537cd85181929a61ac95f094af328428b8a48949b003404049f58f5e31541d08b2893cb3174b488c5e929f070cb3e485b850e5002423c5af25a5211609d81c30371210e5fb86e490831514be3481f87c65d82403c3dd299119b617982f111c107fe0ff89e51cc519ae1b281808cd31f8c3f084071df918e62a1853f0eed18d60b980828a832fec61d83bf1709128e2518e668a37366c73785491cb9128e73787971c8d110639f954e85bb07842a185410d9619f432d42b78d8a51320ffc4a10945049e3cb8e7680e30c8c5fa402b80e2380c0ff802b1ba65bb409341ff80e2380c12c8d62824f096c70d410f8a7e15142c2857702520602038c0711a7e00ac6e985e10bbe16142bb810f19361a046cb9283250a588c0048d63060e0c340ce8e07072638240c08151152a2a6c10c823107320ddc6f78e17153a38341e596c0821f3884087802b1ba6010c71089492506382433b82b6821f00ac6e98d97024e38249378e1103fe385cb7393371ac60bfc703819d021d) (ReplayFast.packedGroup 6 0x2c46c4b95c2908b253c2eb884495e3180c2d495a709fa111c410889b2bea246a3aac7570c521d52577c371110525d61f097f6912f25d444b969e95db16c4294848308fe163421692ef2e7514ce28a853311161fda0d1c1a10392068a4fbc3a7107300dc67147f78b5201ac9c444e387ce051c3c7860d0a521fdc65a97f9037a17842f384e3109a188c2c947f787ce051c3c785290c52189442698330bce608c2ec4037806e2dc236bc4970dad15c61e1840a86fb071c66f4037806e0df4810828885f708bc9ee4037806e34341be8289107215c417d8a8729de2304934952913ed0bee1b3813f26562a1c053850d29de5ddc46280fb117a1fdc63382fb05e234b42d0950e8fef0f0c15e98950fe71e2c19d457185120df401b8d0d1072184454380a718ee2f4c3fb8571006e343441c8a8715da53bc053850d2eee231445e85a1192e1fcc6334aed806e343441c8289150e53bc2fb88c711d230ca2b8c839150e15c401b8d0d0c22029c3fbc7e10fed27de69691ff192d1fde01b89f68ae32bb4144837d006e343441c8c770bee15c43fb8bd08ae30a241e4837d06d200dc6868839150e53bc46688190a1a029cbbb80fb0ae2102c0bd82971af515c601b8d0d150e029c4fb84090ae12bb6144837d107229a6308939914d120e641c837d1a52071c3ef8a87006e3434555c0a72bfd27de68686e5016a2aac7dd483993ee0df40e38d2889b30d9c6a7437d96e200dc6868a87014e0df415684d90fbe02d47c8829b18790df6695803706fa13640e28a8710723432568c0a70bee122489f983a86fb2bc454380371a1a0df426c8d2b17a604bc67a8d1b15a2389c6964ad18fba1c3c9b44aab8db634aa546c50900050df626c803706fa071455587df2f462bc467e8d0d150e029c0358f45151a3aba555c4d906fa07144fbc0371a1a34ac5438839814e1b9405a96c286fb2bc45688aed006e34342fb84d9155627dc5438cbd1a5a2f4c64b9025088604bc1dc83510f0a20e468d88651caa0df419449f79556136401b8d0d1a5a1f745438d2b17a627dc0978cf515d2346a576c18903162eb2555caab006e34342fb84d9150e32f46968bd30316110ca2a987d1a352aae5558ad1a1be32f2555c4d9006e343469687dd2cb2255c1e78363150e029c206826d0dca02d454dcfbb049e3df22b8c5711a55136626c8b7082570d54095495b814e256a4c7d1650a6d2606990954289b32bc469484d9192e00dc6868a87138a30f22b8c6e5016a1b6c1518f8a89b32bc401b9133131e554c6868a87271602ec2fb96731a521434a7788c11136319c68d848909b215c42b78980931f2bc454d8d29131e44ca54dcd2917a604bc54d90e922652a8e2f185e5071d2a6e6339679187929a63f08338931f420464b495793ea50a241ac0cd1b211fde82f8b9e89bb20c4990956686b3030422384fd29f900de8998037204243cc3fb95751dfa0d644fb8a8686b300dc879913330322f4a01bd0f30fee55d477e91330bf6476c1ac85b30c5a13bc28f8b71150e00dc67e8189034220d4695958909ba346a41ac5a52b02326468e8137170100de2d98c87307e00dcbd38129002a02021accb7115e20d6487987f7226617ec8ed95811dfa33f4aba8d2d1a56325ca34895686b32bc487987f72aea3bf489985fb23b60d6431684ef0a3e33f454381a11a561a945764359997e33f465b812f1a5634b463386a50f06040c1ac93ff14d11fde87981c517a643cc3fb87df226614b4a7c857d24b6487c0e3883515462dcc5ab812f0f06500c5884835a1e6071c89987f70a5a1f7c90f94f90afa496c543883519fa2bc4097958100d6500c6968d3917f920d687987f70fbe44cc29694f9196e404a3fbd0f3150e071c8a787f715462dbc59a8d7f16211fde87981c70fee04948a781c706de1dec0e2883515e258b4ac48c670b522a6a41aca87038e1f7490f89f68fef34ac24e87f721e6453c54381c5038e20d45558b9f1afe2e1a41ac49d0fee43cc899914f106a2a1c0e281c71a5a2bc489b9589192e487c334898e906b07140e383c90f5e1f743e8921f0afa348c41a8bc317a127de89b8d2a906b32fc5438ad1010627dc35d8f072b0a2bbc41a8d18a29f43cc899937b150e07140e38d2b1a5a2bc45e98e278f06389c61e5133a26632f24c7c98f26b5451e1e892d685730f3415c51418fba61a4446513795e233f4a8b8c96a2670e845b84bc395562f0c5cf50f3893a1fdc69450df98f62f4a576cbd319fa1b0468d4aab95da071455547f78fee2dc281cc5a12071420ea8a92028acb2e7446092030ace15949c850698be255b282bc9f50ff5409664b94b117a521e63c197068fef0e845b88cbd0fee426a42ac6dd286d1fde42a87f710f1408663b8bd28fef0d9c1e197d9027e404c15e823525d61fdc2dc833b046e1e2c0108119312930ce3d7878f2dfa52b4375870f1866346428b88c8a0270ea46334c3f85e20beca874bbb89da01fa43cc8791776325a60bc4910e1e52a4b9d4bbb977617c48344bbbaa5234b243ccc7717a617c464b85a1282921565b88cbd10f22bc484186112412184442a8559177623149908a8717a65fc40978d81187d2eee2ac88c526422eec0978a871b02305a2b9cd810ae65c1a43cccbd15e2420c68690df2aa64b3c0a3812510f234b43c796fd26de101cbeb827f3055)))) (q (q (ReplayFast.packedGroup 6 0x28d461b85132e62309a0bcc50d1825059602a816506ce05e4b3654f18cee4a0c99b8009008619acb6054cd8012004c05754cb8122556a989c3511595014e0299312a987299c0368cd2a96b175cc2148f58baa23d2a44c5d5291152be2eb94cc983704ec0df4b1598360e9c58a54a9839e262aa51c6971091527e0a88ae6a92f09b41349369292d2eee32a841f17022eeaa4ec0352361276e28a89da85a358041684c2188c630946108501145552662308032a92f442c3e95493af7e020a332c4610cc9523e2fd921ca917152401b416182ea05842c95255a4aa2d4a70ec1dd1c39235e33b88d6a90b50ec0df547f871251ce3b282d6a8e300e4b7d546b9af615ec691405d812e033c02c805c966b070c59a4473a97a11cc93b54658af61a8202cc059019d10960358c2884af05cc20840338cde00cc212971104ad2eee20e8bbaa8bb078491f910a88eb11d4265545b8cde00cc107804d08be5d5cb4a4e9388ba199270ec6811c3929f69b884c8894312844f0c50d13c124c64988a7c8de74f9ca6586f2811319f4b6c402d811203540164a6b8d221ada250ca6b0a163a4a016c45d0942198c0164a6b94fa144453554238cf6527a6aaca03152a01ac5854cf7864a508a59ac13b1669141e6aa8cf70a0e341aa2cc50714f5293e527806f144d514e55e806b18492b860378a7093f327e40368ae08c6f18dc2f4543f942e02a45b25439a8aa0d8c4fa540d891250321dec3bd076e32b2a1bcb770db62d8a7a1c0a5015629fa79ccf211e7215247a15429979e12d4374541d8c82193c37049118da61ed245ac427218522761d385f719ad135e24486ed09ea181445a889d12225eb426b540d8c0e22d441b889d29695006249926d1ffe2a8a9ffc03528b202ba10ac21521b94fee66381ed008605ea840d623210207b240ec64110394fe62d78036a7eb079c14d9036a7e716bc94698311541254e3c88952a7db4d246314ae795ee1b6c57353cb99d21b6c66b4a5f874e02940558a5ea66b070409d9334812b02540de53c7877e5cca9dac7df11194ec69d28a2900de29729d2c06b00d23042981c523089a3c04afe8fb0908f1f7c9ac45c189f6169c3c386ed088e17023c5c3d1038a104219dc5af027e211c981878b0ec60cea9cdc35728e14e461a29470a71f010426351af8b0a160c8d741418282064445c53898f0a0d2c3cf5381839e48e29bec79711c14dee1ae879ea6f3046449342bf82260afca164807832a201a086c03102194dd6b1181ed0b5e42029b7c0b50bfa58525eac7ad0baa618c2d7811d17a94d8e9829274a6af0d2c81c45f58bea17dc686534989f61a949a4443da8a210f47fe52538f0a0d2c9294e45838616cc72253558a065ecc9e35351aa92311a722c5fb1c8a1f8c4a7534b81f601947fe4b35966a253a3dfc34b0f7d4d26376872b11ca226c96e9464928b251452d533f82624e92560c06b00da2b0299ec06b00da2ad2994c4f72fc10cb61df832c8de71a343794c839c3e320a411c7b310453f7e0668fde9a930f9c6a442458052091216fc78f3055076e16f81da866b161419a513f89ee44fa3fec41d0ff913661e784d8a61f071cc3843958f5e0e528c1c6790c710ade39882b6a2f30c1c8bc468f8b5e460a2b7c56f0d1d4bc62d492f0a5f3140caa352ef8a8e5a82970cb41261d1ef630287bc901f087440748a39c3e228a48dc5a91235076e10c81da8ccb1994b40456d877a15b296fc1e12f991b0627e86c0a5af1a9c17952d5aade5f0406b984aa59b02446d952cb81760304960c48d1971288670e96c5231120ae91f8a21105548261ee92089b1716a46c552b3833212549a141ad835a461a335c13f0cd54abe3538dcea5374a34c2e529187d22f0292ec3e90e06577cba48bfca1e750ec879523180d613f40764ac7958e1aca08fc11f127d485ebea8002a413033438285272bb5481e08a819697ab2f5432d51dd892a5764215852b022a5e028c3c489230d1ff632186550ff9474e20e841f17752f065e09362a36710ac26551ad8a3e318a4bed4f1254a25f2482d4ad120925661d98958a313387496a518789e2514a8c1c11b127d45761f296a72fb22e028accc91229f2e04b9d5019876a4062846c3dd019a423427350f3832a0f748795137873e31ba879d7c92991437e08a811b298d10ce219855ea14f011c23f5081a51a4972218c4310abd41be0ef81e10515417e94386e0903f0d9440f504d8e0a35ea812c5012301389e71383148ffb387420f955500fd1bbe37786f10ff9408609d83e306760cfc15f82032ffd404e26584cd085a51ca236c50f0b3201b435484232c56204c2364f01a14e53da713d3b5062535ee28f877e9a5b0334bf34d2b87c641ba694c671267d34763c3860523fe04dc9334d1b832a0f7445c4d198872131a66fc7d911191c06380939c87e716641f94cbf8386502a65ec065197532d62fd851f28090f6e3c787af07b62fd24dfc5f526a23c044df4b8f8f1e0f9c5c74c9987d2325cade807f0d9d325e1f4864b019a16440de4bd197a24c1a633c7eb0fa930ce1f0922097fb1f543e985912f092fa61f4829097a752145e8c3e10b2251821cac3e1032a0e525e1cb7d14462fa45f58ad189ee2b425d6d04d20ee08747504b9f806a440c0584b87895a12ec2f44b818e1e01fc9774b7381f65cd259ac5d7036d) (q (ReplayFast.packedGroup 6 0x57ec6148431086621849419233816a1b9cbaa4da78b4628dc412923314ea0ac4218843325060c6a56ac3d10be22b545698abf13fa1684b0580a50536231446688bd10321e7c35e86a315c6489457585010c3203b405d80650452369ca30973924de5702902c7c506c6019c2f89025a5de0e8452c8c0d2bbe31e23e2c067055a4814aa990250b46156446288bd26421e0c92e950f0f3e1da495995b7294e1f1407d8037146e0c74afd926f2fda30a2959c559118a4c849598a488f8b1564462932111824d942d195b70f8a48ca812c5f115a62afc4fe960b069e029414d88c51f0222f405a86bd2ece2b8c575852b2049481697783a114b230340529204a5df56fc56d52b38be2300c412829b00d2559c64691f901f6041464795d9006d49761b08351180548161b0829b00d257d28fdcfb51f3e1e5c7df4c7d87aa31f28fcd1fb2c5e35227e7d26f1251256e3ed981485f7029c28685a112b60bec0734d498a1a58aa3e2c0fb274d019e3e28af70be2019c1a18363188632840988a8f138a3522033c7c5151e2bdc2f88c4300ce328409889c5069a35268c991f91a26140468195631a49019e3e28c43151e0a6c03387c515ee310c54780690be22e3c42d83611f9e3b740ce805527923e0242dc3d5171e3524204885b30b1413e19f96008f8b019c902851720d22314466932110320e8492e891f01760f542f885730c1e3034aa987af0f8a2f4ca30966b0812101c2bf8351294e413c9b789f6a4bb2b6caa99616a40b019c2f8965125da5912588cd8513e11f1658887c480cf481403386112c3e1564462932124ba3284c108c42a4bb554c917c3a11989481654780678c22019a8eec5af245d462627b959099db023c6764d57892a50024c1c5472ae10bb620f8982821b0bb40864b85855a2e12406c0d91019141e2838d56a0df5b6ca78447388e649d2810c6112a0132be0e18cae866b162c19a47fd8986508a2b7c6590ff90cae1958156883310642b74a21a0de2882809d06f2311362e1a58d8a9c27006c9594e0b9fb6404a4c4c3652041261e00c8e0a93071a3c8ee491d8ffa4972236c2a908d9237610e88dc8fef13bc48e4655893a4bba166c5150fed068e1f681a2842f19541664087842e384a012c21d0049019e1e8966516820654aa983752ca6145cb0f8559119a20644629321117a23049b285f10546029448f80ed2cd602ec035806900ce04c461489871306262490294a702ae0cac3b4803701f6021c2199484acdf0e84664566b8ae6300ab32d6532c3e156446293210be20e842b98c0ca98f033403f94c6aca75914aa985f12ca32924a81cd85146d1ece3d99502ac8b0e8452c561fac3e2bdab20d59d19865d52b16cdf90639587e3f095f70672585e2f8961595a6361455f55f787422b6aafacedd21323e02af9c40520ed22c62da88b0a7e3231c47493f0abe3109c85141a7876e069aaf6c48d16c5572677f95c8abbf27148c98cb30a025d9c65c55d595fe0414556409582760254a0d4b37990a0e9c59b55b9898212c24e6c1c12b7109564e68cc304a9242634d875a8b7b04ec125947502f5069e437890924d24b742de85bb034d574667583a716f5242e65697e71a5a02ec671890b19b957266c38c78ab7f0e8455255b982766122ad3c13b26e5333680b91910a92469a4d4c59719990e560f181e1072a26a2ad2c53f0b5e047421988f285330a64501559b823a10d2a95c1c11a912aee1568aba886716b42194b858e060f4c5c28abb8fb61c0c3fd83d32a562f042ea8aba886316b421844358bfa10d2a4bc091292d4e463c29390ab130fa438780cd2b6949ae38796989ce3334c533926b15b92a7e1ef95f291630d9409f811900f6060244ad277006d172645885c911292226ac48d5500da2a7a2ccc5991111129672f8e71094a35e2ab7d56f271556460609431102202a4b93558f81523a3277acef528a2473277ccef91d1a12947845589829a01a46aa53258f522d22933d001301e432a917c1672649181e30381370f0a499ca5845c5888e169430381370f0a1714917558596d60e9c66e558199d20e9c5bb557f977e55de1d38afea92b27dc5b84a2598ba1b04631495f944a257a935ccdd0d822efa826c18901824ccc935891e8f2b348c2bd904c8d83111c27e86030b5204bc06094950d8248bc3ca85c4912f1224376889688df0b24af6416188de058252eca5d074e2832a6dc2a3014a3ccaa5bd8091e7d356e2d994da995f16cca5b4c8b96520d1459c41e983d247fa5cdcea120ee08a481b495f92be32bc64543bd99d60ef45df495f92be2e6a367d5bd0d9d2e6e6ad8b9a95270fb4549556f817655a2ab6c503286155a6281977899f7342c77e8cfa911317cc4444e7981b6038473c4f1381be3c4aaafc361014a386a440cea311024252549c3a703462a4aaaad55509d52d3e5a78a0b09ee2d32aaec4271d515556274857b0ba618b2615cac118552036025880caa9b28ac9ce8a2eaa8f04bc2d19440aa8b12f405a4feb801a00f47f54ccf8c7a333a55dc57d157554c64988a8889e713cc66a4ccf8c8e1b9a279cccf0a0a13cc6654cd989ee143466c4d579aae33fc68784f11a3d54764fb8b6e99db380c0cd450799da141aa8cc05708f5545613591d303c209a4b0255058b1e1a82a7ec09126cd333e66784f119b153de2c28180a9e7) (ReplayFast.packedGroup 6 0xe84033813b074e11c4bf38d2d0176031403f85bd0b6a242c2d08ce319d222fc46188c5119a48d445e8819275a316411a82bf100e3074644807b27ba0bec3518cd70a5657ba2dec0671a5a01442f883a71352185c462888b19a633749d48c1c85d36134174456b80a20b8a238c3a100a20e9c65642ed83d60c72174c5b50a5617f4215930105da132434c936e857f22c415f813b07c62624a6397ff0b1a01e46f142e3874e299a12ac81b02f5085e4788dec8323078c9cf41718c261444354942a80a301440b8861500cd05c60b88051042e019c63b819104aa00dc4d681c1027661d42eb8e491931095608593911ada328428b8a3e832305c40338c77038204ec0c8898d06d24dcc15c419182e2019c10b8c770be206446248c531b0a2f8a0c8c17100ce070402883d530ea179c63b836908160a5c4d780950afa16d43eb86eb198a296465893f120d105c603381c1027601441ea81bd30f20144033821703820f542058615027606f4c3a8193032231dc2de826b19e60b5ca0e980082cb17c42898cef119501460b8806700a20d0c0b2821718ee29642d088bf118623144669235117a206412a93ad006e332463c87832a1e1e7c3b48c0d0d5632c49808cb305f602ecad5425598ee31520b8c165042e05c2028c05100ce07048a341718be20e7c62888df18dd0596028806703820da48a340dda6e605ec40d80151b5e5b6432082d72a59021e1e886ce80a30f444128067010e05b41b4821718ee070409d860f19ca56f40de88d10bc20b3c0288165121e037420295a12152423c82c8377064e312206ec067104a0da404381c12b7a04ec46881bd00a2243c3078ce50bc2059463b8217059e05b42b5861101ba03343268c37298e01ec35d8539210a414484f904121623fdc19382e9189d0376033882506d2021c0e095bd027623440de8051121e183c67285e102ca18443f08e0c810f0f440338825038204ec3078ce5037a1784043840504e2218482c945f1d5e087449c90c0810f019c63b882506d2085c0e095bd059e33942f0813b11a206f42b5860f0c2205c406680c900fe19340108087186e037412a803f00862fdc493853884ab30dc1b4861105c614e4493803d04a90b8e8429051213e4104858832705c6313a06ec6bb10d658342388927007a2fda043c067038204ec67281bd019a193403f95bd11a20324010856b104a05c42f0860f0c2225940f28939007e010c5d68087124e037407085391d7525963f0920a92731aec2da957a82e3019c67285e10bae070409d81bd2b7a0da410b860f0c22077c143805b298e0334b60966d1c9216d40b8803719f214e47fb90b1216a41d4001810b0e3a08bc5f7482587a22092487c0391f91218614b80bb0ad617c406680a5186e1862412c0670382422c207481b82fe16d4040800d007236ba3e2c715233115ae0338c770ad62b52359ce49006d195e73990008ad7019c30887e10ad515be7468f9f04623ed22b5c36903824ce215cc1e30c8a077432b8938842f019c1b3952b042e019c0e083cd25c604ec3e28e49148d085e03383cd06ce5f6410b856f20b9085e03381c102760f340de92e32b7a0d9cbec82171c92531a10bc06705720f341b381c12b7a5f6401b920111824b7410b81290022417210bc1c102760f340de8c7706ce56f4487805b305a4b942f388d102fe05ec2da94e305aa206c32082170d6600e41389619019a31c45f942b980ce04ec0e08367079a06f4ade97d9298e070409d83cd037a0ae408c856a8f8b070409d83cd037a56f41b397d9298d15ae1b38de73089019e033856b104a25943e289ab020618441d38860904b15ac30881d30f8a4b3c1d390908f8b019c3e2856b8752019c2b589f50ff6019c6368067135628f42ac88c5264217c463e456b875215ac4d58067147a15644629321104a3144c108bf0904b4e2cb3980bb18c614042f880a50c320a6c5f8456b93561564462932100ce2b546d38d1b0ab223149908c5518de1ea42b5956717e115ae2ac8c550316231499088c10be203ec082803717e23604412856b18ba4894aec8c6329aa317a68dc559118a4c8468d8da782060e7c0958c0c9a37156446293210be231b463ec57317e131c65f18bef28f62faa56aca59073e28f2562c8d5271526ae1d489aa948f48dc01b49ab80ce2b32430c39f2ad656dc0968d1b18e11f161d38c588aa71444352957c894f0ea4562448b874e334a225c3a719ad05061b8831680cf291c2ac88c5264222f4308886100ce346c0a2857f07ba05040ca8d2b0f8a15bc43c844b13ee055c36692f101f6175497080470aa60dc418e444ba94e21e2224c5f1287a108c28289ab0892112c07f84a70ed61db42454a4780ce256e1d38adc90f30e9c644486180ce10ca3f9c3e1235d10ce1d384328f8b0e9c03387c507ba0f8c1f48add195a32245238cea8f8b019c1d38c1d19d21f141b88067074e2b742f88611216e21e467547c580ce0e9c60e8ce90be21f146c28c888f8b019c1d3955108670e84656415985821fca033c15900ce17c4219955312b62be46238a911946464c27785011fbe349a219c15900ce0ab42f8843306c64092219cc7d2cdd056690283d1032a1ecc3e283630686019c15685f115aa168c3c1960b256656dc46088c50262543407d810526ca22f499081590ed200dc3cf8da700d2))) (q (ReplayFast.packedGroup 6 0x4d456d812f25965d6209ac61100ce072c0038eff02e222fc4609269296204d20b8ceff06c64b0c57c92db277904ceb2280070bfa05c42d7855d023a156c3b495d9084204cc66283a5196104ce2f880672c8a001c0b885fd0aba1da408e95d90b5e156c210844906d21a240cb8133117e230446292692962328452b96611919065e2f8806708923bfc3cd8d31032e232a224cbdb178e065c3094171ac8a019c2f883a115b62ecc66285a30ab204bc4629441111602ec0608cb9092248a4658817118190e9645f81978a2e1a94a0888c4826704fc1b383cf30ca566c09941578fb6255a09acca3134e268c55d413382b203fe4a983a481cb3e1c2048fb0802b00545264007806e48dc0ab80a50266039409a861900ce2e5c2f880370b2e055ca948c6f282a314409f83670c2e230c770818901462654462888b245a03ec07f8197000e318c3828449091e317c2928c5d11c62fc2292c7050a4a48ec03d88a2891f1c1424685210efe02ec65e94c08893143428989e4800f1e0c4c989970a0203040038cbb2fc6317209ac13301ca055c01b859700ce17c430b88c711d22e5c6368449026a5dd462844498266055c636851700ce2e5c0c480370b2e17c430b88cd10321864637941518a20d9c09f8dbb014a23dc07680fb00ca48ec5f8816518b904d628b87af2dfa1e3c375870f295a23245f5413381ca04d4a9484490312039409a83c916821ebc30c823506d2055c01b85970be2185c46088c524d222f4099813728824ccc05d886b014a48b407d854b0b6e4b8403d923b0b22537c387848e8a9700dc2cb8449026604dca2080bb01ca04d41e486110a961c3c60b94df0a765cb22a5c157089200dc2cb85f10c2e23049348189026604dc99988c5117a123e6929549187104ce0ab8037089206242cb85f10c2e230c77080a31182039430c813527321ebc1e487b7046a0da41ba83a7134a26844d38a570266324c38794df0b22123c64696a9191e559407d923b0b6e01ec970448f82ca300a224c0e5026a18649cc80670be22f6c5d28d85171904d630c80e502ae00dc2cb853d0be2180423585b90c2e230446192691dc222444128189014604d4a0a813713d2279ca2093332b3e02ec69388b3091a1c1468a939d014e112468241358c32039423587f11805001e28988c1113649a4b86974501824ccc2478cbb026a152c003876d0ed61bba3f8c61901ca11ac2dc836902ae00dc2cb85f10c2e20944668819118a222c15688610e0a05946469721273a323c05d850d0fe121866498a8301824ea464687f1814a4f543f848258b7218641b480e508d6019c5d28b8d00ce00dc2cb85f102ae185c46288bd055a1af41a78bc7014a0a6c3f88f810a0202d4b908bcc8fe3029414d8f81230214ac05a45b98c32039423583c506d2055c01b85970be218443f0840d0c2e231445e85b91a624d4465145b980ce17c430b88c5117a5a3c46388e91182226c93494151942295c601897f17ca05946498c8f2e623232235c977078a08d41b485b882e3145c1548170826749a4ba197452666123c1e0813502661fc20b8c06d0d5205c4b33846a90370aa4a92479b9dfe3412072c157006e165c03385f10c2e230493480e518aa2e5c77f94b118de31444fa83cf0f1e241426d40e58c3200dc2cb836909c20e843cd82ad01ca572492b8cc881cb0da409f85f1006e165c0ab8617119a2064052922d01f630340528165053632c491d80651a9203b40728cb30a0202ec960479b874217c401b85970c2e231445e8cc50f3631e4aa48c0c8f3718641d084e1027e055c662851706d200dc2cb85f10c2e233440c80a5054648b407680fb00ca48ec65881651819186640d879b02ae00dc2cb920102aa2b3401b92010b2e055c0aa861100ce072c2f897a70c3254a4b0a8af6903700dc0ab879b2402165cafb8155918a4c844618ee1118249a40c48105025e511c0aa97ee8f37055c01b859700ce17c430b88c526421e6c5c6956715591e6e03395d482af055c01b9583253a055c51e464d84b2398a30ccaf91b0e2b4a309cbdb0c262f1a0abc8612c8a54a401b964510c2055c2f8864d2402230c91a86191522165c40d46198b2e0da430c8235078616e6975813f02b262542dc81190f3654ba0abc82502ae54a45249201118a4c842cb85f1282a529c4ff486190c22a3c2f8950290d7190c5dd4861ac8a00dc5248a690be2209490088c526422924a538b1113f52096308806721d1206e6c38a488d3304649d0817a8c9b019c50f415780ce18440e589ef020a156446297a72642055c50d461983c6077471346159dfe44da2b5c361188513861d08067176511c6033839f172d019e03384711a5a039c238856b00a218444ba80bb074e17c427080a50c3216f614d8c1c89c315ac02883a70a023372073c4e100a20e9c4de80e689c311c43db80e707ba2d0217dcc3f2ac9039e02883a719d615ac02880670276183c1d382fb0b5e11c40ca97e71a5a02ec03f90df19ba1e0c45f85011182230c466889b112220642de861519a6576466b80a728665fa407384450842019427084811332157a30ac53f230e59dc30a8cd68b7b22fc466881900a2019c69683a719ba140403f97e7017604ec2f88235100e1a3c66b85bd1839185624385fd2bce1ec42f445bd814e4ebc07393d5045e55f217dc56b00a2) (q (ReplayFast.packedGroup 6 0x2ca2164c405080e079e0f3825304c241e20f3d03704b6411207fc265235101e603c84710c2203fc0e592ed26561e3c92d81e705920d0c20282cb0be21122165c5b914290b263d796fd25da1e3c92d83c30ae23804385826d05920cecb1188ef146225fa164c98b1a8e364a0f3c5cf162d03fe03c89c306ce5bf4976932b01fe09cc164407980f2554c30890e900f24fdc23541978cda2f6203cc079165228545bd8b1703ce0a6c1ab8aa500d20d540cb9739198e22fc20384031dd1065e03c8b1716522dec1658357154a0d5450a8069259e2bfc0cb953f055a17ac01b981727e90d5e50a8b1705362ca40f38367132e0d5c3c18ed52e724dd401b499796522c5c0f393fb06ae40ea47bc24d22a90b2e03c8b17142a2ddc594899716f501e603386110596072c03c83c3055a17c4033840b0686173c224c3a9147a2b342248b968b9f019c5f88b8d2e962afa165c079055a001c2d7908107860d9c09f82cb240e01e420688f70b9e17542eb85fd26de3d0cbaa8745257a1cc439f975f1c3e1b9c33d855f01f6046c03392e104063f941498b8d0176353247bc07907860d9c00385af210204fc5e588f711c638d416597d912a6404c32d94e5047256724edc29b1f21059679982531e5901e6033861100f2072c00383c30fc2104414b83a900ce28f45668c6d172e2fc405281650a2e01a48fc977718ba581c62f48f78b5e276a03cc6110fc20d9c1e1840f081a019c00385af027e0ea451e8c6d172e2fc405281650a2e062462e88f700f2537234dc3cd06ce0704205840f055a54ac3f042c987861decb7e89f5027e353c4e182c904fe1a6c1c8819913de584caad824293df31d4ace92ab2c22056cb2683852476316a143c7db050d238ebaa924318e911c623888e282e30c1c0b849e998ea5d54048823d22161c1cb5349e7a4de252a4f2c58f08f523ce1368431b016589219dc4db0f1e4a3484088ef2c46158426885fd04fe3804b4b4079a40e01e403d816706761754af092e1047f09b413591d281ff0d9c1e197d9027e0b2c9fb85af0a7e18344fa878f30c613644e180ff2dfa561c9b7870f04fe23cc4f2930108621b94477823e93cb45e495e823e93c330ac51c49db82365bfa4d5d4a1135635b24ded313189926be2fe8aa0935b2c6c6008b26935732842888b30935300dc2f6813316921e6c4758b7a932b2cb46d48b3c894326542508a7128b22a224d2c06d15910bc65588a2300d62f9a16dd01b05de0bc416d9006934704dca10834f264d2686507806714f5265e3c18996933302e4424831c80a3327c0288b3a932f0d5c300499593c2276c67f85091a1d264e1b0947d1b0126268a28ecf044a43720c2cc6f18a206145cb456586c24f341a78ac289bf04cc50a86eb09be2bfa1c6cb7b0f06285457f8565142a0e3457f4095838202524bfcb29000e31a24bac1c5079a102a4b2ca9706a22c6a4abce771cbe15246cf495196360efc57e4927863a03cc18a490f93e228e450c8c7b144d242e29591b2850f2e3cc2c82872cb1238e4718b8e89bb041426e97ee920b001c54548f1841a3b0a45fcedd08123bca1c6c8eb071a17bc05d80c1117d238ea3696fc91bf44948e382251e0d234664e8133167115962b28b769037145440d48bfabda2daa04ac3d1012922ce4a88086914731040998b1690c3501ca74942090af13840038c40904b1ebc95283908fe315ec2c781828f372f5c0038afe8eeb1f7c945476b8fbe583a377c5a300d24a548fe4619954a2dd459c8b7b030a2bfa1cfc133073d18062d086a727ca480a2dcc5b90c0118562808b5e8ae747f499185728c27420c57f460186ce2ddc55286a70a2e01a41d2907508f23a821cfccc1073e31a2110cb9b04423a6c11790428a4b14945894215806e184c0038b8917da4f4455e420b8416180488282148c272a5458c8b0316fe2c4a270c4e11625082e3008ec304163b3a300cee9220a43fa2dcc2a916ed16de06085c48abb4d74a4145598c820b4a212c425146d152e5bd8aff154a061459c452596322a5457d81851609138658c96ab1609088e270803684432e6c11182211d4d13862708007162d13865f68bff27222c4a247c4ff0a2e2842238c7af259e101c426444980d2065a1d2c3a5080e100c8d143a5abe6430217dc2d310fd055e18e8157062d065e2d1812f252a57320b8c30526c6157a0acc7731921055e18297fc82670e840038067176626bc4d68159032e05640b88c550b42019c5d98189026632cc0ab8cc9117e231445e82fb14b105c60338bb3135a26bc00383a5032e001c0b8811d0b5e04cc659866b00ca296445f88cd1032352414d8c0c874b17c466283a514de31e21d2c8bf119a20646628171000e04742d78133196619ac0328a59054635220cbcc792a722aec664417180ce2ecc56d812f117e2314990934c82b304cc6598cc5181a22fc46388e90a162f92040c369079e270c09f8159023a1a242d7860d0a7e215c5ea84db0cd61e3c98d986301fe1c3c3ba84312b4a020209ac015030104ce09a81330752315209ac133026a415c0b8413582e204d40999645073e27d4636851720d21684463908311d23144b5392f317e105c609a81330c2904d60338bb308e204ce00396450bfa04cc2d7855d023a156c3b495d908420e8465888bf0a262314a0886ab181904ceb22813309c2) (ReplayFast.packedGroup 6 0x894778820d1d990896112820f228526ee00889eb137608648848967049e277c87049bb80224364132824f1376277c86649eb80223afc132824f13763acc4efc1e11c4927364dd82611d1608947cd49bb9cfa3d1c10c8f4c935b15dc2c281829357086c74e49a7934e448c1239174934f098412790e6932b47648a4821b2381209600888248cb3196413082651ea1237e46f8995044e08a47794995a76e44324c8c99104a609848ce4991a246096c87b498d84823aca4c4d19d04ca3e2226cc4d90fc125de66793e292df1deca758f492dbe14fc2d796b92d6e017a4a8c951165525ae894825b21f925a61d18b5292cf09841328f4c92c70e8c60e49558cf254f24a6c7eb244116262c18589257d24de7158e3b1b3124c67df8fab0a923caa497d17d202215248b74921a4ce00da478c5fd257a158231bc8410c6d22ce3a3910c90d7262449b821911e11bbe875825f1ef11a263448f5b04ca44aa344c2610d111ace825824720d91a2612f8fba8cb3447412f8fac8ca3010c01e83ce8c87099479d45ed99421b6c64745eb9c5232ca2a9cbdb0db62f2220fc553083e17ac27b85011a1d17aea9885539502154c27f850314f5154e5408a790a2e341a20fcd1f12621434684441d8afa163424084b50905106e8ad82591ee90d5689d919100ea46721a2c427216506ce0d982558dde26da11fc1e103ba56720d9c1b30752259a0d9c977131a0e844a6411b8baa571a06ec01103c2555a04ad61303da00fc121407f8d76316cb1d40519a22316200ed60103e25edc941401798ee007400b8b47073a2c9a00bc01d038231dc03c807f165a005c2da8095160e1a9c0288a08812b00442da8c7712aa025203fc01d003e01fc1ce8b2b27c21684bb5891280ff070409d83d5037a0e749884051b0aa179c2eb83d10546145c3c285a10686070409d8c770c1e3d8c72885ed0db200dc724981726de24bc4e5401f80f22ce200ec011038201e406e8087139a00dc1b4868916e6064200bc05118ee0074008839d002d0076008801d006e2734028894d010d0076028801f0f0631dc2f6801d00fe046c59e8553069e2c1a08dc7830f520eecb2f89fb0a2e283203fc01100a2258c0434051803e1edc308813b18ee01e406e807f006e17b408d805116ed046e58d8b1d16421ea41dd89ac80ff16bc08d868f02fa1b942508b9f0a7600e43f0892080a316842f6876f2f5626545988345279d007e308813b00f2007c03f95af00a22de45ae80dd16560d142a985eb0bda1aca06ec009027631dc1b4811904a901fe09d8c7700f201fc1b4811901b901fe09d98750bae392401b83d5037a31dc0068079059e4c443bd876f135603ec80e803f266e24acb0993fb16b2090c20291ec803f004403f801f027631dc1ea81bd06aa4c4203fc011139a0da403f83d505721b3a03fc011003f25ac043401d802201e4459401792aa021a008c9bb0022005c32886430dce58e44ef81b30836617411f401180220074057807e802f004400f8659003a005c03c8969134e019c4b79539026e27ac435975880ff06cc03f841b083e194432185fd144d06ce0d9807f083e10744c88527293526460d986510c861b844c89639147126ee4dd83a712d106ce4b48a69036529be3cb91a69473190c0088a3894d325a400389de94af1f14526cc75148f10244c5486b817621aa51fc26121fd28e6941823e944f3f6c26485210dc108fe4e5823f2ea9216e42d9163049e46a2511c08d28ea556c18d4a1b897a53e250cc493250e131a508c3ad30d927fe1eb92ea93f716845d149f187ae254c9a0470d8e1a35ea4e1c9c30fc127be0e397a693d35e0c64b86292b1126a6a3c95ee8eeb07143ba499786f2416a463c1d3037922fe11b90f2913721bc43a889b25f65a2a26fc29709be13ca42dc24104b645ea3e2c7c52256093c87647c5848e09848bd471d878a4b82377c3a712cd1a6e66a83a716c119b65858b0f26922c62300c50309fa33422e7d14b041e3c122dcd76f235647ac39391e28ae7359c52a8ad706fe4ac22b8c571232a467438b919e8ae315c4390871b234915c63e2919689e72edc38f872523cd137e38e872723bd085e10b84f288e33a347ad82291f6911262248f0f04ca3f4a224c26104be3c6a1e7c3cf04c2097c79f43cf9e5a0994822435784823c942a48f7085970964126900f0a92455a040c493099901e603c808106c60b2a1aac39d16910ceec44824112810a1e10c8f2e810301e40998b17010200dc2f6833b154a0d541ab8287142a15cc5bb435780f204cc58b8081006e0cec55285ed15fe04bcae688c52642360450a435580f204cc19d8aa5010200dc2f68b17169218445bd89a9079a0d843c18a152e0e0a6c0348354867701e4099861106761a6c1ab89c309b21e3c09f8081006e2c5c50a829b2402231c47492ad2f9e2ddc26f86a71a7e5a9c36c85df079e37fc2048426879f183409f89e924de45e449c8305071b463c80a854923410d5e03c8133071a2d2219dc079059704cc165408180f204cc58b8b490596020455283610c22285414d806906ae0f3c19d885b15fe072c09792c30dde2dda1abc07902662d241658081154a2c5c50a806905360d845bd838d0f060f34300835596ee0ab419dcedd22fe5e341bc815b22a6330c5ec408192d2259c2d78081266a0e32165cb49073a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149c1358705012e182c66187590fbe10ca305c5270e0a09ac46d80cb012e08e430586ad0dce149c382826b11b61d5c46c85d312f92366382826b0a4e1d5cb6d80970196182c35688db05022b242f18aa322f232cc06e8baf11b132ce02180472af20d5cb5d8a871a1a02a4605850919f9302e7d6825b1f0d2b26293897d8dfa36fc35c48db8cfa302a46cc1f32b1a302a356c1e10efe17ec65a84910b02114c33e84c916ba011c4be460b83c200fc6708a890bf6182c564927115a90006135827d012e1c142938713223e435487a868d04b6096488e8f510e7e446c116866319661ab446c88db251e21f49f396951d760004c0994fc996711840ad8eba996313ac274857b2a811b0e0338b0883b307648c684c31f0d076625e84b51f09022e361808b03b132a65448392994719846f787ec993f34cc69a85e8854315f41504c978aee53da330cdef1cf10ac6348866082830ac40a04c858fca4032597cc8500ce2cba531ca6300ce282a648cf3b04be410263ec70f129931ee53d9715163131e63b287b498e3059c0e945f38c1e17ca62fc46108ba3bb2629cd0d150e143427b8d1698a3036c06a8e82981b03646064c4f9e32038c789484d89ee299a3fac9f5109908be3fa822f045243ba255c4b9095531260e7904a845f08bc3fa42fda242479417e902a81a741d479d80d31f8d311653d973a987f0f7c4a64c37a08e40fc7e08e9b048a4102615cedb226245dca4c916e982f0e9c5524b9994f20faa013c0271c452a762d18b9885e3485c178495b92b62a7232fc65f0d1608743564c0d9bde3c640688f86971f2e3c8c5824122d92e3e12d8b8e96a308f40ca8b4689e748342794b4596ea0e9c673457187620ed42b88b44966f19f495347238996132433e84930dc115c69c58b3689e732a45a844df8ae2137c39184f297ef0fa43f2443388662fda605c6770ead30061d3806719cd2ffe94684c697ef27bc5a94bdb8bc6175401f804709912bc618582ff28592a3e1d08cc093df0e645a446878cc61174343971a91bb198c23088dc93c738d43734249a2de3eac1249118830b061456640e796ee56041e180e717b656041e18079194254e469848af8c0a1e1c098931f267517ce0a39416829f13c421185f30a7a1664915888f11264d7c457814f1b111c7689f8ad10182204412d93aa87872ddc69783a918da48bc54780a507860da40e38c7713de08d46988bdb194206249e383bf28d216ec3d1882d033e03ecb3a817b027a0f1438e80351e6d0f0e9178a8f18da34c457b89e3078602d45788bdb0aea32841b182bd17e6532c048856ba8ea0c4a1e1ca8f1a62278c0528c6d17ee2bc45ed857519420d8c1e182bd27822fcc9c3827d248e3494060856b1e292bc60e29553304e4cbc77e8ca1017615fc681886715e234925fbca8f014a344c3728bf717b60714c13980104d62f225fbc5f713c634c40528c6d031215d4650836307860af49e08bf315464e1c13e827f09da34940608e551e2e1ee478e4bf387864baa0acc159086a4c142be914e97df0ff474a4beb8bc2176c2f3808f2c3a2f9e0ad817a97cb4864146435d86ba38e2431c863076a56ea5f1c3d7160a0f5ca074bd78abe2e225b7d4cd015e2a24048839096af27dc5b786a516ad2f560158241048e375a4a5c94b183d2f2e0f38165206e4ac47854a35986e28d255ecabd06a22ffa5e4cf3304b63cfa54ccbc902f6099484b8ffb285e428c190819d15312f26132908897672ecc7bf82411ed52ece12c824d22a12ad655a8ba3974609641208e80956b2ad412c824d17652ad677782411eda054479249f393e62ad40368ad897833b6c1268e8c97773a347d58f6700ea3ed25dbcf4504ca431a5d9d15302a2403a5d1cba31d052eb635d921f24f92e8e1268ed0948b28040038a33069e29125cfd0271e5615247df4b9b98160e845894b8f849e45525c4c357006d190e32190b286af0d5c12c825b170b3e9c7dc85491e512dfe79c824d20c63fbc2a4906a85970b2c70b4357999a09944e742cb85960d5c4e749fb93f6093c8b091530f2e456a5bccc9b0d025b640bd4b739466019c50149f1a99a51d43b88d452792023c0af81b6859f03dc1c38daf059d1e7e1fd91a88f3b2e5463583bf18991986368865a8aeb31ec0c4812f0b521e0c3028351077e4f1ca34935b2a264bdc2e187a70f4a23e407e85750f3a1e7c3308418802300444f848bf802222fa38ec0110e39031e00880c6810f0044043455d8022157215fc011057d2d860088b848d9f00443674b5f802258125aec01128b92d1e0089484967b00449484a218022288259dc0111c2520ae008882a92fb00444be4b2d80225ffa40fc011103d2bb60088aec90ab004442a4b2780225322403c011100d2c660088c44962300445e04b0b802250ea583c01125bd2c1600892e095f70044bc04adb80225caa56ac0112e3d2b260089466958700449a14abb80225a0a305c0110c152a560089248951300449524a8380224e32540c011268129ee008935c94f300449864a6f802248fa47fc01111fd196e008865a804300440104a6996ea0ea46344a39a74202244e98882944f1a9c3558d0285cb0b9417c977d05ed282612092e893f7467453791848ca7191432949eb9d66433410c90e0937708944dd803d139a277e132910921b2086475f422584c2) (ReplayFast.packedGroup 6 0x2c141c78baf08dd05c6a72852d24ee16ac4ea80a301de39142fd85e311ea132436e8747085608fc0b88097047a0e240648b2d285a2a0c1b94171ab3a307c0b882b5871610ca0ecd767014503be0e2957481470ad405180ef0a5a00042d9888d2e42124437e85fb03b2501426487472b3a49c49f988d9047e21520ecc4910a5a5c8400084192a6a16cc44685fb29ca1dc4020803f082e131c765873f2c9a118c22e81d91dbd10662d9888d0a5a124437e85fb0dee1cec398921d099a31d4b2b868324e24fcc46c865a856b0ad405197210bf610649878ae28833028cb90848a882f12442fd852d091a1c14a358747243a133402094e4856b028c0a680ef8f2a1f7c38281c911cd028e4ea85fb0146349c5e68b6b2b0a4c3c58088af15d6324c0358d3881471714457957f0b8a030445789d50c12122cae88efd0f065a240e480a301de2d4c4db8cad19120ba41eb8ce3183a4e6c62c823511621e049758203046e0082077c3a7159d028e09b87850916030424e86092d120efca3495131afa06ac43788f9105a22ac2e585bb0f4a1e9c41f89190f821bc45908b53136e26d41748ce30b360ad405187bd183a21841a789a30eda105c20c80ef0a992c861d386c08917122c5ad48af93aa17ec296930f108e151c5808d05178e2d6c5719561191917164ea852d088e17145ef85a516422ab4abf854716022bfc29e8ba5020a22ba590c5fb261e55fa2e2c9d5018217141d38b7b159f0edc7188a9390de1b06b8b8b168b8b03042e285fb261e307414d8ace8b8b1b0406084fd08b217145698b01152639c2580c7df055a0f2c206836306e527568a08cdf0afa14b43ec85fb010a1152031c06300412256b5f84328347068cabb4635a3ee556a1b9cb0116522c04296837312d2151e3ef889486e72c044ea85fb0a8e04943bd838506e655d44238635162e2a9450a876f00d2041c74c4b018a5a2aec3ef957524ee07144fb83a915932e5c5f88acd2abe28f255dc3a724292a361c2887f024a03ccaf149d58a5a26ce94696212c26132a15cc2b903652616266926d1395242634b890892fb25f4870826122d125f6123824f221125de1c4891092470dc44ff83728f871f0c6eb825b1bc91f0e12982611c6d038623f847b2792163402940db8f862612069c0d301b63c340708fc281b7036cbc748db816a1a22330c67d2c9d182e6698cd71362299c60e94c313a908b69228015190502ae11687ed194602aa24ccb4d1696282c9bb8b0888ab18ac49186308157314474840018a4e1c140008da32aaa182c22a80011b461c14a9a860b0886149caaa84e90ba632c43ef80ab0cc251441d3957f16f62d8c5ad839b076e12640b98a150a1247348dd82692e1119868ee84998cc25bd2055c5270e0a000465887df01562d4a22ac1c3010502ae38280012a6a149c2748cb10fbe1264305936709d611546d181e119ae0ea40558c5911b62a0c4d948db99ae334c4d894511f4a14245334661874e55dc55283a726fe2dea305c5270e0a000465887df2a6a368c330860a91534ec44ad460b99a630743058cd6909f0af4551460b8c16299a330c5270e0a0004a9a8da3074e2c5c50a8b5b16c6182e0368a8c8a330e9cabf8b7b162e4954b828b5a89a70e9cabf8b7b16c62c5c1cd8b5b142a0edc284806d1de90c9e116800318a2198474840498092465a116cc0d189d05964eb8165044a087411890d083af0dcc15e837082cb08944eb8eb704363ac2065c0cb04b6098475a40cb9dca094c75f404984c243d2019cc110a12304a012c4910dbe2aea000c5270e0a09ac30580cd04fa0a04065809709a6184438981e112fa1b2c661822d009212743bf85fb11ce1244a3596910dbe15ec2c7858d08a62aec3ef873f16ba196c1c38a8903923ab41a080230232220c1a181730c3600943fe81d70002059401983270d0e094c869432784a6436a0b2c16504a6443c75e83f108be30420b2c253222d00ce3088165006607661298eb880671a1c22e80331d810006389861109a6149c382827d04d6182c024849d0efe15ec2c7858d11ce25f4a35873f019a1f7c0e48281012e330c36f86cb03c217ec2488abb070e0d040658a89004608b42298b5d0cb63ab408c8883068605ccb4880250ffa075c0ec825300010766129911483af075c001923d232a01d48c641d78c36075c89a91390d0e44f20ebc1d7231e43dc8cf945b2785075e0b28edf0d0e3b9a0b2c1d708c6213c4548518804b186c2fd84c92c9610840b281d904be43d475a9005219e037c01241d99cfe3dfc0ec8e831ebe0c9c2318bf882cb094c12c8e7d1ea23d1c79180e300490126116826b0c1625f42938705019a09f414080cb009205940e487df261625dc3ad4165816a0376564825902c9012605a809712fa330c365823501ba04640248bdd16020e9c46d8a14960330747f68b5291b70a7c5644049823202d437386790cf60c740b98048845b09ac305897d0d961c14066827d0196025c46d86df0cf219ec33880b51eb22f3caa595830fbe386414f8ac9045a0722564c16504be40da116c3a70a4e16cc58083a316062c8c5908509045925f6baa88e3016a0104a4748db91b61f7c919823d0a4e07843bf85fb11ce12442c6845303922aec5ae865b070e2a243b3868f0ef5236e293946b0dce1d6246cc7732ff51ab6b7a8c1c8c17)) (q (ReplayFast.packedGroup 6 0xbca3cad2ed2ec51e4601488dc8edb365c5bc46ff843633da00bc067002d1be61d489688def279c60f46f19f9e605a360c76512ed0ac60f082b0832306440d945cb83c61d8c32d45c589ee50322dec2d91fd516761eb8a208aeb15144c343f181ae0e9c04f839a836b10eca5e94d12ea9068e1608083016a563a0a7c14f01de068c051c527019a028a0a7c3a716e206d41d38aa50b3a06c406b83a707da027c3c1848b16c602a40a741b5874e2daa06bc0ef26b256a429781b1074e027c5b18b710aea2dac27b85bd2f622a942ce80d7239e0ec41da83f123362d2459c95e104d64e2a06bc3a7036a3f9c1f183dd16722d24992834902624f8480c891301ae4fba2dec3a716d60fb4abf83b70182473c7f3827523360a9458b457581de40a22a6c67d0cee1d4a215c7490d1106a61d392728283047446c85f90b6640248ee9599062619acbdb40ef828210bc1f680ef262a55fa077c3a7142a03bc1db81a916d613dc21541a9885e06a400083a707da27fc59c834b026e243492a8b16885f0e9c4f7442d8baa3dda0d4c3a716520fb41a98783028203bc1d3842f16e236ac6ed8b5b11f249a496e8c9516924c54abf83b727d628542e5842d03524cb45b5442f87da0d4c0a087b7074e28542178b6b0a4e1c1437481c32afe0edc2968e3101764e7428c452d874e2a4a217c3a70282285407793c5085b13dc1d383ed262a55fc1db842ba8622a4a0a0c3a702820f661d18b2886bb16ac2fc809f0e8a14bc3a8900918ea4b34baa414181de0e9c0a08aa5162e4dfcabb832906ba2d241ec842a86530e9c9634141885a1edc1d383ed154a567c59c9265026210bc5a48c9526c2244c3b4932110ca2e0c19480fb028110be1d38aa516720dd450a933f0d8110b61d383b516720ec41db83ab01de10ae1d383ed013e55fc5a4938b259e4bac904826b0c5228545b580b5053e13dc0548f8686e70e9c5b140ef874e027c5b140a38e0a32c204fc42b06e6028c04f852d125a285453393b50a8e03bc50f842d27264f445248a59196e28f2216c3bf06a238b42ba442b813e275454841b1874e2852051c1b101460dce1d3809f142906c604f85fb261e27f2051ca67013f028cbb3852d013e275405180ef1c8a3bf404181b086834c64219411f808202ba04fc09f014627540778e450a5a047cbb381b1ab0a122c27e8003036201ac60b411f93aa028c0778e45013e020a070cefb1d69027e08f80a30bf614b42d8921f0856038404f800b001e0034217946f068257bc23d85e5096600e42c7979b2c81027e070842b243e047c05189d501de391429683730e625ee421684950a9a027c261978d08fd153611b8432885b2c2cbf2843286e70384215811f014603bc296875511c61bfc37c81dd06e615341418b5086e717ec3048495098e10b459d843281c310ac90f85b1023e028c4ea80ef1c8a17ec29686090e8e0dcc07083410b8a12540c9963f098e5064216926f0b79171605784cd03b2124c4e581e104d22d421a0c00b068111d60158241049e38da215d21f023e028c4ea80ef1c8a17ec29683730e7e1d3421596e711c600f4a378bb529761794a0c8370885711d419340e18a7e242c21580e08683003c00689a883634e944ad4171a8f2518a08fc0a3036a06bc0d889d501de39142fd852d023e05c4a72946306e607641a085b1243e106404b86f10b8a08f2378c1e10c8e193c3658e0a8b8b539420c809703c209aca6388e3175e1b7c39f92bb16b90d06a7290bf0bc610cc5a08baf164d0b0645483a71111076693789d1099505c605181b1035e06d40b881d913aa03bc722852d06e60b041a084328a9b090caad8c748683003c1c58391058a2f6c42a8c748583275405180ef1c8a0dcc0b881af036a002c0d8811f0a5a0b04aad947500820d0449183911106046a1a0c0a301de10ca160c0a3035e06d413889d501de39141b981b102e20764007811f0bf614b41a082c10996272c2179270858317ec296874710aa18ac16082a0868315345ed83408a9b0dc44e58883008a13242f18341872210ca0ecc11f13aa028c0778e450bf614b41b9854d03b20d022a6c63d0016556ca3a8587124610ca1a0cdd30c9218f41b8801d0722178c47a8bdb0992011444141d98dfe27540778e450bf614b43c8820512a60d04146837312460bfc4c284190e8651943154171814606bc0da800b001e06c42fd852d02e217140ec8417099a1b7c2a68cc283b305c405181af036a06c408f89d501de39140ec842f24e2011421c85bd86e2161a0ecc5c502e2028c0d781b503b209ac13e800f0362047c4ea80ef1c8a17ec29684c90996124c9368aa30dbe0b1432d87770dee4e843b680432c4e1bc41d380a513ee16f44e7476d814603bc3b680a313aa03bc006800f00163914296964f0de2189cb9f95ee8edb0e9c0528c1d0536533a37bc0a313aa03bc72283708de32d4cac2848b2ba22ce4552959f088e362a2e2c171014606bc0da800b04d60a1400781b1023e27540778e450bf614b4aad94750082171457784c70eaa49b455181d72975171620b84c70dbe4ac42a6ca81057a25b220bc84f24d905c605189d501de39141b9411f93aa028c0778e450b5605c408f837282e314b493b89d5014603bc72285fb29ca05c420b841908df49bcc2e4419ab3a1d1c4e544178a7e18242f4926d0192) (q (ReplayFast.packedGroup 6 0x4a0cb27423b84823e2204ec7df081a027c05a8243013a0a0c3aa409d813e071405a824300020274baa87df081a071c1f684730cee617441c82832a461d6430f823b2f163ffa11dd75530ba090c11f860904761b4ca2183572c7a010cbbd94b3004109167cd8f9d1e2a3e5474282451f2d07de4b38f9b04be44220f6c24f1f7506167b682471e9904f6b238f7c8273250c98441159a222c7a028c05b02720144663927b022a0f3a09cc13900a2331c1e7413982720144663805b0dca250c77e813d00aa364c5f8405581060154be28c87041104f602d82ae82730144663805b2b3a5d5436581152c96025462d41158ce2200437140959dfa1b92028c09500a2037402d929b2a9e4a34b1188ef06ae344401b8c5680a304540288bf1159a2ca41b08fc4822b344444493fb195e025402d8c6d04d609b413381150d46316c9138efd0dca57e40b288d8822b025402d826704da09ac2d98183027a04e49fd8caf02f631b408a8f530d76489c77e95f91376236208ac05b04d2103c13393fb1286351c4eb8bf0812b10c4b09980080bb17ec65a88e709221c24421405b80a2025402e805b2c2607b40f79621001618fc7ff980080b7016c04f80b500a2017451e805b012a5e8c08a959d2eaa095c04b910325a9017604a805b013e014451e81c7038a0ff405a81852eaa567436c800105020efc174852f115e07dc02e8b02877f5e3412b42e980a202541fe8a3d00b6027c05a81852b3a0a04193418580b6027c02880b5012a0fe41fe81c7253604940c2958d001600e412b83c5156a129c54b42578d963ffa0c2c1c72536049401b928d013e02d41fe824306ae1a04acb800b294a3ffa04ac05100b61f7c2098115082210340e3836e80bb016c04f8a3d014a22fc5e1405b80ba016c04a8115030a567417495e107160efc2a384130366072c70180b52ce21b7c36e84c318f6095a1dfc11500ba0cb21cfc019001a02ca196c33b065a09641298241206a573c798432da0b609341238f332b9e40da12bc25718d1098e0f681ef001a156212bcaa104c50456156805080b7045402d83d300a10616b09809480b70254b09818500ba0144156959d04ae151c02e841300a20ab4148808d051a016c067809500c2393c9b58cce84af01442098547055a025402e8a3d0e661c0c3828ecb174214045c98c4b077e31920c2c05100ba061415690f0830b090412990e2812b017402882ad012a31d202ec05104ae01744958185055a5d520c2c05108260174495839f04ae06142a3809122160ab43fd9631087e2e8202ec051055a095c028805d030a15949468d972c4223bc1964565873e014412b81850a8e104cbaa9631012254a43ce843f8826014405a80af12a21a3c003439f947a01445f8829b04ae01741e283fb07ee1e7c130892b21fd095e1cf825717e10e7e028805d2c261b2c1fc83f71cb6037212bc05100ba584c0c2839f04fe1cc439a872f04ae186a1cfc05100ba584c1cf8747080e1cfc06e885904410e7e51e805100ba584c365818508260e7c5c58cc3055a004c04b8be508225b040b981f6873f28f4028805d2c260614209839f04ce09f4ad88173087e1d6caa281f783ee592a21fd6c10e825334193439f80a20174b098185073e05cc201820a873f56c4028405d80a20ab402e41f5806a00f40bd405d80ba532c028905700ba4a340c28547082604541e28c6904c616bc9f985fd26e235040fa8bd72c5219048fa432d86ae4fe45eb405d830a151c028805d2eaa0ba420687db18d2238c05a868f04c50ba6174805080bb014402e82e987a60f1408ac051073e151c2098b1d15fa2c6ca1a8b2a80bb06142a3841300a228f40d9840d0fb61cfc398874518d2098c196805d0bfa2fc47f2880b00c209f4174896f23622a8421f832680bb0cb42d7853f0d9606cc05a881d199e1b9c6b392bd0f2619ec02f855f05260454063805c865b16bc365800b001a1a3c661881d311a278a131c41300a200dc00385c70b2e21920c2c413111a01441568a3d0a8e098c14d8185065a0374799961311f10cb62a381ca83ef0a6c0fb8f4b04523a0a0fbc25f1fa2034475a4185947a01442098547111a098c14d82ad014258840c281cb1795061602896210a8e0f140c281cb2b6106162098547111a098c02882ad06de102c0c2893b03ee018413e827f12261d142758565172a313463593130659159651e829b082640842b28df11725244e51e8547082658c43ab879d09de1684b439021118a2e444c08aa6830b151c209873f2c6206143ce426397da2f845be8263156103fe07f8f90921b273411289de921730dc82248f984ca41e246ec98b30162f2c3a386b291633a7c1238e9a8a8f31a40338b288827014420980790eea31a2209c05111621f7c15684130a8d23665e18b028a8f28f404f8051016a1f7c2a38b23160602a44ed4547947a027c02880b5014a2fc414d8acd159201a42a38e830a5e020a45fca3d05363a0c03489a49163014403c8c68915f1d3c3a09754911b014415687db07a63a22444cabb163d219657e8b2b282a2c6a430c3b507ea21bc43a92dd25f6564c96c484fa18e0984825483f959a28f45128b968f83265c83847bd8bde5e9206bc0ef284e035a3d3caa927911a1e38d86868f4b078445f479b85b22ee22dbc79b2afd13f627e85b68b7b00fc2de42f3944e) (ReplayFast.packedGroup 6 0x9c218816581121e740bd402788120a1c0138345036a14e4202876d0d324a0c33b805508b21c240b28409080a1942384c2651e7914e601384090a72532c213453980aa10140138409068a06d4143876d0d324a0c33b8458869b014c03e421b8c221f741e1416584360592143c345004e01541568409080a14e457b80e70fba34bc14380792f1a3284aad834d0de3194484b4539868a009c02a8409080a14e234fc23d0c7e193c00e4539850e5b6cbc6955b300209b429c845988b2425a29cc2651b063d02143c5392dce157c143865184ca3cd22afd09720aa0864754453991020a1c22cd055043642ea143c42704ca532c1438e7a836b01541568409080a4cdc9fd8cc711de58840da8881300231b4566826d285e358c13281511cf50d16013805507fe1024202834519364a1434091790eda5b6419b8a991e6a39ec790853902a22aca1a2c4050812009c02a82ad07fe0d1432888ef060a4a0c33b84588a7305941928db488b30cdc6218c03298a109c1368c0f0e2a414c84a8323210d0d160da926f17e20c5c1a29097214642b482a90c51ff60c942a48c03187a13442af43459886109c9378c31068a30f413294cb1e710d162fe86f0836b0b6447796231461059682a842704ca532c797412184da09ac7e6402788120f3c0da849d148e09ac136805508121014048924302b6008c020812108b2188c01382250689009e0b28027208905961308e9b208e40cc81f96a30cce5d5a090ca4724860104204840503ea0244a3a815b036a0484135826d00aa0ab435d81650d3e14e4a5f857b0b1e163449f8dff0e123f146aa8ea28e132af401380071aaa3a6a34fd04104c242ca177d10b0bd1018e2c285810a8a018a013c2ef04c23f2c8618ea9215a009c82a4623a076098484b4345a066086474d41b5881206d2090c2ad08121f740908345077e188c2048efd10ce1f74156861107860a5c3ee8479985230e49a48c46868b18441e1865906f21aec859826125ae446a090c2ad0fba18441e18055081210140908659068a1aec1bccefd01690d164ca82610d4e446a090c055055a10242028d9308f21aec77e80b51219022e4be82250e1227ac10c824f21b101561568409080a099c1398271024201540458379068a272c0fa80b3012645944c7841f09b31364127826121c913668b8824722390d16138808b00aa04841398267055a0ffc204834508120de420293fb0eda1a64941863d00aa048413382ad09b10de60458055024209c41398267055a0ffc204876b28e20d1645a95f112825574c0084271f960de4406803f068a02cc049898e811704841338409131609cc3cf83ff00aa04841388267055a1024202926f2946022c9fd876d0d324a0c31e880b09b31a7cb5c85b51b960c1426c480b84e209cc3f894b9176252fc70085390235022e937849d28e222d4af889412aba109c7e590ad06f2022a3cfc055055a1f82045d0bb0116214cba6476b8242099c52347099d66093c75f40558242099c204898b080a102409087dd0f3e1dac77e805524de61742fd860904ce600493f8709299a18f4104405582f601549fd876d0c7a0c140f8476b88120484133876a8f3f099c34f8efd0ed702d4c00469fa93a46c401c89ca82431a7c3b5953304ce0ab420480b52a8a380c26284c30f3e00f4a3a8df90242023c29f8817250e4bfc3aa880188fe0bca3cfc76b016a551426194cd0d3e54ccb768267055a102420282f72d921d5423f8c5b063a0c4c441944d0cf21d8c37489430d8e1f848ae82088ed7099c1568409080a10c494b867d250650744a186e50d8e0024104915d100210241568efd0fc11a7e1338409080a202c2da869f086241bc3cf469f880a102440585b504ce0ab434f876b2d7202d474b884690cb091c6d048479dfa01e469787550d4e310234fc6970d3d202e13382ad0812200669482f30ea91fee05a80af098a023c82f479fa4de02245d8479d8cfa1dd602192828d3f596c34f84bd098611ea3b5c9ad030652e4c1f858b00bd015630485b300aa26b4a5c8d5b00bd1d56c0290671e7a091cb7690428e671ccc7ba826522e91cce127824d1f651c269378267250a00fc93f96210c7e1904bd387b51c0602bc01b8df923ee00ac127851a8cc3459c12682471f325bb488346338c6618c42be929e8b8f1f543e9857d0baa18ba2b2d0e104be3db21dfc0b5077e027480543bf813a0efc20486e5036915667a180a91429151e7aa820d1ec9129e7db825f224d11ce78882471e1d0efe46d809d0dc906d605a83ce813b1f7c04e81b5277d0db61408f27266e19dc00e42819536099412692e8836b1dd4140809d0ed611ccbd1809f055a06d405a80370686285453a8a1f06da29fc7a1934f1f5227f41b495828503027c05a809d0ed600dc23997a305020da402d876f055a06d47ac89492c260d5a140c09d055a5e8c041809f016a1f7c20883bf05024b52239c09d0ed6027c6cb83ed079e10fe04f80b4882702d44e543ed903a371a04ec7df013e02d4156809d07da365cb2743ed813e02d4156809d077e1f7cb2783ed08de20e4a5e89491a820d5a1dfc09f2b3a090c33e8d97077e17e44238c06877f56741f68839297a2524165409d855a027c05a87df013a3842174cf6d04823e0204ec7df055a027404f80b50cc21f7c156840d013a095c04f800b016a)))) (q (q (ReplayFast.packedGroup 6 0x567456b85d70bce58741bc84c330a60e040e5832c870319e436e85cb2bb21dcc1898855133a1fda1bcc0b52b390d16011959d149a0b9437284bd1d96130ca2686c712860ffc15b8bd515ae5874bdd8a5b2bb2156c3f0920f0af615f4b26936b0fae0d1420083fb1a5e586451a43458e4e1c6c23c42e580462f54ace8ad7149a0b941ff8345091e0e0424a80b5097a130c25087fb015e19c48fb964d06f20c740b388008943008cace80b5097a130c01a803d29820c741c284a117521aea250c0232c9a4eec62d449587020d1452680232b3a0b945ea8ad703ea1fec011959d07020d1452682e517aa2b5c1ff84952c3a47dc5f344958046102c3e483c52bb90e060118345149a567417283ff17aa2b5c270840b092a58742f387c9094257741c083150659138624781ca89430ffc82f4495863a0cb2247c345149a0b941434479a2be091c87d4287804656741ff86e5097a11642618bcf050e5934a668e03083911660e3885e883b0be46fc93c9063a11fc62d4345804656741a28369299a4f241b18a4d016a130c25e8e032cae101c1fd82e507fe2f544a182092556186c2028ab71ba22a0c3f0897111451016ace80371bf210121a2c02306890b96011841d080e0cb420e840707f62934011959d016a1314a66873f0fb61f7c1b493c904420b944518c410716001c1808dd0883b2934011959d016a1b7436f84c3098a595c39f964d0fb61f7c5ea8ad71c42107418e831501f6587463c8a6f0702102c0e5815d02d626bc703803726fa310220ec0b500b60be41c289af1bee51d2204c31d070a016a202cec72ea10ffe26286e486f327d43f04345880e0cb217cc2d910fe4ae41c242f79b8209846d042df94e2001c506422784c23d5a111d11104be3e8210ac1f71ea6089c1188e7d04ca3afa106cf05049e3b5a0eac46318be46ea090c0310d0d009e013848f0a062da2078c54501e24a2203dcfb30f2e3ee202ed0a304ca3cda02acdb71b2a15246e44023855a008c277805d00f609b413581d5012a015493794cb09950256277841f248a128202ac05d055a0254697805500f2328202ac405081207543118055055a008c02e8095024208341ff8261207a0c9481941d580f60ab4011805d012a048469780550812101436592ff03a901ee156802300ba02540908d2f00aa10242028427041a01ec0eacd9302ca022403c8af7177a2202090cd2f29e6075204ac05d004613bc20482150e2e109c090809503c209b413580d501b2140c28b8f411d56348401a822c842b01740118055055a1024202821505be140c28b851504463094b988c348447101420482ad00aa008c277820d12860bdc955822285ef017468042df8046017404a42239b2649bc044847e842b0754372820da12e415422c855f041a5b6c82240959516142c27f851114fe2a14b988a7480bb008c2778055055a1024202821b012a08541118a3700ba0a1c35d855f06f25b6c1e7422388120ab4011821b012a2a1416f84f52141085638b86db0e42109c53f826d1dfa1aec85e4095855a086c01184ef08120254213821504da09acaaa4095855a086c01180550812101417b8379012a088c79f826b01aa3f2a17bc51509de1aec10a8c2900bb11646c986e52dda017216fca8509f629d2111c2ad08120de404a9800842b140c287851519f507565168d2f185a143c51941b5aee631a2013c48f1425008e013807b00450566ba8825f1e7101ee15689431a8d008e011802700aa1024202807b086202240ac88810eaa08c44d54159804e0ab4204802300f610c494b86c707fe2cdc372879d2c2602240ac8095083a5db20acc409055a0a5c0ac87dd0436239c23c415988120ab41ff87e1086249bc0ee88a32fb605645bf803680f70ab401386cb289a06d437284b90812008caa784e1080a01546c983451cea025417c84b507fe09b403d87e103aa01e416f8bed147257020eac8a30446537c51c841c836b008c01382ad0812324479d824d2a9e4192011c02708125bb4aa2802304da0bc2011c40508120154013807b2dda02d4aa284b3299a4f2410a803d036a008c00584c307fe075424a82952b864ac20eac0cf2156414417b904121263f1c85a866f041a07520dac0032e6206d4274849584d60bc68328247208106d615b831d070a06d210ac07b299a4f2401380b5098612cc26295452cae5bb402a83ff0812101492194e50d9e0a5415b82f124521c3c27392a90af6485c97e862d13a6220c10a42f1804e539402a83ff24860a5415b86eb2cae102436780af2a8a01eca6693c9000602d426184c52dda028436c82ad080a0a5c24a8af30ac20e1401b8c6d0e5223b497d951f036a0de451d8b952d6231820dad2a905e101ee0138055055a0ffc204840502ca01ec0fa9243015e539405a9545052a130c15b89af036a12546fb817b2206266c2da847b0b1e05fa24ac2b72cae205c18e84950b0a160c2a185df16de413a24ac6c5016a13143fd961d0c7a1f1c38841b5892a48a427391030fe101ee03d81b5004e1b2c202840902ca0ab497f84e1a086097c79e407b836a009c351834500f614e2172cb1300f2138203dc4050812059402a8d93055a025491c86cb03c21b944e1944d096a4c045d8807b05ca228c11b8021124e25fa29cc409004e10140b28c90868b0ab4179428792864aaa0dac409080a) (q (ReplayFast.packedGroup 6 0x37f41858e4719361594191826d04d639b46c6868d009e0804425885d05c209a41bb8e5289470dec2518267110200aa251c5830b0a0c2c19e85dd0ba214fc093927106f6133c25186f3101a0c8c132853f024e49c46b78c8f08463232406c2651ad51bce1328d68894709946b0437b8d8a1bcc015837b1936093c18596e709450dee379802b2dce0c2c29f812724e2203464b824f1cba391c6cd8e411cce354c230815106f62b62406d285062e331a379c03f03ba099c0488b8b04d618fcb6c806286170c2cb1082ff0d8a5bb494289490a7e049c93886f30a3644ca379c30b007e4a0c31f962105fe1b145c5824f00551b162f085df1aa10c2e185853f0a8a1bcca7a86c48de7150c29f877c8d8b0c2cb09880c861714fc09392710bc2177c18582ff061a2034432802b07261bcc36283a70a7e09341d08d6f1ab2152401b8ca690cb19f4941800b0bc2177c6618269071d1bce2f0853f024e49c42ef8233072614fc1268d6f1ab235dc6b485490de5203629f812724e21b8a379c37b168515966bb82651cdd152e29f802b08ea292c2b2431199120d4456e4127a4de152c379830506220c2c2c0857710a61204044812704ca152c379830b06220c1440688538cee07c2406c54b0de60c2c18884a2824f152c3798311101a214c182830b024e160c2c28d771ad235ac6b78d75110200ac133833d1ac20c8c2f68c8f093e35c43cb874f1ae5203642986f30f3a1fee3fd8d7504b635923fdc25904ca38da379c6f30d0249fc2bb8581101a11f424087fb024e22246b2856504ca00ac4328e36911320342bb858108fa12043a782af0aee1604406847d09021d3c2a586f3061a161491d812700e215642f085df0bba17446b58d591aea527c64f4881849e09346ba47fb8ff6203637986812db11fee12c81270b0215dc240847d101a1fec432825b1ae921963a0965c8de71bcc429c1270169211e1548c1c901b090401547fb824e3382379c6f30a7e5252379c5770b022034240867708fa049c3fd89370e9e214c37981270aee160440684810cee11f43fd89370e9e211a429cd77108f1b8c6af824d00551fee14b87fb04b235da406c0890dc51fee49b82590de51fde6ba819d1b351b8e37187fb0a361fdc1328d768ff714fc5b846e38a7e1b143fb80370dc51fde28d82650de735642a48d6e8dc714fc84d454b998e152a362cd9d033a35da2a5c5770b02152a093c1272c42049c2ee85810ba215dc267958d0072152e99b8480824f152c29585dd0ba2049c26786c5055e008caa7802b049a35e2362c5650d7f553c0154127adce152c25e852b0b0215dc2408127299611d2093d285055e008c09383692131049e72581271cd1159612682411ac9152e2c0857708fa5b6c23d42f785ee5bb42b242f79b420bdc432802b04a6152c6d642f785ee1596a6584271b81152e05a84bd0a7e292c24e85e10bbe17742e8809104da099c0ad8d371b7236dc6d08dc528b6369224ac53f149600dc24a86cb01220ab4a26947512ad06160c2824d0ac9144629f97cb16c2244220dc24d083501c62ac807089f32dd403c854a865b2ce41a88aa485d30964771428f86ee2eca146c32d11ed01c637180b50dca01c439a87311c2108ee77182411ee108ae11d8f7480e3144437186c5016a01c42038e1080e31fec3fb86e70d7e4a0c00580092c26333cb6c85110dca1c4c37180b505d201c47bc8f691d0208ac27c8209051a0a3c7ae83d125421bca27cc6e300f20f2c5f98b9b09f21032038c0b50dc614443fb87fb25065b64667961305d20034004881d0dca01c4104807907962fcc20684f90e7e2e8c1208b9b04623e22038c28d07960f1416b880d17462ecc10c837b00e120361208f5e901710041fe8e1090030cb47c147f78dc602d43fb80b50dc656723fdc67d0dc602d4ace867d0dc602d43fbc02302791fc6011871a8ab315647a18b6285ab0b5420446e39a821b8c15686e30d961b1405a87c70e7e1b9c33c871a8f8f02d4b27479f9aca094c6ae46e38d8a1b2c05a965d0dc619c433c871b0d961b8c33c86712cba1b1405a80230ed7100c394d1fb04be4434897879722491c6e7ac964b0f2e593c20387178e2e097c12c90ee8e2f3e041298f4c8e2b0964384871b04be43ea384c25f21e91bbe204892701e621fc02d46cf80460372362c6c50d961b9c33e80b50a220372362c6e5055a5a5a282c50516aa144c50745058a1a1414506469985fe0b4c006958c8cdf5674abc804700860b2c01b46518dde09341238f568abf60247a24539adda3a52288c2ad0dc90b5616a8363133d0b5602d82d5203913e63ef86e481c3038412984f88a1737ac1298e3c89ff4124129907c89f70c6c80e805a89f3263475a44f5a00a090480144958056091c6f54379ab1a2ffa196c25904823dba172c023149a56741728379065a333ca7584c509861254270c11d30a512561bc832d068a29343a280232b3a333c25986fd09861cfc76587df03961252250c2313105125601194cd2792088423cd69318824f2423f8bfb145e13e451543ff99da4afa1bcca4d05ca19e40118bd52b3a2b5c3bd877707da1d843b184c5257e587444183fb071633b2196c023149a0d141728bd52b3a2b5c1968379016a0e063b9965710a90de633c92bd29ce4afc40e432d804629341a287451d961cfc3ef82e517aa) (ReplayFast.packedGroup 6 0x220c01e947529ca116c17889f118e25abc0b7815f05ee11ecb36961d089e0a5459d8b9885e30bc446f842685e311fc178875506fa22c41188a28895b0d4c02d44a58e8e595c0ee964889470e64775449f83a2188a24cc217000512060e786f088df0c5402d435386a65c2a213c1cf0d863062001c0831152000a209c47f0931103e89290dd043a3b0a1bed7910a2629820bcc17918310dee21394b686ef073ca69436d8a022c3a100c20104ca093c7b6433d90a222ec425887d08c25d3436d865e840345a41268f9a8253395c219401b812209a43e992212215003e007812904020cf41fb84030b8e0db439e88d7016a003c100846f129200dca1c833d08060fdc2e3836d0e7a04a4a5e8d97003632ac136870f2c6e14d42d895730baa57843e8858d0902331c17f83771c2a29445c243778bd617b41dc855286db003c19e840307ee18ca19ec00f040211bc4a48129297a365c00d8b89025202d2100c1290036080405a97548403006c00783f70806171c100832384da272a100c33d001d04a600d800f19560804094927f06da0284191436d801e0804094927f067b006c201949713150c8e100812924fe006c47140a18142487c04f9643068600f47fc80370d7626445ac8bc51c362ae457b4201a43e17ec00d800f04025d54121846f24e2133ca448d5728aa0bfc13142018bf6006c00783f70806171c317826d0afa272c3e8926f291104a609485fb0036003c306820107ee100ca4b862f23b615dc2be857f258a262cb21921f0106027cb10820d05fe33cc087420180360804a65885a8403487c04f801b0d7607e61798990825317ec00d800f29f218c42bb857d08060fe492d87d10bce046c47a868327d231d200dc00f00e2590c04f85fb025250740fc840307f2006ca1c867b0cfa1ffc1b781ff29f215f492d87d10bc6132470182d71bf20c6a0ffc071097a593a0fcc071013e17ec31786310afa12f4100867d07a61f544798410825301c404f800f0cf2006cb0797ba80370fe432992a716bd003e007878d003601c404f921f261215f450d83d30ca62c4433c867d0e51006e00d83d3081a07fc0fc801b07a607fc094868883ff07743408b1082530f4c206800f0afa1e3c3c6858319561834a4b80b5299a33b42fd94f91a46082425696930bd21f3414a401b8036003c3c7878907a610340ff960113ea04a43e941ff87a6103400d81f9a6d204a613687c480370644007878f0f12160c09496430bf6487c1e98b11081a18fc33b87ff00364da44b8826d2ab60a0200dc1f900360db2094c129079210349b4800f016a1e34b5f826d10920a02094c00f016a06443c7878907a60df42068b110c7e1a0c33b8bcf0502006e11e826d125600640ff947f0fa5003e007812900361f14340867705c202d414042e1813e487c17982dc841b0bcc10642dd8616093c8bb41f98022183405a955b1c0617ec16b91f703fe27d200dc01b025307e490d401b801e19e403887ff013e590c338867d0cf6006cace964d299a380c25e841c8037003c33e86710cf201c43ff85fb2c86496c655872900e2183470184b3092a33b46fc85e9110627d2007c1290036003c0ee81e10166027c32981dd03c2595c4e540b380e202cc4e54129ad4a04a490d41ffac7e54b2094c201025207fc170927f05b90b86170950a86175c8c17ad1f10f2e47a2170c7ab17010b7690f87d50f9e0ff4a44960f24e107fe0fc820103fe272a100c6e1254e1eb43e741ff825217ec0fc8b1107fa18c425e87c4825307e4038841324fe04a20fcc26d2b4504a60fc85ab24b604a43e796590f561ddc00e89f4825307fc09441f983f207fe1fe8b1083f318bc2ea87cf016a04a613680713001043e08789f2824f1e7c12c825f1bad043e527933d1811018e20780230815004629f8011006e049c0fc80632206556a031c1f9007e0c2c0318c97021e0c14362843280c707e401f81dd0252093c0158267012209ac031412983f20bd4b73812900220c2c29f812724e239747238e671aa6366c230815115bd07e609480110a7e049c93885dd0ba2133c68681f903fe080416e82e10c5214fc5ab8dbc85c314fc2ee85d1099e129468642dd8a7e049c9388011025207fc35d42018252004429f85dd0ba2049c93884cf1a1a07fc29d81f883ff14fc2ee85d1099e34340fc8751094907e60ff8d6f1aea127c6b84129802214fc09392710bba16042e882af0e6a07e43a484e52dda132429f8d0d150e314c0548d7080230044b7682010866174409480110a7e049c93885dd00e213243a482dd05c21afa16ec67d0c7108060ee85df04020b7401f827716dd0b76100826d0645080600881270b02160c100803f06460b743fc8dfa864704a4008867d0a7e049c93885e10bbe150c015839324be0b861268d6f06463562100c9d1002104a63ce80118a7e15141008129040214fc093927100220c1c37182e1049e00ac0488267007e0774135815b00c50046100830b0bbe150c2a285830b0a21041698011007e2f8a008c5450a8608041698841061614fc093927103ba17842c286e30d020042191c5491aed0b86100853f024e49c42a182e10a361a0492f42e18a7e1514094c043060a04a2100c4a31c820c2c723853f024e49c472e85dd0ba20dec26785830b0a22040158267067a37f419182010fee53b4598420184ce))) (q (ReplayFast.packedGroup 6 0x8a417f81dd093e0ab4bd885b30c56174c2ea842d01ea1c0c10740f587d603d215ac49f00c205944e5928300865b6415a8ffd0fb249bc3a6847f03de0074114830d301a132c15684a38a32182a15ac2ad056a125c1ef87e4892f0ab421942b580c205944e581ef003a08a417f82ad0569092e0308165139607bc00e822905fe0c340ee82ad049609d4066838b2c6e257c24b85e30dfa29e224bcbf50dae29ea125d44509d6178c24b858d08a61d9c32d416582ca127c3a8843f09461cec93f8061055a595c05a8e03299a146c1258b8b14f652a41f4813b165a2fd4020811a8497380c05a864f09260b5c37a8091248651d4347824a8a37208c62244a382ca123615687e488bf00d4020847f06fa0e9c251437d86fa298a125d44309f5083e37a8a7b0f9d059693f8061093e053438987c504da09ac1338091016a490c0ad849d008204843a78165225647bc8a691d723c2516c78440d982ca44ac78491ef1fd245348eb91e101b2117c26a820f2a990596130911922423f540398ec2824304841308f091fd245348f4866523ad0486892911921ba3b0c214912a81bf444c13091d080c30ab43a3873502ca49fc21f80610036595c59e839280c3127c0b2843f24fe0ab406f836b102e1d2439a87430e8e1c4c05a849d0986533424683930276018409081730495018609d827104de0184104869d037e06f42f097ae8727073c3594121824205a41c9904a891b1d2439a8747055a09a4135826701224ac4246815b2fee073c43890a928be1502090d63b0726321489691192242103c0904393848e30aa0eac25f1e8905963a38165055a037c1b587490e6a1d0c24f84332a4e07541c9964904d209ac13397f7091a073c43890592096430485482110a810e4e24e82d9029a49bc941879d17b60c3417f8281262e5f9c0d7979c8503073c32b9001215e044486541d58dce1b2c363964905fe0e4c0ca81cf0abd059606f87490e8e127c156809f2f621b9c40e84550d9610cc21686992c91037e00a851b0e921d0c0b286e70d960614330926f2db2151423f81d50e8e1d2453a91c301be3e7a0b2c747002a127c28d8f9f04be0934140816522d5146e3a1874724fe1594ad9449f855a036c1b8855324fe146c24f85650e8e56ca2b2d27f0e921d1c389826b04ce1b2c37384c3237e470c7f19145238e3a4c8864553893e1d2439a87470a36154c13586cb0dce12348e18f9f23963f8c06a84d51509154e0c2866124de5b6423f854503aa30a4571806914e91516742824d1da5127e28d8713045209ac133849f03ee49bcb6c853b8a763e6c8a18fe1238a3bc48de80d10f2114ee1328e851ec23e642148f948a6b47241328f9e893f08a4135826904da146c156927f093e1d44b8e449f845249fc0488753087e127c3f288c717a216448858bf48a371d343a187390e9e08a4135824524fe5c72122c1f724de5b641228265239108a64be927f0401079613081e504ce173c11482111d990796130824703ca269c1148ed88347027c1568b0d0346280a252c3991151116e365964885e309a413588c6850322cc0fb4179855a306451485010a2605e460a97211821088e15686f8803b0d0c00a801d139503d64af9636803b4a0c02196d924fe49bc07a801d002a0ab406d93b9015a53042d9985d02de1d442ac8a9a82df49bc23e860a81eb0ab407a96d92506010c0bd80da81eb005407a83ce826b088c13282611e9d03d600e80b48117073c1e7408183a60f3a00ec01d013e005415680db011602043b680ada77205ba040c09f055a0d3c4e580ad0e0607841348d3b0fa61f5c3bb875114f617f4040408b81b6205c93f80ad0116161c2d7936e8117036c40b803d27725334921808a815b17543b08777023a16bcaec9853015a064416b80f5026906463d783890fca1f1200ec09f002a0ab40f881910eca00743d783890fca0a0493f87c48323027c40b8015055a036c0c8828124fe10249dc94cd0117262c0b38a7302d60574213966d01150a064e5926f09961d3c3a88280832307c404f82ad04d60bc40c8834f2db24a0c182817b00161a7cbf381ce832309a413681910fae1e243c6882b00390d3e3f2868885e349fc048815fa8ea102200ac2ad0e8e1cd40af82690d960d4c06d805b102e116c2bd858f0b1a16043ea84a50dce0bc400a86491ba607c400e834f095b1b04bca44a58e861d1c252445b8e861d1c22d84a58cf219f436f80b50e51116e156815f04ce1b2c1a9805b102e036c39a87430e8e545437382f10c921a842be85910b0600546e981f1003a0d3c36083870b11005608e95d90d1e17f40c0928330a6005418982cf28fe4a221a7c15f0d961b9c3a382ad01b61d0c0b2872885e30ab40af81e10d961b9c1a9805b10aa0bc40f882c508650bc60af81e10d961b9c42a8543055a0d4c02d88170b961d843b982f12dda1314b0e831285e30ab40af86cb0dce027c1a9805b01b609ac134874902ca0c4c089811908664dc458297e715464e0485f4165813e09ac3a482ad03b2059400581cf2fce330a019d6f5006628a20afc15f0e921d0c3a382ad01b64ee4178809f24ee0fb4394926f01121e749dd860a85e34ee415680db02be1d1cb24816502df073c213834f165d057e15680db0e8e1d0c25284ad102e4ee4b7687490e6a02d4a66809f0dba1b7c26284c309c2) (q (ReplayFast.packedGroup 6 0xcc340867d013e02d4156871300760dc402b826700f5015e1b880db0a7500ee02f8003022619dc340867d013e02d4156826b06e201ea019c039010601f429785b12a31000e02f81130c820ab401d87470e9219e400180830b621e84ad4837100ae351418e802c8007044c01d867b0e921d0c23f805f0e8e027c15680ad034600cc1d38002815b02d42ac84708077017c04f80b502260ab44e5826700761d3c358865906e2020c48680328077017c04f8015016a272c13582690226191431f80ad01065e3429785b1047a2d44a30803b13c902b602f809f002a02d44e5826904d6044c31f82ad015a002c11e94610afe163c0a2810d06e208520a2c09f016a1d44344410d816a19642418032815b0054134826b2422099c13681130c8a0ab40db843280bf0ab43f2805f021a0054156820e80bf04340568015042e161430781130c7a15fc2c8805f028a191415687130d121f149e4809104d62c2c020803d024219cc1b88408842f163c2bf810d015a044c15687430e9219ec3d0808306e2036c46f8ef32e5e30a2107c1d3068106de0ca83dd298e390c5a3410d802a02b408982ad08665f9c1ee819504d60e2c1c887e52c92088c0c840ad855a044c056801481eb04ec0db8275283502b633e80ad01ea4c5c21940f58fca0dc406d810c815b074c3f2867d015a03d4086c53529965c8a07ac13b0c8a0dac0f58af1100e10ca00ac113055a043400a80f50cfa1f940e790c7215254dc132895f046e556c7a241f7a9960e2a0c2c3a714be3ce46714183839e120402e9801030609ac11683ef042e190a07ac0f5002a0ab404580f5002a0ab43a381cf03aa312207ac0f502df088c08940f5802a044c156871301ea19cc33f87e50f8a09ac133809102b6048207ac015055a52a400a8113055a02440e780af00821a143a6884e805b1bbc17d805a802b027c05a802d02de03d44e58015030903d6016816f041e043408982ad04da09ac133800101ea1d1c3a186790e5103d60fb8659026a11241f780f504ca0354b6584a681eb0fbc07a8261094e151c26a854081eb3d1c7ab8325143900b60b7820f013e044c156926f0cfa1a0433b80f50e7610fc03d826b0002091401688a71f2e3c547ce84d51a1500b61328a5f237a47147f0802d2381091615681130c7a027c107816f24de004433e86810cee61743208793087e01ec304864506a6036c02d85b303d64ee42198237046a2bec01080530c1501ee03d820081eb044c33e820f021a0ab407a416f841e043408982ad048a19f40b780f58a9a10fc13684552bc203d20b7c113048a19dc08682ad0e760dac1b882ff087e05bc9b88432848b083c15682730e8e10fc20c865900020912139c43f04e61d0c34442738226083c156843f04e619ec93b8343013e0dc4bcb817308fe128a139c3230ea5083e04f8113055a1d4413980b50856027c3a88371016a16cc31e86410f260dac29787490c1200440f59493041d09ce3a88749013e044c139868111b509ce3a8874f013e02d40b2c55923f50436134810d02ca09cc08982d905021a0415a42d98cee0ad621f89ca85030a0421f807b8e661e5c03d8265049a383a03dc07b049e3dea140c43f040109ce1568269021a09cc0b2c1130e8e19f400a95b2821b0ab41b88113021a0594111c6df016904360b282ad04ee09bc13481130cba088c93792852dce58844a482ff087e053438987e5050254dc63989dd056a40b48ea91e9021a46d215ac6ab056a093c8b78edb085244c215ad1ef229a203c7844281988e0ccc5c6422382ca09a415687c5087e1f920b2c269022605943a18677139505960b2822300b5059615683eb04ee09a408981650cfa0bfc216816f04e71f940e7953682df49bc089867d055a027c139875110be05cc23f816e84e71d4c10781732cf9059613484192c91044e00e87510e7a0ab4094811325065b640f7801d0ea20594030849f055a0a5c107804304e649bc1d393b90a6a0c34c0695d116e22dd459c859b10c109ce5a986571802073a107d26f013e14bc356820f16a6297ca618e8c841f027c1d38b5b06e628540368ef8822700743a8820e803b044c00e826d092e08a60f08239188905be937985d0501044e156849f00c2059400e826904d6044c3a68229000209cc94180432db249bc23f985d2e9e16cc04f816f05030d0c251416fa4de11fca6084d302dd09ce32c8245813e09141d380ef16f50916ac2884d19ad08a62468113822649bc107c06102ca1a22089c01d04d20184136826b02ca127c15684cb041e49dc2d9862b02261a240f796d908664dc417f94c1048a4ee40b74113893e16cc31585d50ba25e5c304801d04d20184136875304ce09ac0b282ad02ce05a40ae82451c120d4c6f0805b0232044c5828432841f007413481e11632059403082ad041e1dd41a7420f80c2059434482ad093e01840b2801d04d2078458c820f03de0c343b680ad0a69083e265814d069e07bc4ec82d9301a34341078f2b173e3eac0888fbe841f099452f91d7205e04448f8401d82ca018424f89cb24de07bcb6c9283099600740218229061a603415a89d91a1a24bc10782730e72092e1268bba841f01840b289cb24de0ad410782ad03de0074114830d2506010c4ec929905b2132c24f814d04961a6c14080670c2a2682107c2b500c205944e581ef003a) (ReplayFast.packedGroup 6 0x1be402d82bd05424dc431787510c5900ce00a801b005a027c670803304ce09ac93782ad0e26044c33b80568077297c0a2402d80360054156803b005a074403e94cb176d01f601d82ad003600b40e8826704d609a4136801524de1d443a680ad00fa11fca6580a90fda3aac74e8ea91d1e030c73d407da4de00e4663808300fa0af422882a108f502b6135826d24de49b427494cb09e6132c05696d92f1a18fc11e40ad88fe126405483a70a0a1fb201dc2ad00760744056837101b61bc2056c01b2996005201dc015022619dc31f80030036099c135826d24de0ab4389803b17a2036c5c5823d2f1a14ea016c14705e1006e00d87390e06000c39e8277002a0ab401692eb086500ce93796db006502a616088a913fa29741d3806f1aa902064f0808114ee01a45724085855a021200dc01b055a03d400180858df210cc4ff805a80371d343a88015055a00b400d8433002a077415689ff0226000c0f583df2e761ebcbeb838b16de15f42c881cf060a0bfc0bf808480370ab43ec801b0005022e0638c82810b036c1b88200805b49bc02d89b3198e0ea41d18412803727fc2194015805a1d1c04282ad0152016c00a836b06a625f200ac0a90366021401687470e9a269c3a884d90036022c00a82ad027e02d470194cd29525d9c1f18b2d0082117c08d8c2e815300b43a38751010a006c0458015055a0434054813f015a03640ef826f040652a4a0c88ff0bae17949c740d9802a006c05480ad005a1d1c39d808501160ab414a83e3295102b61b2827104ea02343b884d128ea19aa054c085005a1cec00a81130c7a02a402080ad29ca036414a40ad80060214016874701160ab405640a9822618f400a80a901b3533410440a981520214016874700061cec04582ad052a02b61f494a8815300b43a3874d0ea2043408d8003010a269c26c873b011600541568275011a2fd42c6877f29525f5c22f80ae805b005405a801b015200b41b280ad010a022c00a82ad098a130c27088830572380ca3a8393007a531c0479418805b02b401687490e86021400a82ad00b60434261847f2c760e8c4b186ab19a502a6056816f002900b60568735055a02a406c81130006190433c8e572c0200b206cc0150ee2021400d808b055a03640b38d9107250366056801b0152005420480d50ec602d433c84c50986614c3bb40d585b60c4c02d40a9802a1dc40568735010a006c0b6817301520d9402d95a1065e0cc414a40a9815a1cd400a81130006190436f86791cae02a2056c0850f8902a61cf80ac810b006c0a6801504da09ac133809101520354042874d0e9e047c06c408581520054048826b04da006c04582ad28ea021408980030c7e2e2c5e883772e75021600a8091015e010406a80a904ce09ac3898121002a0244045808481ab02a4133826b0036022c00a82ad0e8e1d0c95897e7016a073c06a40a990b20052042c2ad0fca3c0c1ed910a8037022c15680a9010a07444278015016a005400d885904ce1d0c05482ad011602140e880d5893a130c85790c11d5e01d482c401b8e6a006c156808b010a074400a829701aa54cc3b8829507ae237206ac015021a130c3a4874300360ab4045808503a222c423f80d4821b02d400a40d5855a22a41d1839900b627fc087401b81520ab4045808503a2005408980030e06395c00d898b0e861d2436f867b0f4e22c423f84a5021d0216054808b055a035400193d707d202142f3989e81ab0ab406a819508650356156808b1a5502a60458015055a1cec3a887470e9a02a403281d3131609ac921804108fe242c45482c1074e079450140a98e8e022c00a82ad299a074c9e48e9b04c23aa2045c43f002902064f08ac100de27f200ec2611e11005615680150e761d443a384190cb209a4135813501520204045813b2fce06fcaed8193295e08f431f801d2f0e03541d3813d0ae20ec459f40d5969e298c0338cd90d3502a600a8747083209ac22487510cb21cec156809f000202a45a78a5f19ba13540d140a98fb2027c1d380ef0279005606a809f015204a41348001002a000c0bc810d036e10ac93b865924c60d940b483ed05fa016a0dbc0d5021a10acbcb410d81aa02a40948001002a05e4156810d03920f3c3a48c90821b0354094810d04d2005400182ad028e5184219417989de49dc1d3809f027a035c34483f10876446412f8faa825302a41d3810d01aa027c4e580150e6a1d2493b8bab196204a409ecb6d142e13dc5b240a9821a035404f82ad0152297c09e89cb08e61cd43a48651175632c426a8cdc827b0ab406a809f0152297c13382ad02f23072054c10d01aa027c1568b0914162d34054813d04ce05e60bc86888347089c25341798e8605e209ec09f13961cd43a48bab19622d3a086c0d5013e0ab40868a5f027a051650580a9169904f615680d5013e043452f826b13961d2493b8015287e04a606b843b07e20922086c26b027903d6156812881ab1a243a48743055a5924135826701ea04340bc825f028a3f541d380d5142905e67da8f5b04223d9a0a2c25f1faa03545318c48821b448412f8fb081eb0ab434487492dea109c0bc90b8805b0dac01640ad85ae13ea03dc4cb011617fc2d7980d2101017e0018015855a2252001c01500be000c0e180f50bae253c3a8885e80770ab41b8400380be000c93781130cee))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6454181804606043b7816d164a318415180a50a063e1a0c0c76f147505f60c2813900e212cc0db92b101220e2412e8181257e162c0be41818b0a05f60ad947502fa101c0c041b780e212f4261813900462b5c1728bd5143231dcc3a8c79257d04e601185d70bca03dc05682e52b3a07045f5836706d23fca056c5e70bb617842eb80ac80a3061403880230c12003c2fd805108b212f4ace81270d8212ac056c3872f95014600787df030a01c401181b700a2101c3349429027200dc1b780830662186c5f8876f09fd01460db87df030a2a3405682870046102c5578050815b06dc54681850fbe01c42fd800f038a18a4313848f2bca1b2c3608037024a1b846fa8387015907460489456815b1f7c36586e10cf64bfc03885fb043618240118bf11fca0a7413f8937015a592c38a89ce836f06143ef8943283a01c42fd800f0c12008c0db831d124e07440e286290c4e123c36586e125fe38d433d963f13a658f46fc8cc32742049c26482bd08fe12443c9973c83a306dc493831d030a1f7ca0e80710046102ca14968d2c7e095c24741b7880e0d8c36781850fbe507403885fb001e182425e8e030c5a0b5c2bb857f265e12b42474193832656b20c2c2c90309068e93686371715064e130896a830b008c63a818506fe0e1c1c49755012251d4011840b0f862954baa8385063a064c2e984b10ac2068c31480b500924ff40b68a3d0a06318a0d1c38503330c744bf4193863a0e14204802308161f0c52a85e90c421f84011840b0c4205b463481931652019c0e5419398ea5d5404887c314aa01ec47180b50fae1a3c5c3870f000e009c0244185804631d4baa809114aa49b45c5910b0c9e0b443cd83cb081601e40c1831d0c6e18846344183812251d20bfc63f2a21025627784cb012905e63d48cac82e71f2c95a410b821627da0b7c0110c69003e3ee800e82db016c636416984b2096c7dd416380061faa0a4cce72b02145c5a980672afe0524ac280c102d20524ac2958116a6339c033957f2c121bb4ae886eb02d905266738b530be2052466988cb118a22f40b78163191105be6738b530be2052466988cb118249a4033957f031247fca1094b12ba20eac63e8cac82c7058c387816d8f1e0f94633416399a656045a98ce700ce073c2f895d10fce1e0c9a38ec906861aec84e414999ce560428b8b5300ce55fc0c481cf0be2052456e85b502c657443f38c2320d242e464488c3119a147409f8ee11032335c60e9385014e030c07d8d8f01d9058e2268ce72b02145c5a980672afe06242f8870f2d52335c053816309da02ec652884701d105a61738c8882c7052456e9581089a17744e08c8916a6339c2f893448293339cac0851716a6019cabf895d27a60eac4609269288e02ec9148cd7014e052438787eb2b69052603381cf0fce57fa0a2c19507ba2ebc3d28390827b1be462c405789ee015a027cabb0df20452018c45d09be1c84142827f202e3f7487c913b00620844027868b2eae07f209ac4a1045d0486392871f024104a65858b268243094c893411f8afa252a089c67925620adc622410f80060aba086c0a70bee0fcc6c484230b9103d636387b481b34adc7fc40c3854e0aa453340b9ada617a205bc4bd0dc902b605a84b1257e1a1203dc5910afa056ca3a818080a70f7c5a0870b0f5e20a4ba0973b0e061c1c029914f22b2172c2a1941d26e20e3c1c589711bbe09fc1368629015a0c3403d8b5329963764a578bd9010a0fbc8c5407ba7820e3c1c583a7016e532ca57808514be3e4c7d68fa1064201ea05bd55b17b102b641483df1682014c8a78ddf0c525cec385870722b2172c1c5826d0e064dc4551941d00e502169e583a7286d01cebaa88e3271e02d2029d73b0e065d0441483df16821c2c3d7860d1bbe188431386290186299403986e5166e266c15b867b1c6a12740298b6f299a00d401e847f11060c6c056845702c60af4bd792412d8e37cc71980751a85014e5d7959d024e09fc142808500a62c146a293a102e602b2042d64b064e3b1451b4073ae761c0c53280c31052377c31486270c420f7c5a097410f5e2ebc385807303d6235c3418681160a2dbc4c480130996021457d82f280e7299447180b700925d54ae98041007a09fc14280b5006a127426380cb082e0364039861b01ea2c52039c99901720dc40a6807281eb2644390835481b30364a8e40739bd2333413080731fa1036654389f70a062d9a061d73b0e060aba05bc3910bca2d044e580b51a322dba056c31d03ae0c6a042c3df16821ebc5d7860d0dca021469e82bd0332052401081eb063600f4baa4085975e0dc406d8bd9155202dc6fc82ed16090126024825b04a6447203ec7091f0d01ee5208c810a063282030c60119b61454665405f85c6282a02ec0030b39015e2fb80a7265244fc07d888f128900ce174823a805b00e48534003805a000c00a867d00c21b9c3658084805b000c00a867d00c25bb4b09874924de0ab4042843304d2105c15e8a7c803716cc3354003802a006ca658497005a006c135826904da005493781dd055a5f9c01981130006017c34086772a4e5cec0e787510afa16442c6805d099601ec23d8aa10df2016c0f58183129206145a98b3907662bfa019c01b005a099c15687810df2016a016c01b04ce09ac13482ad005a00cc24b938b0392) (ReplayFast.packedGroup 6 0x44c9379072824300bc023808119c210d493f4113806e152483e830d2886396c205402f8046034c7f880470102024401281e7206e0c6c03884c3097a1b2c01782b7289a1274839907520f61cfc83b868702b60882069c047010202440f0802301a605c40388087098613149588aaf0d965bb4205834302fa0484ad0818106362f741b182b7289a044c3ef873f04420614ae295c326324cc45ae827d2a0906163b48071097a12cc26185251882301400385f10aa253341c086fd08f1060602d86e082fb02040c1804682e3011c04080910046556c0f341218cf24f6c01b82532ea1034e0408859008d0206011833b008e5bb475240478046011c018c03104b2093482d4047804604e404380dd0cfa01c46ab80812a9e1f6c3ef8745008e17549b885fd2b8a095c1e5809701a60482023c04709910206011813901020372023c047250504e609c907904b23cfa09cc265179104669468357007e556c05a809306f103de182950881e752f477e9270810f009cb768024805700ac120893680633cc41208f32804f00949378026805b0a344004027804a01c401880c9060a0bfc013867d03c6008c01b82cb08821b2c056954f010e196c3ed87df0e8a1cc408c80f301ee0b0c1bf8ad503a200b208cc6cb057a0f2c1028be481ef008c0128031060a01c401380c9006e0b2c04380f306fe00c40128023060a01c401380c9006e0b2c04380f30586078c33e86cb0cb6553c3a285d30dfa1f6c39887df015a110417f80f7005b00b413e811902524e841098135962e019c6204119819e00240ec402d8526081c9d0802d064e562c16f811902432414500411999ca51845b989fd025a500a07bc023006e08dc16540f385ae006466140c98bfa24a2043c02500620b14040ccc300a3002c4e84031ac260092013cc9b0ec60c1c3be928d11e100960118051004a5674baa86cb015a01c415b8679006251342e5873f0fbe1d146e994eb023217f4270830903a2156c12b857b0afa15fc20586a104fa06fc0e5402580a21d8c0118025004e00c42058573155e0b941ea83c72d1a03d42ba4031860657aa013c02303ce009605a8407080201443b18023093a009463a8a550f86024407b8389070e56e45c3804901e602040188673056208a42e580e70d2a1a5c090877f05261dc4a6694750196033c35d81c52bb2009c003808716e6140c61a40318046012463a8091080e2644a3a815b019611fc2318135138e309c6f4866300610206011802518ea014452a87c301ee0e241c38b872b72101c3ef808104fe1c1406487371322012463a809102b6032c23f8c2081031f7c3ed8023004a31d40f180510ec629543e180f707120e1c0798b872b7210043b487570d4619cc92c8adb2502172c2fe8309057a1a5c270855b052616540b880cb039602043c1879912060bac09c80671aaa2ce450a9543154904e60be89f900d22b82079c49301e503de011802518ea02443e18a55080e01443b1926d17164b44885863f0c8e03cc2eb80f703360b3c0d795ab038a01e4039815b019604e43a5852b132204d40bed45316e504e601180cb080e1ad44c88135173503ce31f85e90bfa1dda012c051004619e426284c3097a00949588ad717aa03cc95f905f14321f6ca6b40f3a5620b9401182b7080206bc1484025804a02b40ca82e4804b12f426184c500a219e4203840103c6008cbaf944d0b961cfc3ef80251ba653ac8c184e1039a0c2415e80552bb20b947108ecb2c9a4ffc2508b73157a019c1b640c99a9624ea043c2252e7208648674055a5620e2495f4051830a01c401180550a7e17f4043840100a2183c064959d0986374401e961d25fa53942f3944e8193021c0288407080206140388055260217f40f18023015a075c08c856125fa03cc2bf81bf012e09f406484d1150604e41694119815a1b2c03885fd0a7e008c26184af096a359c2f483890eca14444214051823201440e5808682733c9c38d4087830a01c402a85fd0a7e0464011808705ca060497e81390af2102c0be837f0eca5f2a0c0c4c301b904e62fe856101e60c0495b80dc810f01c42fe8087015a0f440dd81b9160e15fc21b92fc810f01c42fe81e32b3a374401e808680ab04640288185004604e40db805508160be455782e51c420f340c081e5058e58b202ac18500e206dc26184b3098a04e401b81190046077c17292b1071202b415d85750bd237e402a41df87f6061403881b7098612cc26281390232008cade8405015a4ac41c48934836f1b3c09cc11900a2061403880230802101c0db86cb03be07f418e89d3008a04e438d41fd80461c5c01b8125070a079403c8b2515960414326892483cb26f4003896483bf072c0ebc071015a4ac41c48589012212cc262860f0bd215d4a3a85850a860c740df93a305a506de2038037023201440c2807100460b94ace84c509660be47018df9063a3fcc0b68079164a28ec5658105054613d4123900e83030f1c1e682d082fb102c1bf83cb05a104660c280710046046426284bf2b3a1b2c09c80230fe2037209cd73f25fd04660c28139004605f4ace81271ace046436087db13ea0f4cc27871b17b904660c28071027205f4011959d1ace049c02881e309564a24be5938303a226bc06e8407030208d418e811915f61c6cb9f86ba8303008c2038717006e008c7ac818100f2)) (q (ReplayFast.packedGroup 6 0x4466f4811101e5077e89582532351057e0af975500461a220ecc87f08dd057e00188e314ae02d40ec809f02bd076601e800d1716193c16a415f94ae02440af8003001a00f420484fb036e10440c9804114aa1f0c05a803503b207040658389070e2e1c3ac828504fe51842bf858f08fa082c0bf41d983960da44d7805b0ede00da0ebc3a916e9057e0af81d1880e00ba0ddcce714ce144c66941b7865e0dfc0d9c2d70c9e08f20bfc425157d005600a975482cb05940bed17b04ca3df20b2c24d03d9050e11891e8824b0a1414181bc82331b442ae410780061d6207cd09116a503ce80b82612009036611e94d724da07ea010c67924f1004e010802f2c1e00dc06c816d0026003c2cd8b291b7631bc51e83a118aa0f14031834303de2fc41df86a70bf6373c8d6863081b303641d48021005e3f6458b40d9802607ba03fc02f00e212f42fd863080430364010929b0fbe027c03f80f281b3008494d85f9002601cc03f80f90042004c2fc929b00e61a2403fc021038e380c06c80b480e707140118629080201ca010c01303de071c0098125004201fc201877b08122a3408380b5243e4ffc08c826710d62fc208cc1c700260714092802100fe100c3bd8409151a041c05a921f0f8a4a9ca35883e820f1a2407cc45b0dc103ce038868880ff1dec01081c7024a071403f88e32eaa010405a93fd243e20fc050838480ff00840098071013e49e474a4021838e049401b81c50026008c31487df0c4210043bd802100e70b94012812124f201ca010c1f32a220464aa7866e8027004c94d867d0d020084011802f0c5218840e38037024a0462010c01311de003c308809d0786004c340867d0cee4a6c010807f016a03cc07c91f304da0dea07cc0370ede02d4afc85591f7501fe010800f0c2202741e180130d0219f433b928d253618fc31e93fd243e590c38891f32b060a8c01b807f18ba4fb4637407f9306041c6b14021801e184404e83c300261a0433e8677251a4a6c31f863d038a071c01b807f004202d203fc013253600dc0e381c5001e184404e83c30d0219f433b928d0c7e18f41ab840302ca00869fe921f0e2247cc3b7883e802701fc33c80710ffe06cc31e864102fa19c433d817f036e050c31f8021002603e470182d2804301fc0388679036618f4320817d0ce219ec3ff817f2c8600820a1c143036f06cc31e864100fe05f403885fb0cf219c433d87ff02fe18c405b96430e520086010836e828701fc0388679036618f4320817d0ce219ec3ff817f028602dc3b5871a828701fc33c80710ffe06cc31e864102fa19c433d817f2c86049480e8037038a487c2fd863f001e182431585770af6050c1fe8403036e0e2c3da83ff0e5106de14b80710bf640740078611078609ac0e88121248e1324133815b18b62b244eb866c828701fc0388679036618f4320817d0ce219ec3ff817f2c86049401b921f001e18440a183c282ff17ec0078611078606cc011802f0c4e18a40128401080e07140e3887f05ca00dc09281d102421324701815b2bde050a03fc07f004600bc31480250c42100463a8159824201ca03fc17f0d1202d421f85fb02b2003c34480b5243e533431e817f0cea4ff422b87c51c0619cc5e780372c22255cb2185fb0c8218240e2807f05a6052c6ab84c70c4a1e4c2c94185acda21aa0bfc17f038e06143448e03016a4adc7fc877a835f47a41309124830b1a14344804124861f120bfc17f0d0a1a2405a84c1096e18c20bfd60f0ef5056601795730d75008601086410c7a06cc33c817d00e219c433d85fb0ffe590c009817f080618c40d9863d0c8205f405b84030cf619e40928159006d06065dd825f081d05fe0389643001e487c2fd8611078618243c581ff0c563a540e88125006e15dc6618143203a0e1c02a964e8287316c564838d0546281203fc1c5004201fc20188e32eaa028405a407f8042004c0e386410bf216ac9698af328ea1a22010c3cb004600bc31386290fbe0094310840712ea004c1a281211c6a01ca009c77b0796018c0e3812508122a34009840d028615f42bf85b11bfe01fa009c01300420034004800f0c221dec1e58063038e049420483c3151a18fc01b81c5068a008c31480250c4204845f88073053a4bfc33d8843083a0e320a1c01300421dec1e58063038e0494204863f02fe010405a921f14361aec34240138ef60f2c03181c7024a1024320863f0016004c20681810afe16440a18185016a487c50d86bb05c1050e13382370285004e00c8013038a0d1401186290c4208dc61d926d108601ca0c0c3cb00c61dec0e38a8d024a102431f840d0302061405a921f00fd061607c89ca8303006413382372c65008631f81b3152a0f2c03180af006e071c09281b30ef60084012817f8d1203e60e3877b024a1024059d2ff0e5100861e580af29c60cdc101802101f2175c5449641047a008c05989cb0c5612d4b23892e81ff05a407f417d90aa01c20b8d26d05dd03ceb5e80f317110486551926c8227096c1328e8281a727ec12d8a088103106c1154047878e0e2a017c04701020244a3a804701020244011802f01a6095c7ff817f03cd034e01780230102011cb1081e70d9600bc011804701a6588401295a100b602040f38b8b26e2513403884c320e63fc483e8dd1291500be01780470102008c0698ff10242) (q (ReplayFast.packedGroup 6 0x2fe0ca83dd072102f6ace84bd18e9023e0018c74810b1f1c05e964f1d2a38fc28580ad011e021205ed64f10b23a52056c0ad00a9023eb278e95256212cc0e684c5011e02f404f80d105ee0e0c05f40d1826a073a05fd36d183902f6b278e952562023c25e809f043e082c13e8909066a09eca3081cf2415023ea9183691d2a01c436e964f02ee078426284bd09661b7c04f81cd2bd22b0c3578909133a082c09a81ca810b016cb0991b9004e407a025c085009608cc0018e10809719f4038849d011e099c937879d2c264a0c5e0807d00be02144a1800908c25d341268271041222147958f1f06c62024025856f10da3e7a047d54f1c210216038849d04ce1e745e08f7d22de017c80884610cc609c40ce8fd701a23dca03bc04d04ce05f2026c0291292100c32b8b17009a09947da8e8d043a3d9a026cf0923d208748a640298a6a00a42b7826502863c22014c085011e099478491d723d2453417a802908c20134b118c9b00ee0c1c817880303b646da047cfab1f763ed47468f670cce1184014804d0d162012042c08504ca3eac7da8e8d1ece013419e8f450dfe0ff47d140859e120bd40a88c9b205d01f67d5824d22dd017e8bb824d1f6901260d8809d00bd0106b7381d117b100d63818106806300e4b5c863d250500ae1d38049177e00d455d9399191204dc533810f005600c4b5f8ce90546536c029858d00823374030c503209901061d396bf19d22a7c38786291af6575c66b403b9a82027caa7402b806202d404f82af007600ac2c18053157500ae30687af006a00c40308091015e010401d947502b616cc9b780b50bf6027c4fb802b2cae01f404281930ef6014c3c4809f0eee19cc57681f8810b299407985491bd101f604894750c1a1ebc01880350b664dbc05a85fb013e27dc01592bf2f760e1c18d8aba80c316cc9b780b50bf6027c4fb802b18ea02dc2618a1b011e056c63a89431a8e11fc179964c8057595ca66816f2996556c01f8ca923ee03dc8bc854b005500ee01880b50bf600d43d7860d10be5514030803b2996556c23a91f680c300c405a809f055d00ee01a8031016a17ec42f954503cd00c601894cd1c0601240e7803b0f5e0f7c582803f109e058c0f3403b806202d402481cf05ee00d43d7860d098a58748fb815b2ded00c602481cf0062018401d8431166e30fa01dc0612a9e00ec06e40618272600401dc26d02c6395a018c049039e00ec0878030807701246ef87890f1a000c0e7803b02fe04e442a8d40809300d465f8c00802b380c05a805500f64b2400a403b83ba07842184035806a06840e480bd074e01242fd803b00c21f6422195a91ce1012601a80bd074e01242bf85ab10720b8c0528add027a386c4b99668809300d40d081c9017a18bc3ec82e3006a02f40d081c9014a0124030c085016a1b9479f4049834207241d388671dfa39c201ac0bf017a0e9c3d7860d0392299c1f081952fae605431087f312e217a436a8abb13d2126c4e482c5302a1f643138629074e0dd41ca97d7032a0f843d7860d13d21c2c02981450f66196c2c885830b1a07ac21c946104d601f495f8035009211f4030407d899601f43d08060817f60e4abf40bd83a660e4abf83a715ba036c05283a706ea1edc4dc89b519ce168c09783a7245a5d1caa393bd01fa040446088c5017a02fc3f79365117a4c84434832b0781036e1718a14808b0e5c08a40278cf2326c06d823f2b3a359c09386cb289a1b9c0c181af032206cc6ab802707061dec187840d0816374c3bb87450e7e1cc40d18a6f16761d7c529804501e25a44949812302c2233a0d9c30912a9009e64d80db03060644b278027005e10049b84191835e060c64d80db2b3a1b2c33c86e7289a027c0938d67047e1da407d9641012e064425c80371bee58fc18787172c9e1cfc017964b02ce23842508327146506be64d80db2b3a1b2ca2686790dce060c2ab85552c9e068e3a280271aae13220c1cc9b01b65674365944d2c9e1cc433c86e7013e060c21941918d9619e4be580d91ba629e20c1c2290fc901f603e825304b23d420bfc1cf01b905de72d8410811f02440478ad717aa4afa06dc0db1936060c372944d15ae2f5426286c72c39036e0c18c9b1d2a017664d818315ae2f540bb805d01b505de33c864f0d8e1b7424285550eed036eb2b86790dce131464d818317aa2b5c32d87612c39017666784c50986192432387311936060c5ea8ad70cf2371ca7584e1061e3884a3a808d02ee017414883c501b505de04691f705221f243da4171a242091c8b9415f82662a3a07ccff52e3203e2088c11b022202d490f817e8237590c05a4111816a003c3088065013e0f0c14e81112dda2eb435383a511bd04460078611013e0f0c14e921f144e1aec0d783a5250a532c16e40e3874e33a200ac015016a027ca6580e303a6043c19d40e3802a00fca72955b011e306c05a809f2996000c5fb885a802b057c00a810f18e9005600a80b5013e1274701815f012251d4057815b09f6102402081b70006064c065817102360124a5a81912ece079c0e98177029a306c14287590fca1f5c26d858d0f1211f42de837d074e044407182988323073c0f34171802a02440ad800301961f0c52a947509f6380c20480b5013e057c25d852b02e2179c1c381b303460d940544171897602440b88191170d) (ReplayFast.packedGroup 6 0x2744025808703e21d742018037127a09644984087813a005c6cb952280fb000c42d94cb01fd018e1218fff081900b6016808724de60043ce8063002e012c9514063b00201c4c2e809f006e5eec5bf402d805e49bc031985d005a25246cb892080c7018c00b8087005e01f2031c087002e012c031802f24de25246cb80c926e2158449040c987ee04e2031c02f0076553cad88016805b018c134802c810f532c017808702365884043836901e2018a043c0c9005e03dc03180f501e1007e1859723010e007a07ac02f2dce5bb407a40f7adce5884b7683f705fe0e2c00b80f5822202d490f809f01060832064d6ed0675021e3cb82dc80fb3d14132824d218e03f4836407580ea0744011803b17b200bc3108629038e1f7c10d84cd00fa0a8c7c58ae706a217b203ec03b005e188431484cd0fbe086c011823900fa3e2c36d8a7e80fb008c01786290076017c3ef821b0e3e1c9439380f51f660a143488a6b24461c4203ac9ed06a2290c50395951665017e03a8fad04b23932025c02905fe021c02f8535002e0af40258c7700ef0cb4033807c809700a417f801700be021c0b2837f00c6072c01482ff002e017c043816506fe018c1838305009605d49378157006e24c403b80c90a9209948f840c984ca475a03bc265205d012e00b805f010e05941bf80ff04ce00a417f82bd009614d403b85591d1a3d9c1928219180501de9378029019216dc01b805f010e0bfc29a83052982005c0b2823301fe004440b82bd2a4609ac1368077297e4da449c8a4501ce04b407b8b7b16ea54ec59c40f7800e0184690405f810e00a417f8305002e0af40388101102e022407e81072bc203dc2f2819524de13243a490d7128621249dd82f300bd041e00b83fd07920f1c0bd86570c31040617f952081fb548caa740f78cfa01c4af080110722417c2f187492da103c61e2801681bb08c406e408781ee00a4183808724de6032043c02300520bfc00b80f12426021c5ec82bd065a01f407e925d15a503f62d0806706a22ab46c38af881ef008c0438029060a49bc06f40f18fc203dc3e58023010e00a4183830503ba005c8ac870f0d062f5c06f80c90b5a14c407840f78fc2005c011808704860e2406d8029060e0c140ee87d70afa08e4622868317ad036629b80d881eb03d47de825b1f6d03d61328259234901e603c8a68805329a403c82632c2603cc0118cc7266e4a3407a816504ce00a207ac0f30046331c99b928d002e0fdc1c5823300ed03ce07a81d701ea03cc01b961301fe07440cb40f592fe03ce07980ff14d201e413180db002e4dc4c0b40f3a51a005c038961b2b1a23c42fe85610d1e1ec43af941d22f2016cae595c5075213e2078c5070061037e01b926106ad03760898ee481b3107c01840bd84ca4782018c03100eb09946054031a32e09647d6402d805e105200fc24f22f9005e00b80790179005e468815f003e00c4011802d002e090c01f94e501b62e3c5a483bb07722bfc5bd8be905165334b63401780625ba400f81d1004600b45ec80d902be2ddc5a48b751672005c03a40d9803e0744016802317b200bc3ed815f00ea2dec0e0863b15fd005e2d080170c26285203ac075017b057c5ba407d993a0d4457a407582660cb202ec2932946137a018c01f004600b463a9755012200940e8803102be15ac594405183be096c51f401f82be0144016801f10b603fc5c586d30da2546c5a48b7516f601e459c83bb27c258c448b83d1107a52c457f4051805a007c42d96e901fd007e00f802d00a2059400196e702be2ddc58b86a722ee093c8f44051803e09ac13694cb04d200b40af8b4916ea01e459c804b07760ee45bd8bfd15fd012e8e882651f45007e01687c50d1209a4a4b80df02be2dec5a48b750776007a016c02d00630e741d48b48805b01c436c802d00620a5c028815f16522dd45a4881700f2285405e964901122f0402e80d90e9212d425c894316ee01f406e804b0d4611dc39686f711da5dc401b404b80fa59240448bc100e21274025824b00be01d489840ddac922d6c35b846100bd0176280805d09222daa06cd173049a3ec205ec4bd096613147018a1500ba05c46ee947302dd017628b85010a262ddc5b58b5b0e6a607a028c031005a01c424e86cb2562330c1338003283a49e494b92ff004219ec0af8b2916ea2c5c03c81812c020da4bc64031805a00c49588cc300a2593a018c15f005a3a547088071097a01740188b370b722dda02ec02d00ba14e4708405d8ce200b49588cc324f2593c04b87412db602acb228a14806319f4016875b250649fc00594251c2100b6038802301b6017405e87db0dba1cc43a280d902be2f945a48b7516f6285403c8031167202ac1dd827d00590366958803f29ca0a4205ec071017a036426184c50fc24a5c3638b3701b61f5c08f97ba81b319f493c808701b6008c06c40bd8cfa49e404380db004602f406cc02d02be0a3c5a440bd8cfa49e459b80872a22288c06d80230521017604381d1004601c406c80bd2b3a3b2c02e941d01ba0c540da816c81bb19e401383130ef1017606a805d03b1036604381d1004601c436580d90bfa037401380d52899037618a897e81b3330c04d80232562359c093926d0d96021c0e885e901b20084a0e831513ea03d206cc1d10fb603640ec40db880200ba068c4030d65)))) (q (q (ReplayFast.packedGroup 6 0xba038d3a9005d0176066805c80c70ebc54e405fadf200ba02ec64b0a9e1c3c08440598f464c72028c3b5069204c4431404f800e0aba026c5e102e5012e9909567005d011e00381d2808b001c18840438d521454b4d40418692218201ec12f0a024b9c999403b820a043201cc13126a500de2fc960f06ba217a017c0070d5900b60038c0116a500a60038370804f3b2cb26846301c1009600380f88047001c2454021876e069c1fa401f88a61c3200ec007009d005e1d88e87068d004e00380448023001c0d08e58801f2294b7a400d800e1faa005cc3307c20464beb40078016001c0e880250046004406d802f001a004c310862900e6071418a867902b20b92006c00b000e074401280230022036c01780170fc20e2c3d789c9071e072c04d800d016a51d4057831305b61a3c4bf400d800e00bc0058025002e0744011801101b60e2cbaa86cb00424bfc3f84007800e003400e840300160214006801d0806002c0284007801a0074201800b2c9e003400e84030016014403884bd0966003c365801d003e005c0068403000e507c84680e712864bfc38885b8800f003c36580710122007c006801d0806002ca6680af02b6072c1b483670d1e29a43bd941d12864bfc00385bd0412186c581401f801a0074201800f0016182400981c5013a007c04880b528ea02bc0508a1b0aee02b4010831a803f0074006840300510076005801d109e412c03f81d4803b003c00b83c50822099c136800b109e412c82c90c900e2097c24e8f4510b255142618eaf2172516c857400f801600340688e94801b002c00787c5001a005c00e83c93126488200ec01d003e0034007800b0d12014404880b5248601ec0ad81f50d1e0ff4133886b2c6a215a00fc00d001e002c0e5884e803b003400b800f00160f1c20686890122056c133886b02690036007800d0016236a006d643243e0034007800b0222020c00e8ec2801b0034007c00b004e003c0389649013e487c4a1930900421ca2007c0270016007c365800f004202ca014c00b2c9d007e00f8027806e00a400b800b004e00b45f7838a805b00dc016802900e2002c26184b3098a57ac03c8e031fe60b4c0e5941d1542584420440378016009c359402d8016009c3598029002e002c0e6807109861314016831d110619e429f84e12bd2548c82f402d8052005c0138bf300e2002c26184c528ea595ca66808d005a31dc0b3815d02d613845f7803d002e2fcc0e6840d104a12540c28856805b005c0e5963f078e011ca30977d2c0500a6038800b097a004cb2192771106380c6fc402780e2002c0489475004e18240098a1b062615dc0564027812251d495895230d9601c426184c5001651341c285610331007e0059648802303540ec80272eaa00f4471400faa46005a006c689001700b49378041003e071c00596ed2dce532caad80b52132024c2fd84c70a5218a4088820c8017007c937985d006e0104007800d0046002a006d26f04861e74bdd82ca8017003c016801f038a1824020802900220ff40b280710cfa4a5c59b89430bf651ac94192870012002c006819b019e0ce4a7d400f805a007c0e281c724de61743048041005200ec02580430022003c33b884924f61aec3498695250616c42c98009001600340a583390479003e937801f30ba00b40e3803b0096010c02c800f04ce49bc026400f802200b400f81c724de61740078609005200e4b6c978d010618f431f86410b6208f4c4a879306990166937801f30ba00b40e3803b0096010c13384030052326c182963d1a8a214c0264043806e49bc02c805d06ae010cb1f92830c7e018a02ec68128864a0c005806280b349bc4a48d9706ad012e00f803b24de6174014802301b6012c2f185e524da0484b6b80de809749bc020801f0c12003c01681c50c220f0c01d802301b618a431387fb00be1884391804b03a22f640e3805904fe235c142922309ce020c2c7858d042602ac19f8075121d016626f94d90d75012e536804b09be0174abd809700b1012e46b86d108f6113c388401f808200a4016926f002e007c02580772a9e01f401180db0fc24dc455187af099e2ebc06c81dd0e1e08a48b281eb018d01f6020802d003e012c03b954f0096005c016926f01fe05a41fe826b04da4dc45518095099e263c05e80e480ef005c405838a803f5bb4b73927f0d0201dca6580d30046007a03bc017005200b41fc82ff03ed00a600996210051010604e8017005a01f401180db01ba021c34091792fb64a0c9b8800b019207040ca95532b8a2d743d88e1d1ba61bdc2bf81bf04fa3bdc39f80770081032604386812506002404e801700fa036c8bc93712db2326c01180dd0fb60744016926f0396138412894c11ba6215c10482130d721d2c5d44087813a01f401180dd01b6074400b81dd010e03242ea937116de012a064c09d00fa074401180dd010e036c00b802d24de07740648561301a4bf408b95e9039615fc59340ddac4203ca064c03700fa1f6c06d81d10046027400b926f010e4a0c31e86410cfa032406e989506ae532ca7294cd2201037601681c10cee19f400b830502ce0e2ca65846b17b2291442b829b01ba2622064c087250619f400b802d0396554c064807717b1032633b867d2996034a043c03f0086012c18b407d813a00b4937807d00e219f4b0996ed0f3a) (q (ReplayFast.packedGroup 6 0x3c59c801d01a604dc023801501ca01d41da81b101ae000404f802301aa5c3c5b1401d801e2ce400a80e5003a01d40e180a116ea01445a4839727c203c448b92fb240253bcb318b7116c661340114051803a070c5ba80a1001e2ce400a80e500ea34b4bf380d50176140444d83b50119011e06c801501ca01d40078b39076a007402380d3038602849ab8b74808f003c59c801501ca01d46d89022801f011c011801d002a039403a80a1001e034c0e18b752cc6144c466976510322d2403e938a801f028400a80e500ea0edc00780d5018238c4296400f80ea005407281a1015a0004007404780ea005402380d301ca02b406b800e808f007403a80f3057e0f6200ac01d00ea011c069807b002a2ce407980510e06007402380d3002a2ce403a807b01e6521c15f89f480a3070c00682bf0fe9011e03a80151672011c06c802f0f1e5be45a497412e76035437593550141011e732842e802b01d40238b75002a06340694015808e2dd400e80510b4201d43818003063e183418c80a101aa1404b4388c5119a22f443b8819271202445a497e70f5e06544e497d7260e02ec062822904fa160c017801507460a7c07880eb028a595410e81eb219d01460238b75003a01d406c805101a6028402c8b49075a4d5a02cc3e92fce5f5c14280de80a3011c5ba818d00e9011e00e80750386028406983b3026e0d2c02380d930de4944437802324d255b40d5939701a9011e00e81c301a601d4000809f2d7e03545b180cb1691007603a842f00d6034c0ca83dd008e2ce4552807500a22dd4057859100b2007407240598b4601d4194804080a30654050829f0126039480c805900a1024e05096bf01b2021e6bf802e80d706840544047808e02a200ec0530039011e02380dd154a01d49c58195014202ec06d967311aa0354072806b01b255a4281809280d72a9403a809f01ae053c5b180230b5617e427b806b230e021c44f40dd885e01d206dc35b005d032e1d79189014102761b0802e810f4c84233948d02a501b622381ac806b1a9c9bd4033aab6032a003d21f012e01d40648087000e2ba404e4007a652015c07d8375051200941d380a10342001c05680dd0a1a547c2cb88c102aa49a403c94b10b6a372c051400786ea0a24017853d014e062c1d384dd00f2001c000852f01aa2b442e286d90f5200cc3ec8034800f029c0c583a7000e143c154806d013a113429181090e1e139491385dd0176270492583b901b50426b7780e4820f11b4017400f801e0362050c1b101410406040921e811f0e8403940198d7a00ba000c0010031009e03a8097007601e200cc019004e023a07fc1c310bd038e0018757050a090a003c00701c5005600380148057001c01540fd800e06ea07cc007029103de003817881eb001c09e40c3800e030a029c00700a503ce003825481e3001c08a40e5800e5742070c00708a9037e003894c81bb001c5a240db800e21e206cc0072b010356003958481a7001cabf40d1800e26c2067c00707790326003889c818f001c92a40bd800e3912059c007128d02c6003977e815f001c45c40ad800e073a055c007021d02a600381c88147001c64440a1800e299a04ec00719b9026e0038ce6812f001c66b408b800e3162044c0070fc9020600387e2807f001c3f44033800e33aa00cc09f004e000c00082430e0a149c0ee803f0116006405840278a4e00cc2e986fd004e1cfc397930b27c500ce0038527004e1cfc0518454804f009c019403b8a1200ea019c0032a95009e04f8527011239ac3a3809700661b9c33e867b0002009a019c0230d96567404092751746118401940978e621d1c0448e6b0a4e027c3fe8001004e00fcb3d86c9289613a2044c43f012e02240008418812f0224382852719621d6c1359648812b601c7a24083800e020c011802f01525f72013c02708fe008a049c811005e001c061955881230eb4046c347005d01f605d807c80ff4ca402b810a80ef0a74017406da27e6142024c007000a2efc00380050fb201b4b3f80492c1e027c03a8023031201fc02b84fd18fe52ac3c7835913ea0d940a0406d800e110c03a80050046021cac28049013e17d403b8d0d00da53fa03bc0070092027c03b844a810f001c5df407f800e110cac24077814e44fc211888f2d99013609f878f29c251242ec80bb005e11140218813103500e6c2f802e800b001c03d8b53000e01ec03f800515ba0134644806f19d2008c53380770b4a111c01786bd249e010a002c00700fe01ec01c8023000a335c53388fd19c616ac2fc808588d200ba002c007029a01fc03d802300de33a401c8a6700d61454a8b8c8907ce138c041800480df001c043807f0886027c03d802319ae5614042844709e2338c4d8808d15ba22b4037802e811b001c03f809f00f6335c04289b10fb2070c21e90ae810b001c09e82550109021e003807b16a501361f381470b66070c422804d2ff102163ec891c80ff00b403dc399007101de02e9584809b18340de804d037100e603f807b032a01dc1d3802316ea285401c8ac5167100e600383a7197e2a9401c8827249a27a4b5f9585059a560203fc00700ee184403d83e100460e9c50a97f70a26598c05d88cd103201f6b6e802e80f701dc1d38b4880ef01dc0394079800e2b7203bc007005601d60038b5280e7001c656406d80da) (ReplayFast.packedGroup 6 0x49ac01185a507ca1e3c2d98365009a18a437d400f8046034c0608038801700341d3800501a603d4b7580d500163bf43ca808e801700341d3871d012d001600683a7000a028c9ca808e800b004400287d9001d001600683a700f204c418f8045000a16c4079921f012e029c00988390a7a529c67889bf104216fc0c58421123601cc222903117a6002c04c861f2bfa1e8401488a6802700149d9800f801e0362008c005001a0e9c07a80f3038604ec9bc8c98801f00341d3808700f10026007800d01ca02841d380a303d2034c281800900e603dc0c593e1122a228400880bd01ca003438983a700f21704080802280231bb41d380c9012e4f642b484d6801300341d380a3001a0e9c07280a103d2034c98a807907ba140c37680a500ee002405f87a30f76170448a8023102a23a42d8891f01da381439580bb00ca025c35194610a525022004c00d014202940f480d307ba1bb400492111c0609ac1428f8c801308dc00680a1014a0e9c0f480d3262a01e409883dd032a1e1c28186ed01e604a400487bb0b822454011881511d2247c0768e050e5602ec03280970d464184a304009832a0f7411b80f30252002400680a1014a0e9c98a80790a06180c2dd85c30f46225cbce80970022008c22392310b4e21ea008c0a10c1214a401780ab1c5e3e1c03493c900aa00ca007c0a1001e004c00880248027039400683a701a6033cc454011801a0e9c079881f00f20394050802f018616a41b092ae801f0034050850301ca1bb4389800f00ee013c4ff80a52d62034c9c58285010246aa007c00d074e022c007801100f200bc00681030142140c07286ed00d2030c09596b3104255bc0694011801a0e9c04580a10e264c5406983a7010201fc90f8096801f00341d380a10a0603943768023088e003c03c931501a60624b7992f9110e159c021802e801f028429980e4801b003c006801316720044069801501ca01bca0980a116ea005c552801d16c62714017401d801a003c00a80e50022034c037941316ea005c5528013167201d41a480a111a614ac06a85010052424a00bc00d001e0054072801101a601bca098b750026028459c807528162d242d083ad005e0d1c152887524a64bec3b492011f1e2dc49808b62802b0044069800d001e01d400a8b75013e035c077960f029e10f41cd90ae802b01d40098b39002a2a941a485a3258e218200ac0750022034c0098b39001e4c5c5a493e1072e245c07892fb24022dc4ad38343005e031c71c401180262ce400880e5002a54e45ba401580262ce400880e50f0e01d41d98137001a000404f81b101ae03545b180c12902008c2b1806c8023004c59c800d001e00445ba80012826035401184fd0141004e00680dd00263994072401381ba004c069800d001e01d41db801516ea03bc9ef40158026034c008c0750c220042009c00d001e004c23280e4802700bc063800f259e2d24006807507620f8c0019070801b028400680e5002a035406c807500261efc59c4013802a035406c8075001a0394c1e80d305561bb400792cf16920ec41f18d91214a09e4838400d81b2003c03a80a10556003406980132ff20f9c0a392cf024a06f45a482790f81004e03a800d01a601ec00a80d501b20284281800f01e62ce43c2834b193260e41f48b4900260eb45089039213e42a44398b750c3a22f45da8b71005e166c01a400d802a035403a80d901420aac281801716721e3c00e8b75001a5a1c5d388c0803b005406a807501b202841558503002e2ce400e83af16925bf437596f311ca2324017401d8182003c03a943110de20441fa80eb06860d7c0328d5b1549005e03a83b3286221bcb944015814203640078075055600545ba801d01ca005c41a80d3076e010455285b30042219c05d8b630a1e00fc03a82ab001e2d245ce88112e3203ac0328dc28083003c41a80d300ea0aacbef402180ea0074072800f01b20aac00a8b75002e20d406983b7004200fe1eb80812151008600785b310ce2d8c09f860500ea2d24992818f173a15b4455971906ca4dcc6e58b7101f637546c484872446008a00bc0e5001e01d459c802101a660d45a48017005d008603a90231671007600a8b7501b201d400789e90e1e034c4738b630a1e00745a496fd07be2ce41d99251213e148c011401d80be01d200ac0750c22005401f800501a61c3c00e80d900ea00849ab8b38804301d400a80232cc6036401f88c124d20014069870f00420d0c007878f24d60f94b7e8b4925ea2a9405986fa807f036400a80210a2e184403a82ab001e00fc85c907f07de42a41349537016e0252010c0232cc6233443b859f0c2201d415583f500820394023802110c2034c0588b38808301d400280d312b20ebc59c95071691005606c851700ea0aac00780150a3a5cc483a401581b201d45b18015154a010407280db0f7a233443b851700ea0aac1fa805116720ecc02e80d280a32a9430880750f1e02c4ba080d300c62d22020caa50b46184406c80750556010459c80db004202c4069401581b22d8c3de88cd10ee230c44885ef0a2e184403a82ab001e0054072803f217241fc02383ef215209dc13a898f090e5a7a023c00f00ea0fd401083ab0762034c4838b48802b233443b861100ea0c6438780d3002a0fd400ec3ab075e037c5a44015835201d2007c01d015a))) (q (ReplayFast.packedGroup 5 0x1664013934b0219003e00683a7000e026c002800901ce253c9ac800b801a0e9c003809b000a0024073809f012e008c0508079007620e42d58084801300341d380070136001407287830e260204050800901aa002c0668f01166a008c03c809d1201002e00683a7000e026c002800901aa1c4c040800b0bf6147c070400b801a034c0c483a70142001c04d800500120354389808101ca1e0c04b850f014e002c01185a50d4a003cb0780a90022108452d8bcf01f61da49c2882f0f31004600683a7000e026c00287130102003c00480d50142025c28780a70016008c35280e50f06004407d811d28ee022c47d8979005d00464b086bb1f69003e00683a7000e026c00287130102002406a80a1012e143c053800b0026008a005c5b12605001e00683a70c22002c00683a7000a0394308808900ce034c0c485f12c1623042d08d870146001c302800f014202b46e6801121921ee445b8487002a36fc07e90b90a422aac04b4015801a0e9c308806701a617c4b0588c1014202b4462888b01aa44fc2808097217214ac03880228023003403380d30dd61c14b0480d4801f02b48544007801a0e9c00280e500ce034c2f888eb07ae01ca002c00d074e0014003808b005a034c00780a3056600ac0394007801a0e9c00a80a3000e00341d38011000a01e4050801701f10056002800d074e00b406981370022026c05080f92eb202ec0608014802f003400283a7005a034c0c4809b0be2551c01e80bb002b1c0406a4011801a00141d3809b0be2008c2cf8617118a22f400780190145003e007800d074e3994047400f800a00341d3800b81f20282003d399011d0016050800f000a034c00683a70016028c09b800701b20044b54806101a9001e0078005001a0e9c3ec96bf000d004600683a7012e029c064800f0b620014069800b014604dc0c48cf50a1e03543878523089a489ca6c80bb2bfa121c0d28faf106e20ec448881509521c64074400f801a0e9c00580a3000a034c07a8023009213f406a800f002200543148a9f011d005600683a7012e029c01180d90d4a0054a8b8079023a258435d8f3c802b00341d3809701b2004e0838838802300341d3800f012e029c01180110dd2195441c4011801a0e9c00780970192001400580a301a6008c27e80d50e1e012406c801109ca13ac24380bb12f5004600683a701ea1634029808e801f00341d380050016028c069802309fa0354387804901b21a9428a85a501ea17ec00f851f0efe239c2bd858d088a014c03986070a7a398456389f6800f001c039400b801a00141d380f52dc20364005800f01aa5b8435d80110152020a008d4e10bc6) (q (ReplayFast.packedGroup 4 0x4c0018001038600dc98a80248003000c050800d074e001c04d80050012039c04f80970002035405380c901ca1e0c03c800f0016005421096cd1126226445e93211066067c07d96bd0ed2004200ac00d000a03943c183a7000e026c00480e70002035404f80970142000c007800b00f2296c5e780fb0ed24e1441888bd264200464c9802e801f0e9c03c85f90b56028c02281310d9a224cbf484211265002e00683a7000e026c002800901ce027c00080a10026003c0c58073030e0f743d980030bf216ac29f860901e6506496780c50c52002c6d980b90be61ec45378adb1c6a038a001c0a1002600341d380070136001400480e7013e025c00080d509ee029c24480c901ca20e429e8011004614bc00184890c0a0e9c0e180ff0bae524498a80a300e603dc9f0818b0b99004e00683a7000e026c002800901ce027c04b80a70002035407280d3031244fc99494ff00ae20b444788ab01f6019441c97ef2fd24eb429e859b00f21084068805b0b6614bc00d847d0146111468e400f801a0e9c003809b000a0024073809f012e000406a80a109ee029c24480c9001e17e441c8011004656a429781c3000701e400984a90db2000c05a8030802700341d38839020a012c4494011801a0e9c003809b000a0024073809f012e000406a84f7014e) (ReplayFast.packedGroup 0 0x341d380070136001400480e70142)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37689 : (runProg 6 (evenMask 217) (s37689,get4 s37689 0) p37689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h60 h62 h64 h72 h78 h84 h87 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37689 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,(R (R Z7187 u16 16) u64 64),(R u1 Z3 1)⟩,⟨(R Z962 u23 23),(R (R Z4751 u72 72) u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1661,(R Z5359 u84 84),Z1661,Z1661⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6400 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3637,(R Z7343 u16 16),(R (R Z190 u72 72) u84 84)⟩,⟨(R u87 Z1188 87),(R Z4884 u72 72),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1887,Z5665,Z1887,Z1887⟩,⟨(R u113 Z2557 113),Z6718,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z470,Z3862,Z7434,Z470⟩,⟨Z1336,(R Z5072 u78 78),Z1336,Z1336⟩,⟨Z2058,(R (R Z5809 u62 62) u126 126),Z2058,Z2058⟩,⟨Z2821,Z6872,Z2821,Z2821⟩⟩,⟨⟨Z615,(R Z4300 u84 84),Z7646,Z615⟩,⟨Z1505,(R Z5198 u84 84),Z1505,Z1505⟩,⟨(R u107 Z2232 107),Z6116,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2999,Z6972,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3432,Z7251,(R u65 Z34 65)⟩,⟨Z1001,(R Z4783 u72 72),Z1001,Z1001⟩,⟨Z1731,(R Z5383 u84 84),Z1731,Z1731⟩,⟨Z2477,Z6442,Z2477,Z2477⟩⟩,⟨⟨Z247,Z3684,(R Z7372 u16 16),Z247⟩,⟨(R u22 Z1216 22),(R Z4913 u78 78),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z1956,(R (R Z5703 u62 62) u126 126),Z1956,Z1956⟩,⟨Z2626,(R Z6767 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R Z506 u78 78),(R Z4000 u72 72),(R Z7478 u64 64),(R Z506 u78 78)⟩,⟨Z1361,(R Z5118 u78 78),Z1361,Z1361⟩,⟨Z2078,(R (R Z5845 u62 62) u126 126),Z2078,Z2078⟩,⟨Z2852,(R Z6901 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z724,(R (R Z4505 u62 62) u126 126),Z7680,Z724⟩,⟨(R u30 (R u22 Z1527 22) 30),Z5253,(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6234 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7012,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,(R Z7301 u16 16),(R u65 Z68 65)⟩,⟨(R u30 (R u22 Z1097 22) 30),(R Z4839 u72 72),(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨Z1781,(R (R (R Z5410 u62 62) u84 84) u126 126),Z1781,Z1781⟩,⟨(R u113 Z2508 113),Z6518,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z309,Z3758,(R (R Z7391 u16 16) u64 64),Z309⟩,⟨Z1284,(R Z4951 u84 84),Z1284,Z1284⟩,⟨Z1987,(R (R Z5745 u62 62) u126 126),Z1987,Z1987⟩,⟨(R u49 Z2682 49),Z6790,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z551 107),Z4108,Z7526,(R u107 Z551 107)⟩,⟨Z1412,(R Z5141 u78 78),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5980,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2878,(R Z6929 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z809,Z4596,Z7755,Z809⟩,⟨(R Z1594 u23 23),Z5276,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2306 45),(R Z6278 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3236 u64 64),(R Z7053 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3559,(R Z7324 u16 16),(R u65 Z130 65)⟩,⟨(R u30 (R u22 Z1113 22) 30),(R Z4861 u72 72),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z1853,Z5633,Z1853,Z1853⟩,⟨(R u49 Z2524 49),Z6653,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z369,Z3823,Z7413,Z369⟩,⟨Z1311,Z5024,Z1311,Z1311⟩,⟨Z2038,Z5774,Z2038,Z2038⟩,⟨(R (R Z2782 u86 86) u126 126),Z6823,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z596,(R Z4168 u78 78),Z7576,Z596⟩,⟨(R u60 Z1433 60),(R Z5167 u78 78),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2206,Z6046,Z2206,Z2206⟩,⟨(R u113 Z2924 113),Z6949,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4708,(R Z7839 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1614,(R Z5340 u84 84),Z1614,Z1614⟩,⟨(R u109 Z2324 109),Z6328,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7133,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,Z7192,(R u65 Z19 65)⟩,⟨(R Z986 u84 84),(R (R Z4757 u72 72) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1671,(R Z5364 u84 84),Z1671,Z1671⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6410,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3653,(R Z7349 u16 16),(R u1 Z195 1)⟩,⟨(R u87 Z1194 87),(R Z4894 u72 72),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 Z1892 45),(R (R Z5670 u62 62) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2578 49),Z6726,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z477,Z3868,Z7449,Z477⟩,⟨Z1343,(R (R Z5078 u78 78) u84 84),Z1343,Z1343⟩,⟨Z2062,Z5819,Z2062,Z2062⟩,⟨(R u87 Z2829 87),(R Z6880 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4308 u62 62) u84 84) u126 126),(R Z7651 u64 64),(R u45 Z622 45)⟩,⟨Z1510,(R Z5203 u84 84),Z1510,Z1510⟩,⟨(R u107 Z2236 107),Z6140,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3037 107),Z6977,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3437,Z7280,(R u1 Z39 1)⟩,⟨Z1005,(R (R Z4789 u72 72) u84 84),Z1005,Z1005⟩,⟨Z1756,(R (R (R Z5388 u62 62) u84 84) u126 126),Z1756,Z1756⟩,⟨Z2481,Z6464,Z2481,Z2481⟩⟩,⟨⟨(R u22 Z263 22),Z3694,(R (R Z7376 u16 16) u64 64),(R u22 Z263 22)⟩,⟨Z1220,Z4926,Z1220,Z1220⟩,⟨Z1967,Z5712,Z1967,Z1967⟩,⟨Z2647,(R Z6775 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R Z510 u78 78),(R Z4020 u72 72),Z7484,(R Z510 u78 78)⟩,⟨Z1383,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1383,Z1383⟩,⟨Z2086,(R (R Z5855 u62 62) u126 126),Z2086,Z2086⟩,⟨(R Z2864 u64 64),Z6913,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4514,(R Z7684 u64 64),(R Z748 u16 16)⟩,⟨(R u30 (R u22 Z1536 22) 30),Z5258,(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6242 u16 16),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u45 Z3121 45),Z7020,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z87,Z3498,(R Z7305 u16 16),Z87⟩,⟨(R u22 Z1101 22),(R (R (R Z4847 u62 62) u72 72) u126 126),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u43 Z1792 43),Z5587,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2512 113),Z6560,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3762,(R (R Z7396 u16 16) u64 64),(R u87 Z343 87)⟩,⟨Z1292,Z4982,Z1292,Z1292⟩,⟨Z1991,(R (R Z5752 u62 62) u126 126),Z1991,Z1991⟩,⟨(R u113 Z2713 113),Z6800,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4120,Z7553,(R u107 Z558 107)⟩,⟨Z1419,(R (R (R Z5146 u62 62) u78 78) u126 126),Z1419,Z1419⟩,⟨Z2175,Z5997,Z2175,Z2175⟩,⟨Z2882,Z6933,Z2882,Z2882⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4620,(R Z7765 u64 64),(R (R Z824 u72 72) u78 78)⟩,⟨Z1602,(R (R Z5290 u62 62) u126 126),Z1602,Z1602⟩,⟨(R u45 Z2310 45),(R Z6286 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3241,(R Z7063 u16 16),Z3241,Z3241⟩⟩⟩,⟨⟨⟨Z158,Z3608,(R Z7328 u16 16),Z158⟩,⟨(R u87 Z1176 87),(R Z4867 u72 72),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1861,(R (R Z5645 u62 62) u126 126),Z1861,Z1861⟩,⟨(R u49 Z2529 49),(R Z6686 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3829,Z7419,(R Z377 u16 16)⟩,⟨Z1315,Z5036,Z1315,Z1315⟩,⟨Z2046,(R (R Z5784 u62 62) u126 126),Z2046,Z2046⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z6828 u64 64),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z603,(R (R (R Z4184 u62 62) u78 78) u126 126),Z7593,Z603⟩,⟨Z1451,(R Z5173 u78 78),Z1451,Z1451⟩,⟨(R u43 Z2216 43),Z6058,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2946,Z6959,Z2946,Z2946⟩⟩,⟨⟨Z907,(R (R Z4731 u62 62) u126 126),(R Z7845 u64 64),Z907⟩,⟨(R u87 Z1618 87),(R Z5344 u84 84),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2328 109),Z6340,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3315 u124 124),(R Z7169 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3392,(R Z7226 u64 64),(R u65 Z23 65)⟩,⟨Z993,(R (R Z4761 u72 72) u78 78),Z993,Z993⟩,⟨(R Z1675 u94 94),(R Z5373 u84 84),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨Z2435,Z6422,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z226 65),Z3672,(R Z7354 u16 16),(R u65 Z226 65)⟩,⟨(R u87 Z1198 87),(R (R (R Z4903 u62 62) u72 72) u126 126),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 Z1918 109),Z5688,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2602 113),Z6736,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z485,Z3882,Z7464,Z485⟩,⟨Z1353,(R (R Z5082 u78 78) u84 84),Z1353,Z1353⟩,⟨Z2066,(R (R Z5830 u62 62) u126 126),Z2066,Z2066⟩,⟨Z2834,Z6888,Z2834,Z2834⟩⟩,⟨⟨(R u109 Z657 109),Z4452,Z7669,(R u109 Z657 109)⟩,⟨(R Z1516 u94 94),Z5235,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2240 107),Z6160,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3045 107),(R Z6981 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3454,(R Z7291 u64 64),(R u1 Z44 1)⟩,⟨Z1009,(R (R Z4793 u72 72) u84 84),Z1009,Z1009⟩,⟨Z1771,(R (R (R Z5395 u62 62) u84 84) u126 126),Z1771,Z1771⟩,⟨Z2485,Z6472,Z2485,Z2485⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3712,(R Z7383 u16 16),(R (R Z295 u72 72) u78 78)⟩,⟨Z1254,(R Z4939 u84 84),Z1254,Z1254⟩,⟨Z1976,(R (R Z5723 u62 62) u126 126),Z1976,Z1976⟩,⟨Z2666,Z6779,Z2666,Z2666⟩⟩,⟨⟨(R u43 Z522 43),(R Z4048 u72 72),(R Z7500 u64 64),(R u43 Z522 43)⟩,⟨Z1388,(R Z5129 u78 78),Z1388,Z1388⟩,⟨Z2096,(R (R Z5871 u62 62) u126 126),Z2096,Z2096⟩,⟨Z2868,(R Z6919 u16 16),Z2868,Z2868⟩⟩,⟨⟨Z755,Z4556,Z7708,Z755⟩,⟨Z1576,Z5264,Z1576,Z1576⟩,⟨(R u107 Z2273 107),(R Z6256 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3150 109),(R Z7026 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,(R Z7314 u16 16),(R u65 Z115 65)⟩,⟨(R u22 Z1105 22),(R Z4851 u72 72),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u107 Z1819 107),(R (R Z5596 u62 62) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2516 113),Z6612,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z354,Z3769,Z7401,Z354⟩,⟨Z1302,Z4996,Z1302,Z1302⟩,⟨Z1995,Z5757,Z1995,Z1995⟩,⟨(R u113 Z2720 113),Z6806,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z579,(R Z4142 u78 78),Z7567,Z579⟩,⟨(R u60 Z1423 60),(R Z5152 u78 78),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2179,Z6012,Z2179,Z2179⟩,⟨Z2886,Z6940,Z2886,Z2886⟩⟩,⟨⟨(R Z828 u72 72),Z4656,(R Z7814 u64 64),(R Z828 u72 72)⟩,⟨(R u87 Z1606 87),Z5299,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2314 109),Z6296,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3260,Z7070,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z162,Z3615,(R Z7335 u16 16),Z162⟩,⟨(R u87 Z1180 87),(R Z4871 u72 72),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1869,Z5653,Z1869,Z1869⟩,⟨(R u113 Z2549 113),(R Z6698 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3843,Z7426,(R u65 Z437 65)⟩,⟨(R u30 Z1319 30),(R (R Z5045 u62 62) u126 126),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2050,Z5791,Z2050,Z2050⟩,⟨Z2804,Z6844,Z2804,Z2804⟩⟩,⟨⟨Z607,(R (R Z4248 u62 62) u126 126),Z7619,Z607⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R (R Z5181 u62 62) u78 78) u126 126),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u43 Z2223 43),Z6078,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2971 u62 62),Z6964,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R Z4735 u72 72) u84 84),(R Z7851 u64 64),(R (R Z932 u84 84) u86 86)⟩,⟨(R u30 Z1627 30),(R (R (R Z5350 u62 62) u84 84) u126 126),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 Z2333 45),Z6352,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3321,(R Z7176 u16 16),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3399,(R Z7237 u64 64),(R u65 Z28 65)⟩,⟨Z997,(R (R Z4768 u72 72) u84 84),Z997,Z997⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5377 u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6432,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3679,(R Z7359 u16 16),(R u65 Z233 65)⟩,⟨(R u22 Z1212 22),(R Z4909 u78 78),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u109 Z1931 109),Z5697,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),Z6762,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z499,Z3886,(R Z7473 u64 64),Z499⟩,⟨Z1357,(R (R Z5087 u78 78) u84 84),Z1357,Z1357⟩,⟨Z2070,Z5839,Z2070,Z2070⟩,⟨Z2844,Z6895,Z2844,Z2844⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4464 u62 62) u126 126),Z7675,(R u109 Z664 109)⟩,⟨(R u30 (R u22 Z1521 22) 30),Z5247,(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u43 Z2244 43),Z6186,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6996,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3463,(R Z7296 u16 16),(R u65 Z64 65)⟩,⟨(R u87 Z1083 87),(R (R Z4798 u72 72) u84 84),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1776,(R (R (R Z5401 u62 62) u84 84) u126 126),Z1776,Z1776⟩,⟨(R u49 Z2496 49),Z6480,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z3733,(R (R Z7387 u16 16) u64 64),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1278,(R Z4943 u84 84),Z1278,Z1278⟩,⟨Z1983,(R (R Z5736 u62 62) u126 126),Z1983,Z1983⟩,⟨(R (R Z2678 u84 84) u124 124),Z6786,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u107 Z542 107),Z4080,Z7507,(R u107 Z542 107)⟩,⟨Z1408,(R (R (R Z5136 u62 62) u78 78) u126 126),Z1408,Z1408⟩,⟨(R Z2100 u72 72),(R Z5968 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2873,(R Z6925 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z773,(R (R Z4583 u62 62) u126 126),(R Z7732 u64 64),Z773⟩,⟨Z1584,Z5270,Z1584,Z1584⟩,⟨(R u45 Z2299 45),(R Z6270 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3226,Z7032,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3524,(R (R Z7319 u16 16) u64 64),(R u65 Z125 65)⟩,⟨(R u30 (R u22 Z1109 22) 30),(R (R (R Z4857 u62 62) u72 72) u126 126),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z1837,(R (R Z5615 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2520 113),(R Z6628 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z360,Z3793,Z7407,Z360⟩,⟨Z1307,Z5003,Z1307,Z1307⟩,⟨Z2018,Z5769,Z2018,Z2018⟩,⟨Z2734,Z6814,Z2734,Z2734⟩⟩,⟨⟨(R Z590 u16 16),(R Z4152 u78 78),Z7572,(R Z590 u16 16)⟩,⟨(R u60 Z1429 60),(R Z5161 u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2202,Z6034,Z2202,Z2202⟩,⟨Z2890,Z6944,Z2890,Z2890⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4688 u62 62) u126 126),Z7833,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1610,Z5306,Z1610,Z1610⟩,⟨(R u109 Z2320 109),Z6304,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3298,Z7108,Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z176,Z3620,(R Z7339 u16 16),Z176⟩,⟨(R u87 Z1184 87),(R Z4876 u72 72),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1882,(R (R Z5661 u62 62) u126 126),Z1882,Z1882⟩,⟨(R u113 Z2553 113),Z6713,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z455,Z3858,Z7430,Z455⟩,⟨(R u30 Z1325 30),(R (R Z5056 u62 62) u126 126),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2054,Z5798,Z2054,Z2054⟩,⟨(R u87 Z2817 87),(R Z6868 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z611,(R Z4280 u84 84),Z7628,Z611⟩,⟨(R u30 Z1468 30),(R Z5189 u78 78),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2227 107),(R Z6098 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6968,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z957 u23 23),(R Z4746 u72 72),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1657,(R Z5354 u84 84),Z1657,Z1657⟩,⟨(R u109 Z2356 109),Z6372,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3326,(R Z7183 u16 16),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3351,Z7189,(R u1 Z8 1)⟩,⟨(R u87 Z979 87),(R (R (R Z4752 u72 72) u78 78) u84 84),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1668,(R (R (R Z5361 u62 62) u84 84) u126 126),Z1668,Z1668⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6402,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3639,(R Z7345 u16 16),(R (R Z192 u72 72) u84 84)⟩,⟨(R u87 Z1189 87),(R Z4885 u72 72),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1888,Z5666,Z1888,Z1888⟩,⟨(R u113 Z2558 113),Z6719,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z471,Z3863,Z7442,Z471⟩,⟨Z1337,(R (R Z5075 u78 78) u84 84),Z1337,Z1337⟩,⟨Z2059,(R (R Z5812 u62 62) u126 126),Z2059,Z2059⟩,⟨(R u87 Z2822 87),(R Z6873 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z616,(R (R (R Z4305 u62 62) u84 84) u126 126),Z7647,Z616⟩,⟨Z1506,(R Z5199 u84 84),Z1506,Z1506⟩,⟨(R u107 Z2233 107),Z6118,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z6974,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨Z35,Z3433,Z7255,Z35⟩,⟨Z1002,(R (R Z4786 u72 72) u84 84),Z1002,Z1002⟩,⟨Z1742,(R Z5384 u84 84),Z1742,Z1742⟩,⟨Z2478,(R Z6446 u64 64),Z2478,Z2478⟩⟩,⟨⟨Z258,Z3686,(R Z7373 u16 16),Z258⟩,⟨(R u22 Z1217 22),(R Z4915 u78 78),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z1959,(R (R Z5707 u62 62) u126 126),Z1959,Z1959⟩,⟨Z2628,(R Z6769 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R Z507 u78 78),(R Z4004 u72 72),Z7479,(R Z507 u78 78)⟩,⟨Z1362,(R Z5119 u78 78),Z1362,Z1362⟩,⟨Z2080,Z5846,Z2080,Z2080⟩,⟨Z2853,Z6902,Z2853,Z2853⟩⟩,⟨⟨Z735,(R (R Z4506 u62 62) u126 126),(R Z7681 u64 64),Z735⟩,⟨(R u30 (R u22 Z1530 22) 30),Z5254,(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨(R u43 Z2249 43),(R Z6236 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3105,(R Z7015 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,(R Z7302 u16 16),(R u65 Z69 65)⟩,⟨(R u22 Z1098 22),(R Z4841 u72 72),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1782,(R (R (R Z5413 u62 62) u84 84) u126 126),Z1782,Z1782⟩,⟨(R u113 Z2509 113),Z6540,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3759,(R Z7392 u16 16),(R Z323 u23 23)⟩,⟨Z1286,Z4979,Z1286,Z1286⟩,⟨Z1988,Z5746,Z1988,Z1988⟩,⟨(R u49 Z2694 49),(R Z6792 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4113 u62 62) u126 126),Z7527,(R u107 Z554 107)⟩,⟨Z1413,(R Z5142 u78 78),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5982,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2879,(R Z6930 u16 16),Z2879,Z2879⟩⟩,⟨⟨Z810,Z4604,(R Z7758 u64 64),Z810⟩,⟨Z1599,Z5279,Z1599,Z1599⟩,⟨(R u45 Z2307 45),(R Z6280 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3237,(R Z7056 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z139,Z3572,(R Z7325 u16 16),Z139⟩,⟨(R u22 Z1114 22),(R Z4863 u72 72),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1856,(R (R Z5636 u62 62) u126 126),Z1856,Z1856⟩,⟨(R u49 Z2525 49),Z6658,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z372,Z3825,Z7415,Z372⟩,⟨(R u30 Z1312 30),(R (R Z5027 u62 62) u126 126),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2041,(R (R Z5777 u62 62) u126 126),Z2041,Z2041⟩,⟨(R Z2783 u86 86),Z6824,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z597,(R Z4174 u78 78),(R Z7577 u64 64),Z597⟩,⟨Z1440,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1440,Z1440⟩,⟨(R u43 Z2212 43),Z6050,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2928 113),Z6954,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4713 u62 62) u126 126),(R Z7841 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1615 87),(R Z5341 u84 84),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2325 109),Z6332,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7136 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,Z7200,(R u65 Z20 65)⟩,⟨Z990,(R (R Z4758 u72 72) u78 78),Z990,Z990⟩,⟨(R Z1672 u94 94),(R Z5368 u84 84),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6412,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3654,(R Z7350 u16 16),(R u1 Z206 1)⟩,⟨(R u87 Z1195 87),(R (R (R Z4896 u62 62) u72 72) u126 126),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u45 Z1898 45),Z5671,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2579 49),Z6727,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z478,Z3875,Z7451,Z478⟩,⟨Z1347,(R (R Z5079 u78 78) u84 84),Z1347,Z1347⟩,⟨Z2063,(R (R Z5821 u62 62) u126 126),Z2063,Z2063⟩,⟨(R u87 Z2831 87),(R Z6883 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4312 u84 84),Z7663,(R u45 Z628 45)⟩,⟨(R Z1513 u94 94),(R Z5204 u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2237 107),Z6148,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3041 107),Z6978,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3439,(R Z7282 u64 64),(R u1 Z41 1)⟩,⟨Z1006,(R (R Z4790 u72 72) u84 84),Z1006,Z1006⟩,⟨Z1768,(R Z5389 u84 84),Z1768,Z1768⟩,⟨Z2482,Z6466,Z2482,Z2482⟩⟩,⟨⟨(R u22 Z267 22),Z3707,(R Z7377 u16 16),(R u22 Z267 22)⟩,⟨Z1221,Z4931,Z1221,Z1221⟩,⟨Z1972,Z5713,Z1972,Z1972⟩,⟨(R u60 Z2648 60),(R Z6776 u16 16),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4036 u72 72),(R Z7485 u64 64),(R Z511 u78 78)⟩,⟨Z1384,(R Z5126 u78 78),Z1384,Z1384⟩,⟨Z2087,(R (R Z5858 u62 62) u126 126),Z2087,Z2087⟩,⟨(R Z2865 u64 64),(R Z6916 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4520,(R Z7686 u64 64),(R Z749 u16 16)⟩,⟨Z1572,Z5261,Z1572,Z1572⟩,⟨(R u107 Z2269 107),(R Z6244 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3143 109),(R Z7021 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3500,(R (R Z7306 u16 16) u64 64),(R u1 Z89 1)⟩,⟨(R u22 Z1102 22),(R Z4848 u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u43 Z1793 43),Z5591,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2513 113),(R Z6566 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3763,(R (R Z7397 u16 16) u64 64),(R u87 Z345 87)⟩,⟨Z1293,Z4986,Z1293,Z1293⟩,⟨Z1992,Z5754,Z1992,Z1992⟩,⟨(R u113 Z2714 113),Z6801,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z559,(R (R Z4128 u78 78) u84 84),Z7557,Z559⟩,⟨(R u60 Z1420 60),(R Z5148 u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2176,Z6000,Z2176,Z2176⟩,⟨Z2883,Z6934,Z2883,Z2883⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4624,(R Z7767 u64 64),(R (R Z825 u72 72) u78 78)⟩,⟨(R u87 Z1603 87),Z5293,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2311 45),(R Z6288 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3242,(R Z7064 u16 16),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z159,Z3609,(R Z7330 u16 16),Z159⟩,⟨(R u87 Z1177 87),(R Z4868 u72 72),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1862,Z5646,Z1862,Z1862⟩,⟨(R u49 Z2530 49),(R Z6688 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3830,Z7420,(R Z378 u16 16)⟩,⟨Z1316,(R (R Z5040 u62 62) u126 126),Z1316,Z1316⟩,⟨Z2047,(R (R Z5788 u62 62) u126 126),Z2047,Z2047⟩,⟨Z2787,Z6833,Z2787,Z2787⟩⟩,⟨⟨Z604,(R Z4186 u78 78),(R Z7596 u64 64),Z604⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R (R Z5176 u62 62) u78 78) u126 126),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u43 Z2218 43),Z6062,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u60 Z2949 60),Z6960,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z929,(R (R Z4732 u62 62) u126 126),(R Z7847 u64 64),Z929⟩,⟨Z1621,(R Z5345 u84 84),Z1621,Z1621⟩,⟨Z2329,(R Z6346 u64 64),Z2329,Z2329⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7173 u16 16),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3394,Z7228,(R u65 Z24 65)⟩,⟨Z994,(R (R Z4763 u72 72) u78 78),Z994,Z994⟩,⟨Z1676,(R Z5374 u84 84),Z1676,Z1676⟩,⟨(R Z2456 u64 64),Z6426,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3674,(R Z7356 u16 16),(R u65 Z227 65)⟩,⟨(R u87 Z1199 87),(R Z4904 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 Z1924 109),(R (R Z5691 u62 62) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2603 113),Z6742,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z488,Z3883,(R Z7467 u64 64),Z488⟩,⟨(R Z1354 u94 94),(R (R Z5083 u78 78) u84 84),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2067,(R (R Z5833 u62 62) u126 126),Z2067,Z2067⟩,⟨Z2840,Z6889,Z2840,Z2840⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4461 u62 62) u126 126),(R Z7672 u64 64),(R u109 Z659 109)⟩,⟨(R Z1517 u94 94),Z5240,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2241 107),(R Z6168 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3047 u124 124),Z6988,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,(R Z7293 u16 16),(R u1 Z45 1)⟩,⟨Z1042,(R (R Z4794 u72 72) u84 84),Z1042,Z1042⟩,⟨Z1772,(R Z5397 u84 84),Z1772,Z1772⟩,⟨Z2486,Z6474,Z2486,Z2486⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3716,(R Z7384 u16 16),(R (R Z296 u72 72) u86 86)⟩,⟨Z1255,(R Z4940 u84 84),Z1255,Z1255⟩,⟨Z1979,(R (R Z5730 u62 62) u126 126),Z1979,Z1979⟩,⟨(R Z2675 u124 124),Z6780,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4060 u84 84),Z7502,(R u43 Z525 43)⟩,⟨Z1391,(R Z5130 u78 78),Z1391,Z1391⟩,⟨(R Z2097 u72 72),Z5954,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2869,(R Z6920 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z756,Z4560,(R Z7722 u64 64),Z756⟩,⟨Z1578,(R (R Z5266 u62 62) u126 126),Z1578,Z1578⟩,⟨(R u107 Z2275 107),(R Z6261 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3151 109),Z7027,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3517,(R Z7315 u16 16),(R u65 Z116 65)⟩,⟨(R u30 (R u22 Z1106 22) 30),(R Z4852 u72 72),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨(R u107 Z1827 107),Z5604,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2517 113),Z6614,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z356,Z3771,Z7404,Z356⟩,⟨Z1304,(R (R Z5000 u62 62) u126 126),Z1304,Z1304⟩,⟨Z1996,(R (R Z5759 u62 62) u126 126),Z1996,Z1996⟩,⟨(R u113 Z2725 113),Z6808,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4144 u78 78),Z7568,(R Z586 u16 16)⟩,⟨(R u60 Z1426 60),(R (R (R Z5155 u62 62) u78 78) u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2198,Z6014,Z2198,Z2198⟩,⟨Z2887,Z6941,Z2887,Z2887⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z4668 u62 62) u126 126),(R Z7822 u64 64),(R (R Z829 u72 72) u78 78)⟩,⟨(R u87 Z1607 87),(R (R Z5301 u62 62) u126 126),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2315 109),Z6298,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3261,Z7078,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z163,Z3616,(R Z7336 u16 16),Z163⟩,⟨(R u87 Z1181 87),(R Z4872 u72 72),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1875,Z5656,Z1875,Z1875⟩,⟨(R u113 Z2550 113),(R Z6700 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3847,Z7427,(R u65 Z440 65)⟩,⟨(R u30 Z1320 30),Z5046,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2051,Z5792,Z2051,Z2051⟩,⟨(R Z2810 u23 23),(R Z6847 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z608,(R Z4268 u84 84),(R Z7622 u64 64),Z608⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5182 u78 78),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u43 Z2224 43),Z6082,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2982,Z6965,Z2982,Z2982⟩⟩,⟨⟨(R Z933 u84 84),(R Z4740 u72 72),(R Z7852 u64 64),(R Z933 u84 84)⟩,⟨(R u30 Z1636 30),(R Z5351 u84 84),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 Z2334 45),Z6354,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3323,(R Z7177 u16 16),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3412,Z7238,(R u65 Z29 65)⟩,⟨Z998,(R Z4772 u72 72),Z998,Z998⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5378 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6434,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z237 65),Z3680,(R Z7360 u16 16),(R u65 Z237 65)⟩,⟨(R u22 Z1213 22),(R Z4910 u78 78),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z1939,Z5698,Z1939,Z1939⟩,⟨(R u113 Z2614 113),(R Z6764 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z500,(R (R Z3980 u72 72) u78 78),Z7474,Z500⟩,⟨(R Z1358 u94 94),(R Z5115 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2072,(R (R Z5841 u62 62) u126 126),Z2072,Z2072⟩,⟨Z2846,Z6897,Z2846,Z2846⟩⟩,⟨⟨(R Z665 u78 78),Z4492,(R Z7677 u64 64),(R Z665 u78 78)⟩,⟨(R u30 Z1522 30),Z5248,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6218,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6997,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3464,(R Z7297 u16 16),(R u65 Z65 65)⟩,⟨(R u87 Z1084 87),(R Z4833 u72 72),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1778,(R Z5402 u84 84),Z1778,Z1778⟩,⟨(R u49 Z2505 49),Z6486,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z300,Z3735,(R Z7388 u16 16),Z300⟩,⟨Z1279,(R Z4946 u84 84),Z1279,Z1279⟩,⟨Z1984,Z5737,Z1984,Z1984⟩,⟨(R (R Z2679 u84 84) u124 124),Z6787,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u107 Z545 107),Z4084,Z7508,(R u107 Z545 107)⟩,⟨Z1409,(R Z5137 u78 78),Z1409,Z1409⟩,⟨(R Z2101 u72 72),Z5972,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2875,(R Z6926 u16 16),Z2875,Z2875⟩⟩,⟨⟨Z774,(R (R Z4584 u62 62) u126 126),Z7748,Z774⟩,⟨Z1585,Z5271,Z1585,Z1585⟩,⟨(R u45 Z2300 45),(R Z6272 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3232 u64 64),(R Z7033 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,(R Z7320 u16 16),(R u65 Z126 65)⟩,⟨(R u30 (R u22 Z1110 22) 30),(R Z4858 u72 72),(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨Z1843,Z5621,Z1843,Z1843⟩,⟨(R u113 Z2521 113),Z6630,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z363,Z3794,Z7408,Z363⟩,⟨(R u30 Z1308 30),(R (R Z5010 u62 62) u126 126),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2020,Z5770,Z2020,Z2020⟩,⟨(R u22 Z2750 22),(R Z6817 u64 64),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4156 u78 78),Z7573,(R Z591 u16 16)⟩,⟨Z1430,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1430,Z1430⟩,⟨Z2203,(R Z6040 u16 16),Z2203,Z2203⟩,⟨Z2891,(R Z6945 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4692,Z7834,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1611,(R (R Z5308 u62 62) u126 126),Z1611,Z1611⟩,⟨(R u109 Z2321 109),Z6312,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3299,Z7112,Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z182,Z3632,(R Z7340 u16 16),Z182⟩,⟨(R u87 Z1185 87),(R Z4878 u72 72),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1884,Z5662,Z1884,Z1884⟩,⟨(R u113 Z2554 113),(R Z6715 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z459,Z3859,Z7431,Z459⟩,⟨(R u30 Z1326 30),(R (R Z5057 u78 78) u84 84),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2055,(R (R Z5800 u62 62) u126 126),Z2055,Z2055⟩,⟨Z2818,Z6869,Z2818,Z2818⟩⟩,⟨⟨Z612,(R Z4292 u84 84),(R Z7629 u64 64),Z612⟩,⟨(R u30 Z1471 30),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2228 107),(R Z6100 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2995 u124 124) u126 126),Z6969,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R Z958 u23 23),(R Z4747 u72 72),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1658,(R Z5356 u84 84),Z1658,Z1658⟩,⟨(R u109 Z2357 109),Z6384,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3327,(R Z7184 u16 16),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3352,Z7190,(R u1 Z16 1)⟩,⟨(R u87 Z980 87),(R (R Z4755 u72 72) u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1669,(R Z5362 u84 84),Z1669,Z1669⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6404,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3641,(R Z7347 u16 16),(R (R Z193 u72 72) u84 84)⟩,⟨(R u87 Z1190 87),(R (R (R Z4887 u62 62) u72 72) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1889,Z5667,Z1889,Z1889⟩,⟨Z2574,Z6721,Z2574,Z2574⟩⟩,⟨⟨Z472,Z3864,(R Z7443 u64 64),Z472⟩,⟨Z1341,(R (R Z5076 u78 78) u84 84),Z1341,Z1341⟩,⟨Z2060,(R (R Z5816 u62 62) u126 126),Z2060,Z2060⟩,⟨(R u87 Z2823 87),Z6874,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z617,(R (R (R Z4306 u62 62) u84 84) u126 126),Z7648,Z617⟩,⟨Z1507,(R Z5201 u84 84),Z1507,Z1507⟩,⟨(R u107 Z2234 107),Z6120,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u60 (R u43 Z3009 43) 60),Z6975,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3434,(R Z7256 u64 64),(R u1 Z37 1)⟩,⟨Z1003,(R (R Z4787 u72 72) u84 84),Z1003,Z1003⟩,⟨Z1754,(R Z5385 u84 84),Z1754,Z1754⟩,⟨Z2479,(R Z6448 u64 64),Z2479,Z2479⟩⟩,⟨⟨(R u22 Z261 22),Z3688,(R Z7374 u16 16),(R u22 Z261 22)⟩,⟨Z1218,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1218,Z1218⟩,⟨Z1962,Z5710,Z1962,Z1962⟩,⟨(R u60 Z2645 60),(R Z6773 u16 16),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4012 u72 72),(R Z7482 u64 64),(R Z508 u78 78)⟩,⟨Z1365,(R Z5122 u78 78),Z1365,Z1365⟩,⟨Z2081,(R (R Z5848 u62 62) u126 126),Z2081,Z2081⟩,⟨Z2856,Z6904,Z2856,Z2856⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4507 u62 62) u126 126),Z7682,(R Z746 u16 16)⟩,⟨(R u30 Z1531 30),(R (R Z5256 u62 62) u126 126),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6238 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u45 Z3117 45),Z7016,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,(R Z7303 u16 16),(R u65 Z70 65)⟩,⟨(R u22 Z1099 22),(R Z4844 u72 72),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1784,(R Z5414 u84 84),Z1784,Z1784⟩,⟨(R u113 Z2510 113),Z6552,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3760,(R Z7393 u16 16),(R u87 Z340 87)⟩,⟨Z1287,Z4980,Z1287,Z1287⟩,⟨Z1989,(R (R Z5748 u62 62) u126 126),Z1989,Z1989⟩,⟨(R u113 Z2708 113),Z6794,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4115 u62 62) u126 126),(R Z7530 u64 64),(R u107 Z556 107)⟩,⟨(R u60 Z1417 60),(R Z5143 u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5984,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2880,(R (R Z6931 u16 16) u64 64),Z2880,Z2880⟩⟩,⟨⟨Z813,Z4608,Z7759,Z813⟩,⟨(R u87 Z1600 87),Z5281,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2308 45),(R Z6282 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3238,(R Z7058 u16 16),Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z141,Z3575,(R Z7326 u16 16),Z141⟩,⟨(R u30 (R u22 Z1115 22) 30),(R Z4864 u72 72),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z1858,Z5637,Z1858,Z1858⟩,⟨(R u49 Z2526 49),(R Z6672 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3826,Z7417,(R Z374 u16 16)⟩,⟨(R u30 Z1313 30),Z5028,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2043,Z5778,Z2043,Z2043⟩,⟨(R (R Z2784 u86 86) u126 126),Z6825,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨Z599,(R Z4176 u78 78),Z7584,Z599⟩,⟨Z1442,(R Z5171 u78 78),Z1442,Z1442⟩,⟨(R u43 Z2213 43),Z6054,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2937 113),Z6955,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z883,(R (R Z4716 u62 62) u126 126),(R Z7842 u64 64),Z883⟩,⟨(R u87 Z1616 87),(R Z5342 u84 84),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2326 109),Z6334,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7160,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R Z7201 u64 64),(R u65 Z21 65)⟩,⟨Z991,(R (R Z4759 u72 72) u78 78),Z991,Z991⟩,⟨(R Z1673 u94 94),(R (R (R Z5371 u62 62) u84 84) u126 126),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6418,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3656,(R Z7351 u16 16),(R u65 Z221 65)⟩,⟨(R u87 Z1196 87),(R Z4897 u72 72),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u45 Z1899 45),(R (R Z5678 u62 62) u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2588 49),(R Z6730 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z483,Z3880,(R Z7452 u64 64),Z483⟩,⟨Z1348,(R (R Z5080 u78 78) u84 84),Z1348,Z1348⟩,⟨Z2064,(R (R Z5826 u62 62) u126 126),Z2064,Z2064⟩,⟨(R u87 Z2832 87),(R Z6885 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u45 Z631 45),Z4426,Z7667,(R u45 Z631 45)⟩,⟨(R Z1514 u94 94),(R (R (R Z5206 u62 62) u84 84) u126 126),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2238 107),Z6154,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3042 107),Z6979,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3451,(R Z7286 u64 64),(R u1 Z42 1)⟩,⟨Z1007,(R (R Z4791 u72 72) u84 84),Z1007,Z1007⟩,⟨Z1769,(R Z5392 u84 84),Z1769,Z1769⟩,⟨Z2483,Z6468,Z2483,Z2483⟩⟩,⟨⟨Z269,Z3708,(R Z7379 u16 16),Z269⟩,⟨(R u87 Z1236 87),(R (R Z4935 u62 62) u126 126),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z1973,(R (R Z5715 u62 62) u126 126),Z1973,Z1973⟩,⟨Z2651,(R Z6777 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z512,(R (R (R Z4041 u62 62) u72 72) u126 126),(R Z7487 u64 64),Z512⟩,⟨Z1385,(R Z5127 u78 78),Z1385,Z1385⟩,⟨Z2089,(R (R Z5862 u62 62) u126 126),Z2089,Z2089⟩,⟨(R Z2866 u64 64),(R Z6917 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z750,(R (R Z4546 u62 62) u126 126),(R Z7687 u64 64),Z750⟩,⟨Z1573,Z5262,Z1573,Z1573⟩,⟨(R u107 Z2270 107),(R Z6246 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3145 109),Z7023,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3503,(R Z7308 u16 16),(R u1 Z91 1)⟩,⟨(R u30 (R u22 Z1103 22) 30),(R Z4849 u72 72),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨(R u107 Z1815 107),Z5593,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2514 113),(R Z6568 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3764,Z7398,(R u87 Z346 87)⟩,⟨Z1296,(R (R Z4989 u62 62) u126 126),Z1296,Z1296⟩,⟨Z1993,Z5755,Z1993,Z1993⟩,⟨(R u113 Z2718 113),Z6802,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z565,(R Z4138 u78 78),(R Z7563 u64 64),Z565⟩,⟨Z1421,(R Z5149 u78 78),Z1421,Z1421⟩,⟨Z2177,Z6006,Z2177,Z2177⟩,⟨Z2884,Z6936,Z2884,Z2884⟩⟩,⟨⟨(R Z826 u78 78),Z4636,Z7797,(R Z826 u78 78)⟩,⟨Z1604,(R (R Z5296 u62 62) u126 126),Z1604,Z1604⟩,⟨(R u45 Z2312 45),(R (R Z6289 u16 16) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3248,(R Z7065 u16 16),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z160,Z3613,(R (R Z7331 u16 16) u64 64),Z160⟩,⟨(R u87 Z1178 87),(R Z4869 u72 72),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1863,(R (R Z5648 u62 62) u126 126),Z1863,Z1863⟩,⟨(R u49 Z2531 49),Z6690,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3831,(R Z7422 u64 64),(R Z379 u16 16)⟩,⟨Z1317,Z5042,Z1317,Z1317⟩,⟨Z2048,Z5789,Z2048,Z2048⟩,⟨Z2795,Z6842,Z2795,Z2795⟩⟩,⟨⟨Z605,(R Z4188 u78 78),Z7608,Z605⟩,⟨(R Z1462 u124 124),(R Z5177 u78 78),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u43 Z2221 43),Z6072,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u60 Z2960 60),Z6961,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R Z4733 u72 72) u78 78),(R Z7848 u64 64),(R (R Z930 u84 84) u86 86)⟩,⟨Z1625,(R Z5347 u84 84),Z1625,Z1625⟩,⟨(R u45 Z2330 45),(R Z6348 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3318,(R Z7174 u16 16),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,Z7233,(R u65 Z25 65)⟩,⟨Z995,(R (R (R (R Z4766 u62 62) u72 72) u78 78) u126 126),Z995,Z995⟩,⟨(R Z1677 u94 94),(R Z5375 u84 84),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R Z2457 u16 16),Z6428,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z231 65),Z3675,(R Z7357 u16 16),(R u65 Z231 65)⟩,⟨(R u87 Z1200 87),(R (R Z4905 u78 78) u84 84),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 Z1925 109),Z5692,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2604 113),Z6745,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z489,Z3884,Z7468,Z489⟩,⟨(R Z1355 u94 94),(R (R Z5084 u78 78) u84 84),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2068,(R (R Z5837 u62 62) u126 126),Z2068,Z2068⟩,⟨Z2841,Z6891,Z2841,Z2841⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4462 u62 62) u126 126),Z7673,(R u109 Z660 109)⟩,⟨Z1518,Z5242,Z1518,Z1518⟩,⟨Z2242,(R Z6170 u16 16),Z2242,Z2242⟩,⟨(R u60 Z3061 60),Z6994,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,(R Z7294 u16 16),(R u65 Z62 65)⟩,⟨(R Z1068 u23 23),(R (R Z4795 u72 72) u84 84),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1774,(R Z5398 u84 84),Z1774,Z1774⟩,⟨(R u49 Z2490 49),Z6476,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z3719,(R Z7385 u16 16),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1275,(R Z4941 u84 84),Z1275,Z1275⟩,⟨Z1981,Z5733,Z1981,Z1981⟩,⟨(R (R Z2676 u84 84) u124 124),Z6781,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u43 Z530 43),Z4072,Z7505,(R u43 Z530 43)⟩,⟨Z1394,(R Z5132 u78 78),Z1394,Z1394⟩,⟨(R Z2098 u72 72),Z5956,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2870,(R Z6922 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z758,(R (R Z4581 u62 62) u126 126),(R Z7726 u64 64),Z758⟩,⟨Z1579,Z5267,Z1579,Z1579⟩,⟨(R u107 Z2277 107),(R Z6264 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3153 u126 126),(R Z7030 u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3521,(R Z7316 u16 16),(R u65 Z117 65)⟩,⟨(R u22 Z1107 22),(R Z4854 u72 72),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u107 Z1828 107),(R (R Z5606 u62 62) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2518 113),Z6616,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z357,Z3773,Z7405,Z357⟩,⟨Z1305,Z5001,Z1305,Z1305⟩,⟨Z2006,Z5763,Z2006,Z2006⟩,⟨(R u113 Z2726 113),Z6812,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4146 u78 78),Z7570,(R Z587 u16 16)⟩,⟨Z1427,(R Z5157 u78 78),Z1427,Z1427⟩,⟨Z2200,(R Z6028 u64 64),Z2200,Z2200⟩,⟨Z2888,Z6942,Z2888,Z2888⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4676,(R Z7826 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1608,Z5303,Z1608,Z1608⟩,⟨(R u109 Z2316 109),Z6300,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3262,(R Z7081 u64 64),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z164,Z3618,(R Z7337 u16 16),Z164⟩,⟨(R u87 Z1182 87),(R (R (R Z4874 u62 62) u72 72) u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1879,Z5658,Z1879,Z1879⟩,⟨(R u113 Z2551 113),(R Z6708 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3848,Z7428,(R u65 Z446 65)⟩,⟨Z1321,(R (R Z5049 u62 62) u126 126),Z1321,Z1321⟩,⟨Z2052,(R (R Z5794 u62 62) u126 126),Z2052,Z2052⟩,⟨Z2815,Z6857,Z2815,Z2815⟩⟩,⟨⟨Z609,(R Z4272 u84 84),Z7623,Z609⟩,⟨Z1466,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1466,Z1466⟩,⟨(R u43 Z2225 43),Z6086,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2992,Z6966,Z2992,Z2992⟩⟩,⟨⟨(R Z934 u86 86),(R Z4743 u72 72),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5352 u84 84),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2336 45),Z6356,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3324,(R Z7178 u16 16),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3417,Z7246,(R u65 Z30 65)⟩,⟨Z999,(R Z4773 u72 72),Z999,Z999⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5380 u62 62) u84 84) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2475,Z6438,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z239 65),Z3682,(R (R Z7361 u16 16) u64 64),(R u65 Z239 65)⟩,⟨(R u22 Z1214 22),(R Z4911 u78 78),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z1943,(R (R Z5700 u62 62) u126 126),Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R Z6765 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z501,(R (R Z3986 u72 72) u84 84),Z7475,Z501⟩,⟨(R Z1359 u94 94),(R Z5116 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2076,Z5842,Z2076,Z2076⟩,⟨Z2847,Z6898,Z2847,Z2847⟩⟩,⟨⟨(R u30 Z688 30),Z4496,Z7678,(R u30 Z688 30)⟩,⟨(R u30 (R u22 Z1524 22) 30),Z5251,(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨(R u43 Z2246 43),Z6226,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6998,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,(R Z7299 u16 16),(R u65 Z66 65)⟩,⟨(R Z1093 u86 86),(R (R (R Z4836 u62 62) u72 72) u126 126),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1779,(R (R (R Z5406 u62 62) u84 84) u126 126),Z1779,Z1779⟩,⟨(R u113 Z2506 113),(R Z6490 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z302,Z3739,(R Z7389 u16 16),Z302⟩,⟨Z1281,(R Z4947 u84 84),Z1281,Z1281⟩,⟨Z1985,(R (R Z5741 u62 62) u126 126),Z1985,Z1985⟩,⟨(R (R Z2680 u84 84) u124 124),Z6788,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u107 Z547 107),Z4100,Z7509,(R u107 Z547 107)⟩,⟨Z1410,(R Z5139 u78 78),Z1410,Z1410⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5976,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2876,(R Z6927 u16 16),Z2876,Z2876⟩⟩,⟨⟨Z775,Z4586,Z7750,Z775⟩,⟨Z1588,Z5273,Z1588,Z1588⟩,⟨(R u45 Z2301 45),(R Z6274 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3234 u64 64),(R Z7035 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3555,(R Z7321 u16 16),(R u65 Z127 65)⟩,⟨(R u22 Z1111 22),(R Z4859 u72 72),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1849,(R (R Z5623 u62 62) u126 126),Z1849,Z1849⟩,⟨Z2522,Z6638,Z2522,Z2522⟩⟩,⟨⟨Z365,Z3799,(R Z7410 u64 64),Z365⟩,⟨Z1309,(R (R Z5019 u62 62) u126 126),Z1309,Z1309⟩,⟨Z2021,(R (R Z5772 u62 62) u126 126),Z2021,Z2021⟩,⟨Z2763,Z6819,Z2763,Z2763⟩⟩,⟨⟨Z592,(R Z4160 u78 78),Z7574,Z592⟩,⟨(R u60 Z1431 60),(R Z5164 u78 78),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2204,Z6042,Z2204,Z2204⟩,⟨(R u49 Z2902 49),Z6946,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4696,(R Z7836 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1612 87),Z5309,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2322 109),Z6320,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3300,Z7114,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3633,(R Z7341 u16 16),(R (R Z188 u72 72) u84 84)⟩,⟨(R u87 Z1186 87),(R Z4879 u72 72),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1885,Z5663,Z1885,Z1885⟩,⟨(R u113 Z2555 113),Z6716,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z460,Z3860,Z7432,Z460⟩,⟨Z1327,(R Z5060 u78 78),Z1327,Z1327⟩,⟨Z2056,(R (R Z5805 u62 62) u126 126),Z2056,Z2056⟩,⟨Z2819,Z6870,Z2819,Z2819⟩⟩,⟨⟨Z613,(R Z4294 u84 84),(R Z7632 u64 64),Z613⟩,⟨(R u30 Z1473 30),(R Z5195 u84 84),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u107 Z2229 107),(R Z6108 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2996 u124 124),(R Z6970 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z959 u23 23),(R (R (R Z4749 u62 62) u72 72) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1659,(R Z5357 u84 84),Z1659,Z1659⟩,⟨(R u109 Z2360 109),Z6386,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3328,(R Z7185 u16 16),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3357,Z7191,(R u1 Z18 1)⟩,⟨(R u87 Z981 87),(R (R Z4756 u72 72) u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1670,(R Z5363 u84 84),Z1670,Z1670⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6406,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z194,Z3652,(R Z7348 u16 16),Z194⟩,⟨(R u87 Z1193 87),(R (R (R Z4892 u62 62) u72 72) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1890,Z5668,Z1890,Z1890⟩,⟨(R u49 Z2576 49),Z6725,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z475,Z3866,Z7448,Z475⟩,⟨Z1342,(R (R Z5077 u78 78) u84 84),Z1342,Z1342⟩,⟨Z2061,Z5818,Z2061,Z2061⟩,⟨(R u87 Z2828 87),(R Z6877 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z618,(R (R (R Z4307 u62 62) u84 84) u126 126),Z7649,Z618⟩,⟨Z1509,(R Z5202 u84 84),Z1509,Z1509⟩,⟨(R u107 Z2235 107),Z6132,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3018 43),Z6976,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3436,(R Z7277 u64 64),(R u1 Z38 1)⟩,⟨Z1004,(R (R Z4788 u72 72) u84 84),Z1004,Z1004⟩,⟨Z1755,(R Z5386 u84 84),Z1755,Z1755⟩,⟨Z2480,Z6456,Z2480,Z2480⟩⟩,⟨⟨Z262,Z3691,(R Z7375 u16 16),Z262⟩,⟨Z1219,Z4924,Z1219,Z1219⟩,⟨Z1965,Z5711,Z1965,Z1965⟩,⟨(R u60 Z2646 60),(R Z6774 u16 16),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z509,(R Z4016 u72 72),Z7483,Z509⟩,⟨Z1371,(R Z5123 u78 78),Z1371,Z1371⟩,⟨Z2083,(R (R Z5852 u62 62) u126 126),Z2083,Z2083⟩,⟨Z2859,Z6905,Z2859,Z2859⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4508 u62 62) u126 126),Z7683,(R Z747 u16 16)⟩,⟨(R u30 (R u22 Z1533 22) 30),Z5257,(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,⟨(R u43 Z2251 43),(R Z6240 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3119 45),Z7018,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3496,(R Z7304 u16 16),(R u65 Z71 65)⟩,⟨(R u30 (R u22 Z1100 22) 30),(R Z4845 u72 72),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨(R u43 Z1789 43),(R (R (R Z5417 u62 62) u84 84) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2511 113),Z6554,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3761,(R (R Z7394 u16 16) u64 64),(R u87 Z342 87)⟩,⟨Z1290,Z4981,Z1290,Z1290⟩,⟨Z1990,Z5749,Z1990,Z1990⟩,⟨(R u113 Z2712 113),Z6796,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4116 u62 62) u126 126),Z7552,(R u107 Z557 107)⟩,⟨Z1418,(R Z5144 u78 78),Z1418,Z1418⟩,⟨Z2155,Z5992,Z2155,Z2155⟩,⟨Z2881,Z6932,Z2881,Z2881⟩⟩,⟨⟨Z822,(R (R Z4616 u62 62) u126 126),(R Z7762 u64 64),Z822⟩,⟨Z1601,(R (R Z5283 u62 62) u126 126),Z1601,Z1601⟩,⟨(R u45 Z2309 45),(R Z6284 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3239,(R Z7062 u16 16),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z152,Z3578,(R Z7327 u16 16),Z152⟩,⟨(R u87 Z1175 87),(R (R (R Z4866 u62 62) u72 72) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1859,(R (R Z5641 u62 62) u126 126),Z1859,Z1859⟩,⟨(R u49 Z2528 49),Z6674,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3828,Z7418,(R Z375 u16 16)⟩,⟨(R u30 Z1314 30),(R (R Z5034 u62 62) u126 126),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2044,(R (R Z5781 u62 62) u126 126),Z2044,Z2044⟩,⟨(R (R Z2785 u86 86) u126 126),Z6826,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z602,(R (R (R Z4182 u62 62) u78 78) u126 126),Z7592,Z602⟩,⟨Z1445,(R Z5172 u78 78),Z1445,Z1445⟩,⟨(R u43 Z2214 43),Z6056,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2942,(R Z6958 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u22 Z894 22),(R (R Z4729 u62 62) u126 126),Z7843,(R u22 Z894 22)⟩,⟨Z1617,(R Z5343 u84 84),Z1617,Z1617⟩,⟨(R u109 Z2327 109),Z6336,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3314 u126 126),(R Z7162 u64 64),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,Z7215,(R u65 Z22 65)⟩,⟨Z992,(R (R Z4760 u72 72) u78 78),Z992,Z992⟩,⟨(R Z1674 u94 94),(R Z5372 u84 84),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6420,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3671,(R (R Z7352 u16 16) u64 64),(R u65 Z225 65)⟩,⟨(R u87 Z1197 87),(R (R (R Z4899 u62 62) u72 72) u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u45 Z1905 45),(R (R Z5685 u62 62) u126 126),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2591 49),(R Z6732 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z484,Z3881,Z7463,Z484⟩,⟨Z1349,(R (R Z5081 u78 78) u84 84),Z1349,Z1349⟩,⟨Z2065,Z5828,Z2065,Z2065⟩,⟨(R u87 Z2833 87),Z6886,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u45 Z634 45),Z4448,Z7668,(R u45 Z634 45)⟩,⟨(R Z1515 u94 94),(R Z5207 u84 84),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2239 107),Z6156,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3044 107),Z6980,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3452,(R Z7289 u64 64),(R u1 Z43 1)⟩,⟨Z1008,(R (R Z4792 u72 72) u84 84),Z1008,Z1008⟩,⟨Z1770,(R Z5393 u84 84),Z1770,Z1770⟩,⟨Z2484,Z6470,Z2484,Z2484⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3710,(R (R Z7382 u16 16) u64 64),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),Z4936,(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨Z1975,Z5716,Z1975,Z1975⟩,⟨Z2660,(R (R Z6778 u16 16) u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4044 u62 62) u72 72) u126 126),(R Z7488 u64 64),(R u43 Z519 43)⟩,⟨Z1387,(R Z5128 u78 78),Z1387,Z1387⟩,⟨Z2092,(R (R Z5864 u62 62) u126 126),Z2092,Z2092⟩,⟨Z2867,(R Z6918 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z752,(R (R Z4548 u62 62) u126 126),Z7695,Z752⟩,⟨Z1575,Z5263,Z1575,Z1575⟩,⟨(R u107 Z2272 107),(R Z6248 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3147 109),Z7024,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,(R Z7310 u16 16),(R u1 Z100 1)⟩,⟨(R u30 (R u22 Z1104 22) 30),(R Z4850 u72 72),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨(R u107 Z1818 107),Z5594,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2515 113),Z6608,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3765,Z7399,(R Z348 u72 72)⟩,⟨Z1301,Z4992,Z1301,Z1301⟩,⟨Z1994,Z5756,Z1994,Z1994⟩,⟨(R u113 Z2719 113),(R Z6805 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z567,(R Z4140 u78 78),(R Z7566 u64 64),Z567⟩,⟨(R u60 Z1422 60),(R Z5150 u78 78),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2178,Z6008,Z2178,Z2178⟩,⟨Z2885,Z6938,Z2885,Z2885⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4644 u62 62) u126 126),(R Z7807 u64 64),(R (R Z827 u72 72) u78 78)⟩,⟨Z1605,Z5297,Z1605,Z1605⟩,⟨(R u109 Z2313 109),(R (R Z6292 u16 16) u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3258,(R (R Z7067 u16 16) u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z161,Z3614,(R Z7333 u16 16),Z161⟩,⟨(R u87 Z1179 87),(R Z4870 u72 72),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1867,(R (R Z5652 u62 62) u126 126),Z1867,Z1867⟩,⟨(R u49 Z2532 49),Z6694,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3842,Z7424,(R u1 Z414 1)⟩,⟨(R u30 Z1318 30),Z5043,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2049,Z5790,Z2049,Z2049⟩,⟨Z2801,Z6843,Z2801,Z2801⟩⟩,⟨⟨Z606,(R (R Z4246 u62 62) u126 126),(R Z7617 u64 64),Z606⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5179 u78 78),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u43 Z2222 43),Z6074,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u60 Z2962 60),Z6963,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z4734 u72 72),(R Z7850 u64 64),(R (R Z931 u84 84) u86 86)⟩,⟨(R u30 Z1626 30),(R Z5348 u84 84),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 Z2331 45),Z6350,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3319,(R Z7175 u16 16),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3397,Z7234,(R u65 Z27 65)⟩,⟨Z996,(R (R Z4767 u72 72) u78 78),Z996,Z996⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5376 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6430,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3677,(R Z7358 u16 16),(R u65 Z232 65)⟩,⟨Z1201,(R Z4908 u78 78),Z1201,Z1201⟩,⟨(R u109 Z1930 109),(R (R Z5696 u62 62) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2605 113),Z6758,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z495,Z3885,Z7469,Z495⟩,⟨(R Z1356 u94 94),(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2069,Z5838,Z2069,Z2069⟩,⟨Z2843,Z6893,Z2843,Z2843⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4463 u62 62) u126 126),Z7674,(R u109 Z663 109)⟩,⟨(R u30 Z1520 30),(R (R Z5245 u62 62) u126 126),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u43 Z2243 43),Z6182,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u60 Z3067 60),Z6995,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3462,(R Z7295 u16 16),(R u65 Z63 65)⟩,⟨(R u87 Z1082 87),(R (R (R (R Z4797 u62 62) u72 72) u84 84) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1775,(R Z5399 u84 84),Z1775,Z1775⟩,⟨(R u49 Z2495 49),Z6478,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3722,(R Z7386 u16 16),(R (R Z298 u78 78) u86 86)⟩,⟨Z1276,(R Z4942 u84 84),Z1276,Z1276⟩,⟨Z1982,Z5734,Z1982,Z1982⟩,⟨(R Z2677 u84 84),Z6783,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u43 Z531 43),Z4076,Z7506,(R u43 Z531 43)⟩,⟨Z1407,(R Z5133 u78 78),Z1407,Z1407⟩,⟨(R Z2099 u72 72),(R Z5966 u16 16),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2871,(R Z6924 u16 16),Z2871,Z2871⟩⟩,⟨⟨Z772,(R (R Z4582 u62 62) u126 126),(R Z7729 u64 64),Z772⟩,⟨Z1582,Z5268,Z1582,Z1582⟩,⟨(R u45 Z2298 45),(R Z6266 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3211,Z7031,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3522,(R Z7317 u16 16),(R u65 Z118 65)⟩,⟨(R u22 Z1108 22),(R Z4855 u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1833,Z5611,Z1833,Z1833⟩,⟨(R u113 Z2519 113),Z6620,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z359,Z3774,Z7406,Z359⟩,⟨Z1306,Z5002,Z1306,Z1306⟩,⟨Z2017,(R (R Z5766 u62 62) u126 126),Z2017,Z2017⟩,⟨Z2731,Z6813,Z2731,Z2731⟩⟩,⟨⟨(R Z588 u16 16),(R Z4148 u78 78),Z7571,(R Z588 u16 16)⟩,⟨(R u60 Z1428 60),(R Z5159 u78 78),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2201,Z6032,Z2201,Z2201⟩,⟨Z2889,Z6943,Z2889,Z2889⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4680,(R Z7829 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1609 87),(R (R Z5305 u62 62) u126 126),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2317 109),Z6302,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3263,(R Z7106 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z165,Z3619,(R Z7338 u16 16),Z165⟩,⟨(R u87 Z1183 87),(R Z4875 u72 72),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1880,Z5659,Z1880,Z1880⟩,⟨(R u113 Z2552 113),(R Z6710 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3854,Z7429,(R u65 Z449 65)⟩,⟨(R u30 Z1324 30),(R (R Z5052 u62 62) u126 126),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2053,Z5797,Z2053,Z2053⟩,⟨Z2816,Z6863,Z2816,Z2816⟩⟩,⟨⟨Z610,(R Z4278 u84 84),(R Z7626 u64 64),Z610⟩,⟨(R u30 Z1467 30),(R (R (R Z5188 u62 62) u78 78) u126 126),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2226 107),Z6094,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2993 u124 124) u126 126),Z6967,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z936,(R Z4745 u72 72),Z936,Z936⟩,⟨Z1656,(R Z5353 u84 84),Z1656,Z1656⟩,⟨(R u45 Z2338 45),Z6364,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3325,(R Z7182 u16 16),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3418,(R Z7247 u64 64),(R u65 Z32 65)⟩,⟨Z1000,(R (R (R Z4782 u62 62) u72 72) u126 126),Z1000,Z1000⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5381 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2476,Z6440,Z2476,Z2476⟩⟩,⟨⟨Z244,Z3683,(R Z7371 u16 16),Z244⟩,⟨(R u22 Z1215 22),(R Z4912 u78 78),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z1955,Z5701,Z1955,Z1955⟩,⟨(R u113 Z2617 113),(R Z6766 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z505,(R (R Z3988 u72 72) u84 84),Z7476,Z505⟩,⟨Z1360,(R Z5117 u78 78),Z1360,Z1360⟩,⟨Z2077,Z5843,Z2077,Z2077⟩,⟨Z2850,(R Z6900 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R Z693 u16 16),Z4500,Z7679,(R Z693 u16 16)⟩,⟨(R u30 Z1525 30),Z5252,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u43 Z2247 43),(R Z6230 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7000 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,(R Z7300 u16 16),(R u65 Z67 65)⟩,⟨(R u22 Z1096 22),(R Z4838 u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1780,(R Z5407 u84 84),Z1780,Z1780⟩,⟨(R u113 Z2507 113),(R Z6492 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z305,Z3756,(R Z7390 u16 16),Z305⟩,⟨Z1283,(R (R (R Z4950 u62 62) u84 84) u126 126),Z1283,Z1283⟩,⟨Z1986,Z5743,Z1986,Z1986⟩,⟨Z2681,Z6789,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z548 107),Z4104,(R Z7511 u64 64),(R u107 Z548 107)⟩,⟨Z1411,(R Z5140 u78 78),Z1411,Z1411⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5978,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2877,(R Z6928 u16 16),Z2877,Z2877⟩⟩,⟨⟨Z776,Z4592,(R Z7753 u64 64),Z776⟩,⟨Z1591,(R (R Z5275 u62 62) u126 126),Z1591,Z1591⟩,⟨(R u45 Z2305 45),(R Z6276 u16 16),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3235 u64 64),(R Z7036 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3557,(R Z7322 u16 16),(R u65 Z128 65)⟩,⟨(R u30 (R u22 Z1112 22) 30),(R Z4860 u72 72),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z1850,(R (R Z5630 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u49 Z2523 49),(R Z6650 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z366,Z3800,Z7411,Z366⟩,⟨Z1310,Z5023,Z1310,Z1310⟩,⟨Z2022,Z5773,Z2022,Z2022⟩,⟨Z2772,Z6822,Z2772,Z2772⟩⟩,⟨⟨Z593,(R Z4166 u78 78),Z7575,Z593⟩,⟨(R u60 Z1432 60),(R Z5165 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2205,Z6044,Z2205,Z2205⟩,⟨(R u113 Z2921 113),Z6947,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4704 u62 62) u126 126),Z7837,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1613 87),(R (R Z5312 u62 62) u126 126),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2323 109),Z6324,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3310,Z7131,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3635,(R (R Z7342 u16 16) u64 64),(R Z189 u72 72)⟩,⟨(R u87 Z1187 87),(R (R (R Z4881 u62 62) u72 72) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1886,Z5664,Z1886,Z1886⟩,⟨(R u113 Z2556 113),Z6717,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z466,Z3861,(R Z7433 u64 64),Z466⟩,⟨Z1335,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1335,Z1335⟩,⟨Z2057,Z5807,Z2057,Z2057⟩,⟨(R u87 Z2820 87),Z6871,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z614,(R Z4296 u84 84),Z7644,Z614⟩,⟨Z1503,(R Z5197 u84 84),Z1503,Z1503⟩,⟨(R u107 Z2230 107),Z6112,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2998 u124 124) u126 126),Z6971,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z960,(R Z4750 u72 72),Z960,Z960⟩,⟨Z1660,(R Z5358 u84 84),Z1660,Z1660⟩,⟨(R (R Z2381 u78 78) u126 126),Z6392,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3337,(R Z7186 u16 16),Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37689 ok37689)
