import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s26726 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 203051) (lf 3589) (lf 3589)) (node (lf 47536805) (lf 45150252) (lf 47536805) (lf 47536805)) (node (lf 8471211551) (lf 6625951826855956) (lf 8471211551) (lf 8471211551)) (lf 124611)) (node (node (lf 9293625259201030) (lf 199021) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 31855040165) (lf 27699223616) (lf 31855040165) (lf 31855040165)) (node (lf 60661447) (lf 8597928093448228) (lf 60661447) (lf 60661447)) (lf 16806894187)) (node (node (lf 23529856647) (lf 99960) (lf 23529856647) (lf 23529856647)) (node (lf 5516420955310408722) (lf 16246165788732) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 10622897679) (lf 6697973865543730) (lf 10622897679) (lf 10622897679)) (lf 32409246441)) (node (node (lf 41759383) (lf 13215362726940) (lf 41759383) (lf 41759383)) (node (lf 92825) (lf 5992632050796556) (lf 92825) (lf 92825)) (lf 108231) (lf 34291441343))) (node (node (node (lf 75399) (lf 213303) (lf 75399) (lf 75399)) (node (lf 43862665) (lf 45676590) (lf 43862665) (lf 43862665)) (node (lf 25684700847) (lf 13076581081108) (lf 25684700847) (lf 25684700847)) (lf 64344805)) (node (node (lf 11279883) (lf 214393) (lf 11279883) (lf 11279883)) (node (lf 6589011471) (lf 34144844876) (lf 6589011471) (lf 6589011471)) (node (lf 31327621829) (lf 6909078489036838) (lf 31327621829) (lf 31327621829)) (lf 16524545476780)) (node (node (lf 12853775) (lf 6345026066995216) (lf 12853775) (lf 12853775)) (node (lf 15719492133) (lf 6624850704607240) (lf 15719492133) (lf 15719492133)) (node (lf 10892384841) (lf 8317830725410876) (lf 10892384841) (lf 10892384841)) (lf 64874163)) (node (node (lf 8141339) (lf 47737884) (lf 8141339) (lf 8141339)) (node (lf 33738816187) (lf 6907838048785420) (lf 33738816187) (lf 33738816187)) (lf 48733) (lf 31777345))) (node (node (node (lf 9710085) (lf 209221) (lf 9710085) (lf 9710085)) (node (lf 23533541003) (lf 28501387316) (lf 23533541003) (lf 23533541003)) (node (lf 17071665) (lf 5992772710976548) (lf 17071665) (lf 17071665)) (lf 61197991)) (node (node (lf 10346576397) (lf 83484) (lf 10346576397) (lf 10346576397)) (node (lf 23533014671) (lf 18275393544) (lf 23533014671) (lf 23533014671)) (node (lf 54367883) (lf 6697285597029418) (lf 54367883) (lf 54367883)) (lf 32409245359)) (node (node (lf 14313150027912) (lf 28491950096) (lf 14313150027912) (lf 14313150027912)) (node (lf 49638037) (lf 8315212405953544) (lf 49638037) (lf 49638037)) (lf 14390073069712) (lf 16868812368052)) (node (node (lf 21381328527) (lf 17486992433180) (lf 21381328527) (lf 21381328527)) (node (lf 8740173341) (lf 8316449893414924) (lf 8740173341) (lf 8740173341)) (lf 24422941) (lf 203021))) (node (node (node (lf 10228231) (lf 218455) (lf 10228231) (lf 10228231)) (node (lf 14641550885) (lf 47773750) (lf 14641550885) (lf 14641550885)) (node (lf 5840188786643076100) (lf 13078728564772) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 120427)) (node (node (lf 14041896524420) (lf 47269428) (lf 14041896524420) (lf 14041896524420)) (node (lf 8737021457) (lf 15347303339044) (lf 8737021457) (lf 8737021457)) (node (lf 28105345677) (lf 16241715602480) (lf 28105345677) (lf 28105345677)) (lf 15195757137)) (node (node (lf 11416121877) (lf 24199063576) (lf 11416121877) (lf 11416121877)) (node (lf 48064167) (lf 7331836686534664) (lf 48064167) (lf 48064167)) (lf 32941386437) (lf 33355323)) (node (node (lf 17054225) (lf 6345167264046124) (lf 17054225) (lf 17054225)) (node (lf 25953662645) (lf 8314938333350926) (lf 25953662645) (lf 25953662645)) (lf 54887) (lf 220447)))) (node (node (node (node (lf 5639) (lf 203057) (lf 5639) (lf 5639)) (node (lf 60115589) (lf 7471479764576302) (lf 60115589) (lf 60115589)) (node (lf 17062194735) (lf 11427309964308) (lf 17062194735) (lf 17062194735)) (lf 117349)) (node (node (lf 27017941639) (lf 197999) (lf 27017941639) (lf 27017941639)) (node (lf 25412586125) (lf 32262643776) (lf 25412586125) (lf 25412586125)) (node (lf 14112034373) (lf 8600951750447140) (lf 14112034373) (lf 14112034373)) (lf 16805829165)) (node (node (lf 7259957204161670) (lf 66668158) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8527424343074466) (lf 16792815713852) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 6020685853485730830) (lf 6909217538604082) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 32408983784)) (node (node (lf 41758343) (lf 12392604915740) (lf 41758343) (lf 41758343)) (node (lf 8471737907) (lf 6696319497816076) (lf 8471737907) (lf 8471737907)) (lf 126663) (lf 17557083503806))) (node (node (node (lf 83595) (lf 212283) (lf 83595) (lf 83595)) (node (lf 61165193) (lf 25011713076) (lf 61165193) (lf 61165193)) (node (lf 34275686063) (lf 6697282644239380) (lf 34275686063) (lf 34275686063)) (lf 62245573)) (node (node (lf 53287563) (lf 201607) (lf 53287563) (lf 53287563)) (node (lf 14911036967) (lf 32267886676) (lf 14911036967) (lf 14911036967)) (node (lf 7614145052117128) (lf 8386822127777830) (lf 7614145052117128) (lf 7614145052117128)) (lf 16524543891628)) (node (node (lf 10876099081) (lf 6556682056919056) (lf 10876099081) (lf 10876099081)) (node (lf 10844765189326868) (lf 6625950216243208) (lf 10844765189326868) (lf 10844765189326868)) (node (lf 10891858449) (lf 8390123615475772) (lf 10891858449) (lf 10891858449)) (lf 16807945781)) (node (node (lf 41760395) (lf 50364444) (lf 41760395) (lf 41760395)) (node (lf 25416259227) (lf 12250870472716) (lf 25416259227) (lf 25416259227)) (lf 38427) (lf 201607))) (node (node (node (lf 39129733) (lf 215375) (lf 39129733) (lf 39129733)) (node (lf 6556273527833738) (lf 34138553396) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 33329) (lf 8314941286140964) (lf 33329) (lf 33329)) (lf 64868007)) (node (node (lf 4830535840238408708) (lf 14041878648867) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 32123999887) (lf 15352396292104) (lf 32123999887) (lf 32123999887)) (node (lf 14651005509) (lf 7331291494119466) (lf 14651005509) (lf 14651005509)) (lf 34288819887)) (node (node (lf 27955370120) (lf 37812240) (lf 27955370120) (lf 27955370120)) (node (lf 64318101) (lf 16236078456840) (lf 64318101) (lf 64318101)) (lf 43603) (lf 33354359)) (node (node (lf 15281266963606) (lf 23395327006) (lf 15281266963606) (lf 15281266963606)) (node (lf 16793237045) (lf 8316999649232908) (lf 16793237045) (lf 16793237045)) (lf 58043085) (lf 202005))) (node (node (node (lf 37556871) (lf 207763) (lf 37556871) (lf 37556871)) (node (lf 8200149541) (lf 25818595386) (lf 8200149541) (lf 8200149541)) (node (lf 28641168005) (lf 16239836553252) (lf 28641168005) (lf 28641168005)) (lf 28087851)) (node (node (lf 10615537167) (lf 51211318) (lf 10615537167) (lf 10615537167)) (node (lf 10703754299202604) (lf 16247770109988) (lf 10703754299202604) (lf 10703754299202604)) (node (lf 31867640517) (lf 14318905096240) (lf 31867640517) (lf 31867640517)) (lf 15195755057)) (node (node (lf 4974933053048890372) (lf 12527377345560) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 48058007) (lf 8599298724896776) (lf 48058007) (lf 48058007)) (lf 8600134121530564) (lf 65922747)) (node (node (lf 20003) (lf 6556685815015468) (lf 20003) (lf 20003)) (node (lf 13219555535020) (lf 6909075267811342) (lf 13219555535020) (lf 13219555535020)) (lf 6381115388755739682) (lf 202021)))) (node (node (node (node (lf 34315) (lf 199987) (lf 34315) (lf 34315)) (node (lf 10351222040579618) (lf 12530331184174) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 25954186927) (lf 8596414117465108) (lf 25954186927) (lf 25954186927)) (lf 27576869)) (node (node (lf 52761221) (lf 209263) (lf 52761221) (lf 52761221)) (node (lf 12942525941900) (lf 16518476783680) (lf 12942525941900) (lf 12942525941900)) (node (lf 10890807817) (lf 8315216432485414) (lf 10890807817) (lf 10890807817)) (lf 6561611424266754092)) (node (node (lf 74257) (lf 13213483677712) (lf 74257) (lf 74257)) (node (lf 92725) (lf 6624300948789256) (lf 92725) (lf 92725)) (node (lf 32132404879) (lf 6909218880781372) (lf 32132404879) (lf 32132404879)) (lf 32408457424)) (node (node (lf 78361) (lf 12392873352220) (lf 78361) (lf 78361)) (node (lf 16524801579) (lf 5992769489751052) (lf 16524801579) (lf 16524801579)) (lf 31765077) (lf 33356401))) (node (node (node (lf 6836920372497540) (lf 197951) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 119433) (lf 7472305203609652) (lf 119433) (lf 119433)) (node (lf 34275679903) (lf 8175713477752852) (lf 34275679903) (lf 34275679903)) (lf 60132005)) (node (node (lf 44906123) (lf 211867) (lf 44906123) (lf 44906123)) (node (lf 8468059687) (lf 62976112) (lf 8468059687) (lf 8468059687)) (node (lf 8177645701662856) (lf 12942094393386) (lf 8177645701662856) (lf 8177645701662856)) (lf 17074789935)) (node (node (lf 21242377) (lf 12388865697808) (lf 21242377) (lf 21242377)) (node (lf 47539861) (lf 11425699351560) (lf 47539861) (lf 47539861)) (node (lf 32401366729) (lf 8601373194116200) (lf 32401366729) (lf 32401366729)) (lf 16808995381)) (node (node (lf 12803069781130) (lf 54041628) (lf 12803069781130) (lf 12803069781130)) (node (lf 33738815147) (lf 15961736372236) (lf 33738815147) (lf 33738815147)) (lf 128733) (lf 220075))) (node (node (node (lf 43326085) (lf 211285) (lf 43326085) (lf 43326085)) (node (lf 8245948290253962) (lf 25817546806) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 36419) (lf 6626366291203108) (lf 36419) (lf 36419)) (lf 12674635349150820)) (node (node (lf 27552717445) (lf 51206188) (lf 27552717445) (lf 27552717445)) (node (lf 32128196239) (lf 14525079779342) (lf 32128196239) (lf 32128196239)) (node (lf 5984022775292528652) (lf 8597928898754602) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 34288279215)) (node (node (lf 39660179) (lf 20432566296) (lf 39660179) (lf 39660179)) (node (lf 93751) (lf 6697968228399112) (lf 93751) (lf 93751)) (lf 108179) (lf 64874167)) (node (node (lf 8141337) (lf 24469072926) (lf 8141337) (lf 8141337)) (node (lf 16794286645) (lf 6624851509913614) (lf 16794286645) (lf 16794286645)) (lf 48671) (lf 218393))) (node (node (node (lf 52240007) (lf 202083) (lf 52240007) (lf 52240007)) (node (lf 14645748269) (lf 32261070906) (lf 14645748269) (lf 14645748269)) (node (lf 8036082504795268) (lf 8315765919867940) (lf 8036082504795268) (lf 8036082504795268)) (lf 62248619)) (node (node (lf 27821153931) (lf 50415168) (lf 27821153931) (lf 27821153931)) (node (lf 91699) (lf 16247771682858) (lf 91699) (lf 91699)) (node (lf 8318658068976836) (lf 16792815695920) (lf 8318658068976836) (lf 8318658068976836)) (lf 15195230801)) (node (node (lf 12389946041476) (lf 28494047256) (lf 12389946041476) (lf 12389946041476)) (node (lf 50687669) (lf 6272595201104908) (lf 50687669) (lf 50687669)) (lf 8600133718083732) (lf 32827965)) (node (node (lf 85667) (lf 8456641921968172) (lf 85667) (lf 85667)) (node (lf 25819441324) (lf 8386818906552334) (lf 25819441324) (lf 25819441324)) (lf 117443) (lf 197927)))) (node (node (node (node (lf 75397) (lf 214325) (lf 75397) (lf 75397)) (node (lf 48062119) (lf 8457466824130606) (lf 48062119) (lf 48062119)) (node (lf 34276212407) (lf 8315214016566292) (lf 34276212407) (lf 34276212407)) (lf 30722629)) (node (node (lf 7047339141565572) (lf 205173) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 16243074877580) (lf 52490312) (lf 16243074877580) (lf 16243074877580)) (node (lf 5911824443228325896) (lf 6626916315456550) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 32408718029)) (node (node (lf 10876100109) (lf 6132957760207888) (lf 10876100109) (lf 10876100109)) (node (lf 7126927893) (lf 6624438387743752) (lf 7126927893) (lf 7126927893)) (node (lf 8389164252632206) (lf 8176268602279996) (lf 8389164252632206) (lf 8389164252632206)) (lf 64875251)) (node (node (lf 40184457) (lf 13218315528220) (lf 40184457) (lf 40184457)) (node (lf 5660817893911712794) (lf 11701114131468) (lf 5660817893911712794) (lf 5660817893911712794)) (lf 31765017) (lf 33350209))) (node (node (node (lf 18092549) (lf 198981) (lf 18092549) (lf 18092549)) (node (lf 5370334616419582986) (lf 13218331263028) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8950050334530718) (lf 8316588406111252) (lf 8950050334530718) (lf 8950050334530718)) (lf 27577927)) (node (node (lf 6047408653) (lf 11839094937616) (lf 6047408653) (lf 6047408653)) (node (lf 14910510607) (lf 66649208) (lf 14910510607) (lf 14910510607)) (node (lf 54368971) (lf 15965762904106) (lf 54368971) (lf 54368971)) (lf 6597710796860988462)) (node (node (lf 28089589389) (lf 7190825392963600) (lf 28089589389) (lf 28089589389)) (node (lf 32932981427) (lf 11700577260552) (lf 32932981427) (lf 32932981427)) (lf 28105347729) (lf 6705727163172169780)) (node (node (lf 5119330265992800268) (lf 62971932) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 8809037429298330) (lf 6697968765270028) (lf 8809037429298330) (lf 8809037429298330)) (lf 104091) (lf 206089))) (node (node (node (lf 51726981) (lf 221525) (lf 51726981) (lf 51726981)) (node (lf 6588487181) (lf 27696602166) (lf 6588487181) (lf 6588487181)) (node (lf 100933) (lf 8315216164049956) (lf 100933) (lf 100933)) (lf 63296231)) (node (node (lf 14038137640068) (lf 12530341407790) (lf 14038137640068) (lf 14038137640068)) (node (lf 16380782793870) (lf 14313537183764) (lf 16380782793870) (lf 16380782793870)) (node (lf 31863445189) (lf 8319477576945706) (lf 31863445189) (lf 31863445189)) (lf 8953285932850350)) (node (node (lf 47003283) (lf 11840183621656) (lf 47003283) (lf 47003283)) (node (lf 10915272581735462) (lf 8316449356544008) (lf 10915272581735462) (lf 10915272581735462)) (lf 6128983214411523092) (lf 31779433)) (node (node (lf 17055257) (lf 32253730846) (lf 17055257) (lf 17055257)) (node (lf 16793229853) (lf 6625951021549582) (lf 16793229853) (lf 16793229853)) (lf 52837) (lf 210207))) (node (node (node (lf 70153) (lf 201065) (lf 70153) (lf 70153)) (node (lf 14641547789) (lf 26893914176) (lf 14641547789) (lf 14641547789)) (node (lf 20746823) (lf 7331290688813092) (lf 20746823) (lf 20746823)) (lf 65918635)) (node (node (lf 23529857679) (lf 54101582) (lf 23529857679) (lf 23529857679)) (node (lf 15450532403) (lf 31733897264) (lf 15450532403) (lf 15450532403)) (node (lf 8318657665534092) (lf 16248963387440) (lf 8318657665534092) (lf 8318657665534092)) (lf 15195218481)) (node (node (lf 14592728181380) (lf 39907352) (lf 14592728181380) (lf 14592728181380)) (node (lf 50687641) (lf 5991532539160588) (lf 50687641) (lf 50687641)) (lf 114393) (lf 130687)) (node (node (lf 10277415978025988) (lf 7190829151060012) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 8740697631) (lf 5851895635134484) (lf 8740697631) (lf 8740697631)) (lf 118467) (lf 207143))))) (node (node (node (node (node (lf 5637) (lf 208171) (lf 5637) (lf 5637)) (node (lf 45435525) (lf 45152300) (lf 45435525) (lf 45435525)) (node (lf 17062196791) (lf 6696320571557908) (lf 17062196791) (lf 17062196791)) (lf 124579)) (node (node (lf 9293625259201028) (lf 200045) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 25412589197) (lf 28504533056) (lf 25412589197) (lf 25412589197)) (node (lf 54365831) (lf 8316590553594916) (lf 54365831) (lf 54365831)) (lf 14657821229)) (node (node (lf 27829026447) (lf 63523) (lf 27829026447) (lf 27829026447)) (node (lf 32664021683) (lf 16243057802812) (lf 32664021683) (lf 32664021683)) (node (lf 6020685853485732934) (lf 8316454993688626) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 32409246417)) (node (node (lf 40185479) (lf 14039999593500) (lf 40185479) (lf 40185479)) (node (lf 98969) (lf 11288797267980) (lf 98969) (lf 98969)) (lf 126675) (lf 34290392767))) (node (node (node (lf 83591) (lf 214327) (lf 83591) (lf 83591)) (node (lf 61165221) (lf 34136980526) (lf 61165221) (lf 61165221)) (node (lf 25684700831) (lf 16237689069588) (lf 25684700831) (lf 25684700831)) (lf 61196997)) (node (node (lf 37558923) (lf 215971) (lf 37558923) (lf 37558923)) (node (lf 14911036971) (lf 54063182) (lf 14911036971) (lf 14911036971)) (node (lf 28104297097) (lf 7331290957248550) (lf 28104297097) (lf 28104297097)) (lf 8460567284127916)) (node (node (lf 10884489743) (lf 7189451003418640) (lf 10884489743) (lf 10884489743)) (node (lf 15719492117) (lf 7328538151626760) (lf 15719492117) (lf 15719492117)) (node (lf 15187877453) (lf 8388199470112828) (lf 15187877453) (lf 15187877453)) (lf 65922739)) (node (node (lf 15481371) (lf 48788508) (lf 15481371) (lf 15481371)) (node (lf 25416263339) (lf 8174475453420556) (lf 25416263339) (lf 25416263339)) (lf 63059) (lf 197891))) (node (node (node (lf 18098693) (lf 213321) (lf 18098693) (lf 18098693)) (node (lf 25144153739) (lf 32259498036) (lf 25144153739) (lf 25144153739)) (node (lf 17071665) (lf 11429457447972) (lf 17071665) (lf 17071665)) (lf 64872167)) (node (node (lf 4829408839209325572) (lf 99868) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 32123999911) (lf 14311926571016) (lf 32123999911) (lf 32123999911)) (node (lf 8247326714725514) (lf 8315766725174314) (lf 8247326714725514) (lf 8247326714725514)) (lf 34288819943)) (node (node (lf 14313150027912) (lf 14587887921168) (lf 14313150027912) (lf 14313150027912)) (node (lf 64322229) (lf 12937530990600) (lf 64322229) (lf 64322229)) (lf 16520780028048) (lf 16868812368052)) (node (node (lf 25677346447) (lf 6345027946043422) (lf 25677346447) (lf 25677346447)) (node (lf 16794286651) (lf 8386818638116876) (lf 16794286651) (lf 16794286651)) (lf 32815693) (lf 197903))) (node (node (node (lf 18616839) (lf 210267) (lf 18616839) (lf 18616839)) (node (lf 8199099917) (lf 34139077686) (lf 8199099917) (lf 8199099917)) (node (lf 5840189336398889988) (lf 13491046998052) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 29153899)) (node (node (lf 73231) (lf 51210292) (lf 73231) (lf 73231)) (node (lf 8737020433) (lf 29973569572) (lf 8737020433) (lf 8737020433)) (node (lf 31867642573) (lf 16791473513520) (lf 31867642573) (lf 31867642573)) (lf 15195757105)) (node (node (lf 11422413333) (lf 7190139271932952) (lf 11422413333) (lf 11422413333)) (node (lf 48064151) (lf 8177086256685064) (lf 48064151) (lf 48064151)) (lf 29718055573) (lf 66975475)) (node (node (lf 17052177) (lf 6556273498151980) (lf 17052177) (lf 17052177)) (node (lf 25953662637) (lf 6626363338413070) (lf 25953662637) (lf 25953662637)) (lf 58983) (lf 205089)))) (node (node (node (node (lf 9735) (lf 204081) (lf 9735) (lf 9735)) (node (lf 8034429470852228) (lf 24204830766) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 5730834862954798110) (lf 6274245542300692) (lf 5730834862954798110) (lf 5730834862954798110)) (lf 28627557)) (node (node (lf 52761223) (lf 201071) (lf 52761223) (lf 52761223)) (node (lf 31859235493) (lf 50393152) (lf 31859235493) (lf 31859235493)) (node (lf 9816541705) (lf 8601226628356132) (lf 9816541705) (lf 9816541705)) (lf 6561611630829422668)) (node (node (lf 7259959083474570) (lf 66684542) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 8527149196461202) (lf 5005819820644360) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 28105873039) (lf 8316592432643122) (lf 28105873039) (lf 28105873039)) (lf 16593399697616)) (node (node (lf 48053911) (lf 13217241782300) (lf 48053911) (lf 48053911)) (node (lf 8471737899) (lf 8174063136557068) (lf 8471737899) (lf 8471737899)) (lf 102039) (lf 17556546632894))) (node (node (node (lf 99979) (lf 215355) (lf 99979) (lf 99979)) (node (lf 84617) (lf 8457055312573492) (lf 84617) (lf 84617)) (node (lf 34275686047) (lf 8315763772384276) (lf 34275686047) (lf 34275686047)) (lf 62245541)) (node (node (lf 40705675) (lf 213919) (lf 40705675) (lf 40705675)) (node (lf 8468585999) (lf 55636052) (lf 8468585999) (lf 8468585999)) (node (lf 8177095005538440) (lf 8597928361883686) (lf 8177095005538440) (lf 8177095005538440)) (lf 122479)) (node (node (lf 12853773) (lf 24196966416) (lf 12853773) (lf 12853773)) (node (lf 10844766129637396) (lf 7329637663262728) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 28105874121) (lf 8601229849581628) (lf 28105874121) (lf 28105874121)) (lf 15733664309)) (node (node (lf 49102491) (lf 16518473613340) (lf 49102491) (lf 49102491)) (node (lf 33738290859) (lf 12938067861516) (lf 33738290859) (lf 33738290859)) (lf 63003) (lf 203659))) (node (node (node (lf 43324037) (lf 216399) (lf 43324037) (lf 43324037)) (node (lf 8245948290520738) (lf 16516866170932) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 50691773) (lf 8596416264948772) (lf 50691773) (lf 50691773)) (lf 60657319)) (node (node (lf 23257750155) (lf 14041901471788) (lf 23257750155) (lf 23257750155)) (node (lf 25681546895) (lf 14525079255052) (lf 25681546895) (lf 25681546895)) (node (lf 10891856397) (lf 8175716430542890) (lf 10891856397) (lf 10891856397)) (lf 32409231023)) (node (node (lf 75283) (lf 34129116176) (lf 75283) (lf 75283)) (node (lf 25414683285) (lf 6626912288924680) (lf 25414683285) (lf 25414683285)) (lf 109267) (lf 31780407)) (node (node (lf 15281266963598) (lf 6415946446563358) (lf 15281266963598) (lf 15281266963598)) (node (lf 8202770973) (lf 8319473550413836) (lf 8202770973) (lf 8202770973)) (lf 58042572) (lf 205077))) (node (node (node (lf 52236935) (lf 220075) (lf 52236935) (lf 52236935)) (node (lf 6588484109) (lf 13219136569402) (lf 6588484109) (lf 6588484109)) (node (lf 30791801541) (lf 16789594464292) (lf 30791801541) (lf 30791801541)) (lf 62773995)) (node (node (lf 4866635143709463558) (lf 13219146793018) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 10703752285149200) (lf 14525086070822) (lf 10703752285149200) (lf 10703752285149200)) (node (lf 29715958413) (lf 15968178829360) (lf 29715958413) (lf 29715958413)) (lf 29679185)) (node (node (lf 4974933053049678340) (lf 12527378394136) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 64843431) (lf 5217064030575628) (lf 64843431) (lf 64843431)) (lf 7755433910044820) (lf 65918651)) (node (node (lf 22051) (lf 6767792049121324) (lf 22051) (lf 22051)) (node (lf 25819444404) (lf 7331287736023054) (lf 25819444404) (lf 25819444404)) (lf 118501) (lf 204069)))) (node (node (node (node (lf 4650039322884967428) (lf 202035) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 10351220965000198) (lf 25010140206) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 25954186911) (lf 11702187873300) (lf 25954186911) (lf 25954186911)) (lf 30726757)) (node (node (lf 40182409) (lf 218023) (lf 40182409) (lf 40182409)) (node (lf 16243074880676) (lf 25802371136) (lf 16243074880676) (lf 16243074880676)) (node (lf 11964549641) (lf 12941557522470) (lf 11964549641) (lf 11964549641)) (lf 6561611630827837484)) (node (node (lf 2285640201) (lf 14175560022032) (lf 2285640201) (lf 2285640201)) (node (lf 8201201189) (lf 7327988395808776) (lf 8201201189) (lf 8201201189)) (node (lf 32132402831) (lf 7331431348993084) (lf 32132402831) (lf 32132402831)) (lf 124531)) (node (node (lf 6564361) (lf 14042147085340) (lf 6564361) (lf 6564361)) (node (lf 8471209515) (lf 11426236222476) (lf 8471209515) (lf 8471209515)) (lf 23374361) (lf 33356353))) (node (node (node (lf 68101) (lf 205119) (lf 68101) (lf 68101)) (node (lf 31182112904) (lf 25817022516) (lf 31182112904) (lf 31182112904)) (node (lf 6768549873409182) (lf 8316450967156756) (lf 6768549873409182) (lf 6768549873409182)) (lf 8601235784829092)) (node (node (lf 53302923) (lf 213375) (lf 53302923) (lf 53302923)) (node (lf 6319525391) (lf 62978160) (lf 6319525391) (lf 6319525391)) (node (lf 104011) (lf 13079533871146) (lf 104011) (lf 104011)) (lf 6597710796861000782)) (node (node (lf 10884489737) (lf 24465402896) (lf 10884489737) (lf 10884489737)) (node (lf 64318131) (lf 6626087655197704) (lf 64318131) (lf 64318131)) (node (lf 28105872017) (lf 8601373730987116) (lf 28105872017) (lf 28105872017)) (lf 16271059509)) (node (node (lf 7612941) (lf 16520352668700) (lf 7612941) (lf 7612941)) (node (lf 25145726619) (lf 16236615327756) (lf 25145726619) (lf 25145726619)) (lf 113307) (lf 222127))) (node (node (node (lf 51714693) (lf 212309) (lf 51714693) (lf 51714693)) (node (lf 88621) (lf 13218599698486) (lf 88621) (lf 88621)) (node (lf 101059) (lf 6696735035905060) (lf 101059) (lf 101059)) (lf 12674084653025352)) (node (node (lf 27560059533) (lf 16515789260332) (lf 27560059533) (lf 27560059533)) (node (lf 13080233331854) (lf 15349713500174) (lf 13080233331854) (lf 13080233331854)) (node (lf 28105348805) (lf 7331428933073962) (lf 28105348805) (lf 28105348805)) (lf 8953355324476622)) (node (node (lf 40708755) (lf 21246262296) (lf 40708755) (lf 40708755)) (node (lf 8470160935) (lf 6909074462504968) (lf 8470160935) (lf 8470160935)) (lf 109141) (lf 66973415)) (node (node (lf 8141329) (lf 25005945886) (lf 8141329) (lf 8141329)) (node (lf 8201198109) (lf 8595176361568270) (lf 8201198109) (lf 8201198109)) (lf 114383) (lf 220441))) (node (node (node (lf 43855495) (lf 204131) (lf 43855495) (lf 43855495)) (node (lf 14642600461) (lf 48820282) (lf 14642600461) (lf 14642600461)) (node (lf 8036632260609156) (lf 8597240898675748) (lf 8036632260609156) (lf 8036632260609156)) (lf 65920747)) (node (node (lf 21378702983) (lf 51216448) (lf 21378702983) (lf 21378702983)) (node (lf 7933291059) (lf 25254721584) (lf 7933291059) (lf 7933291059)) (node (lf 7754883078391948) (lf 16243326221360) (lf 7754883078391948) (lf 7754883078391948)) (lf 15195230769)) (node (node (lf 14588969297028) (lf 14588961663000) (lf 14588969297028) (lf 14588969297028)) (node (lf 93877) (lf 6624438924614668) (lf 93877) (lf 93877)) (lf 48729) (lf 32823869)) (node (node (lf 87715) (lf 12392622745644) (lf 87715) (lf 87715)) (node (lf 97855) (lf 8597925140658190) (lf 97855) (lf 97855)) (lf 117411) (lf 200999)))) (node (node (node (node (lf 83589) (lf 219445) (lf 83589) (lf 83589)) (node (lf 45960839) (lf 13217525956654) (lf 45960839) (lf 45960839)) (node (lf 25954180767) (lf 8596688995374100) (lf 25954180767) (lf 25954180767)) (lf 30722597)) (node (node (lf 71179) (lf 203659) (lf 71179) (lf 71179)) (node (lf 89647) (lf 52492360) (lf 89647) (lf 89647)) (node (lf 31325523653) (lf 6697285060158502) (lf 31325523653) (lf 31325523653)) (lf 32408717997)) (node (node (lf 4464137) (lf 6766276462525456) (lf 4464137) (lf 4464137)) (node (lf 15717393957) (lf 7328125834763272) (lf 15717393957) (lf 15717393957)) (node (lf 8389164252630158) (lf 8317006091683900) (lf 8389164252630158) (lf 8389164252630158)) (lf 65923827)) (node (node (lf 56963733) (lf 47212572) (lf 56963733) (lf 56963733)) (node (lf 25685227187) (lf 6274519346467852) (lf 25685227187) (lf 25685227187)) (lf 56994505) (lf 32830065))) (node (node (node (lf 5511685) (lf 200005) (lf 5511685) (lf 5511685)) (node (lf 5372024291182269986) (lf 26890768436) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8949980942916766) (lf 8598063384919060) (lf 8949980942916766) (lf 8949980942916766)) (lf 27577895)) (node (node (lf 10342375949) (lf 51191824) (lf 10342375949) (lf 10342375949)) (node (lf 14914706983) (lf 66649212) (lf 14914706983) (lf 14914706983)) (node (lf 61709003) (lf 16240641859626) (lf 61709003) (lf 61709003)) (lf 6597710796859939886)) (node (node (lf 28089589385) (lf 25807585296) (lf 28089589385) (lf 28089589385)) (node (lf 24340417173) (lf 6626362533106696) (lf 24340417173) (lf 24340417173)) (lf 32401365649) (lf 32946899156)) (node (node (lf 81439) (lf 61468) (lf 81439) (lf 81439)) (node (lf 8809174868251802) (lf 6909074999375884) (lf 8809174868251802) (lf 8809174868251802)) (lf 128667) (lf 208137))) (node (node (node (lf 6907426824589445) (lf 210263) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 14642600491) (lf 28501911606) (lf 14642600491) (lf 14642600491)) (node (lf 11428729413) (lf 8596691142857764) (lf 11428729413) (lf 11428729413)) (lf 63296229)) (node (node (lf 7189451020506244) (lf 45696558) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 16380782791822) (lf 16787446998548) (lf 16380782791822) (lf 16380782791822)) (node (lf 27567950477) (lf 8601227433662506) (lf 27567950477) (lf 27567950477)) (lf 123505)) (node (node (lf 7400970914441363) (lf 8948670694709272) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 10915272581735446) (lf 8386818101245960) (lf 10915272581735446) (lf 10915272581735446)) (lf 6128982939130169364) (lf 13237654830239832)) (node (node (lf 17055249) (lf 41480222) (lf 17055249) (lf 17055249)) (node (lf 5694805928496355356) (lf 8314800894396430) (lf 5694805928496355356) (lf 5694805928496355356)) (lf 54885) (lf 215327))) (node (node (node (lf 9290325648739332) (lf 202089) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 14645746189) (lf 13769696645184) (lf 14645746189) (lf 14645746189)) (node (lf 54366919) (lf 8175715625236516) (lf 54366919) (lf 54366919)) (lf 61707947)) (node (node (lf 27824824975) (lf 55674452) (lf 27824824975) (lf 27824824975)) (node (lf 5514450355327091730) (lf 14318905892924) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 8318658068973708) (lf 16386402865200) (lf 8318658068973708) (lf 8318658068973708)) (lf 29676113)) (node (node (lf 77335) (lf 39909400) (lf 77335) (lf 77335)) (node (lf 93849) (lf 10189285632012) (lf 93849) (lf 93849)) (lf 111303) (lf 33349183)) (node (node (lf 10280715588487714) (lf 25814925356) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 8740695599) (lf 5992633124538388) (lf 8740695599) (lf 8740695599)) (lf 124651) (lf 208167))))) (node (node (node (node (node (lf 9733) (lf 198961) (lf 9733) (lf 9733)) (node (lf 60119717) (lf 34136456236) (lf 60119717) (lf 60119717)) (node (lf 8471207455) (lf 8314801699702804) (lf 8471207455) (lf 8471207455)) (lf 100003)) (node (node (lf 20573393543) (lf 203117) (lf 20573393543) (lf 20573393543)) (node (lf 31859235499) (lf 14594330372160) (lf 31859235499) (lf 31859235499)) (node (lf 8106588688450694) (lf 8598065532402724) (lf 8106588688450694) (lf 8106588688450694)) (lf 15195216429)) (node (node (lf 6132957785691270) (lf 63555) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 32664020627) (lf 16247776401468) (lf 32664020627) (lf 32664020627)) (node (lf 6020121941324106766) (lf 8386823738390578) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 32409244369)) (node (node (lf 41758355) (lf 41434140) (lf 41758355) (lf 41758355)) (node (lf 25817606296) (lf 6274107029604364) (lf 25817606296) (lf 25817606296)) (lf 108183) (lf 17557085609182))) (node (node (node (lf 99975) (lf 219447) (lf 99975) (lf 99975)) (node (lf 85641) (lf 23386452014) (lf 85641) (lf 85641)) (node (lf 34275686071) (lf 16787446980628) (lf 34275686071) (lf 34275686071)) (lf 61196965)) (node (node (lf 40704651) (lf 221561) (lf 40704651) (lf 40704651)) (node (lf 8468586023) (lf 54065230) (lf 8468586023) (lf 8468586023)) (node (lf 31329718981) (lf 8175715893671974) (lf 31329718981) (lf 31329718981)) (lf 16524545464492)) (node (node (lf 4463113) (lf 6345163505949712) (lf 4463113) (lf 4463113)) (node (lf 15717386773) (lf 8595175556261896) (lf 15717386773) (lf 15717386773)) (node (lf 10892384785) (lf 8319479992864828) (lf 10892384785) (lf 10892384785)) (lf 8813030826419378)) (node (node (lf 15482395) (lf 24995984412) (lf 15482395) (lf 15482395)) (node (lf 25416263323) (lf 8315212942824460) (lf 25416263323) (lf 25416263323)) (lf 42523) (lf 199555))) (node (node (node (lf 18106885) (lf 212301) (lf 18106885) (lf 18106885)) (node (lf 31590275755) (lf 47247412) (lf 31590275755) (lf 31590275755)) (node (lf 33343) (lf 6274247689784356) (lf 33343) (lf 33343)) (lf 62770887)) (node (node (lf 4830534739116168196) (lf 42810398) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 25681548943) (lf 14527762571272) (lf 25681548943) (lf 25681548943)) (node (lf 105037) (lf 6697972791801898) (lf 105037) (lf 105037)) (lf 32409243311)) (node (node (lf 27955371148) (lf 32250060816) (lf 27955371148) (lf 27955371148)) (node (lf 47532693) (lf 13074970468360) (lf 47532693) (lf 47532693)) (lf 16520780026000) (lf 32943220916)) (node (node (lf 25677344399) (lf 23126890526) (lf 25677344399) (lf 25677344399)) (node (lf 8202775085) (lf 8597924872222732) (lf 8202775085) (lf 8202775085)) (lf 24418845) (lf 212243))) (node (node (node (lf 10231303) (lf 212315) (lf 10231303) (lf 10231303)) (node (lf 14645746219) (lf 16517133557814) (lf 14645746219) (lf 14645746219)) (node (lf 5840189336935760900) (lf 14315683864612) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 28628523)) (node (node (lf 10615529999) (lf 16516863002164) (lf 10615529999) (lf 10615529999)) (node (lf 15179471377) (lf 14525085546532) (lf 15179471377) (lf 15179471377)) (node (lf 29717011085) (lf 13081949796400) (lf 29717011085) (lf 29717011085)) (lf 29679209)) (node (node (lf 11422415381) (lf 7471614250740760) (lf 11422415381) (lf 11422415381)) (node (lf 64843443) (lf 8317823746088968) (lf 64843443) (lf 64843443)) (lf 32941386389) (lf 66975467)) (node (node (lf 19799807111184) (lf 7189592200469548) (lf 19799807111184) (lf 19799807111184)) (node (lf 25416264365) (lf 12938336296974) (lf 25416264365) (lf 25416264365)) (lf 58987) (lf 198949)))) (node (node (node (node (lf 34311) (lf 208177) (lf 34311) (lf 34311)) (node (lf 85543) (lf 8456642190403630) (lf 85543) (lf 85543)) (node (lf 5733016363415923758) (lf 6626089265810452) (lf 5733016363415923758) (lf 5733016363415923758)) (lf 30724709)) (node (node (lf 20573393541) (lf 203119) (lf 20573393541) (lf 20573393541)) (node (lf 31855037069) (lf 50395200) (lf 31855037069) (lf 31855037069)) (node (lf 14112034313) (lf 11704603792422) (lf 14112034313) (lf 14112034313)) (lf 6561611630829422636)) (node (node (lf 7259959083474566) (lf 20438855696) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 8527424074368146) (lf 5990982246471688) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 28105870991) (lf 8598067411450930) (lf 28105870991) (lf 28105870991)) (lf 32408983760)) (node (node (lf 48049799) (lf 14179318126620) (lf 48049799) (lf 48049799)) (node (lf 8202774059) (lf 8314800625960972) (lf 8202774059) (lf 8202774059)) (lf 126615) (lf 8989227831901374))) (node (node (node (lf 83603) (lf 198973) (lf 83603) (lf 83603)) (node (lf 119461) (lf 12806013350964) (lf 119461) (lf 119461)) (node (lf 34275684015) (lf 8597238751192084) (lf 34275684015) (lf 34275684015)) (lf 64342725)) (node (node (lf 44899979) (lf 215421) (lf 44899979) (lf 44899979)) (node (lf 14914708015) (lf 55638100) (lf 14914708015) (lf 14914708015)) (node (lf 8177644761352328) (lf 8390120662685734) (lf 8177644761352328) (lf 8177644761352328)) (lf 15195741743)) (node (node (lf 10884489741) (lf 8456638163871760) (lf 10884489741) (lf 10884489741)) (node (lf 49638067) (lf 8596275067897864) (lf 49638067) (lf 49638067)) (node (lf 32401366733) (lf 8601367288536124) (lf 32401366733) (lf 32401366733)) (lf 16808995429)) (node (node (lf 49100435) (lf 14183613110300) (lf 49100435) (lf 49100435)) (node (lf 25684698795) (lf 13075507339276) (lf 25684698795) (lf 25684698795)) (lf 6237280849675981850) (lf 205711))) (node (node (node (lf 51712645) (lf 218447) (lf 51712645) (lf 51712645)) (node (lf 8245123388097674) (lf 25012237366) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 50691260) (lf 11704335356964) (lf 50691260) (lf 50691260)) (lf 8671741968485542)) (node (node (lf 27552717451) (lf 14041878660652) (lf 27552717451) (lf 27552717451)) (node (lf 32128196263) (lf 16247763818508) (lf 32128196263) (lf 32128196263)) (node (lf 14649952781) (lf 8316453919946794) (lf 14649952781) (lf 14649952781)) (lf 34288293551)) (node (node (lf 13380115) (lf 19359920144) (lf 13380115) (lf 13380115)) (node (lf 32932981413) (lf 7330599735944200) (lf 32932981413) (lf 32932981413)) (lf 108227) (lf 33353271)) (node (node (lf 15281266961550) (lf 24200636446) (lf 15281266961550) (lf 15281266961550)) (node (lf 16793237021) (lf 8601223407130636) (lf 16793237021) (lf 16793237021)) (lf 48719) (lf 211225))) (node (node (node (lf 39657095) (lf 197987) (lf 39657095) (lf 39657095)) (node (lf 14642600485) (lf 26892341306) (lf 14642600485) (lf 14642600485)) (node (lf 28642216581) (lf 6626916047021092) (lf 28642216581) (lf 28642216581)) (lf 65919723)) (node (node (lf 21378702987) (lf 48842298) (lf 21378702987) (lf 21378702987)) (node (lf 10703754299202576) (lf 29975142442) (lf 10703754299202576) (lf 10703754299202576)) (node (lf 31863442061) (lf 16243057784880) (lf 31863442061) (lf 31863442061)) (lf 29679153)) (node (node (lf 28628560531) (lf 25004373016) (lf 28628560531) (lf 28628560531)) (node (lf 25683650215) (lf 5780013988191244) (lf 25683650215) (lf 25683650215)) (lf 8600134121530516) (lf 17488499299514)) (node (node (lf 26147) (lf 7190004517333036) (lf 26147) (lf 26147)) (node (lf 25819444396) (lf 8175712672446478) (lf 25819444396) (lf 25819444396)) (lf 120549) (lf 207141)))) (node (node (node (node (lf 69253) (lf 205107) (lf 69253) (lf 69253)) (node (lf 10351222038742022) (lf 12805208044590) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 34276212411) (lf 6626364143719444) (lf 34276212411) (lf 34276212411)) (lf 28625477)) (node (node (lf 52765321) (lf 212339) (lf 52765321) (lf 52765321)) (node (lf 16241060825228) (lf 27432884296) (lf 16241060825228) (lf 16241060825228)) (node (lf 14112033289) (lf 16240104988710) (lf 14112033289) (lf 14112033289)) (lf 32408721101)) (node (node (lf 4464141) (lf 37763088) (lf 4464141) (lf 4464141)) (node (lf 8201201173) (lf 8313150821636104) (lf 8201201173) (lf 8201201173)) (node (lf 8389164252632262) (lf 8316593774820412) (lf 8389164252632262) (lf 8389164252632262)) (lf 30729779)) (node (node (lf 9857674860046344) (lf 45636636) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 5660817894048293914) (lf 6626088192068620) (lf 5660817894048293914) (lf 5660817894048293914)) (lf 31765065) (lf 33354353))) (node (node (node (lf 3412485) (lf 209815) (lf 3412485) (lf 3412485)) (node (lf 87595) (lf 8457467629436980) (lf 87595) (lf 87595)) (node (lf 8950050334534830) (lf 8386819711858708) (lf 8950050334534830) (lf 8950050334534830)) (lf 118375)) (node (node (lf 72205) (lf 215423) (lf 72205) (lf 72205)) (node (lf 14910510631) (lf 34154282096) (lf 14910510631) (lf 14910510631)) (node (lf 20748875) (lf 13491852304426) (lf 20748875) (lf 20748875)) (lf 6597710796861000750)) (node (node (lf 21258769) (lf 25002275856) (lf 21258769) (lf 21258769)) (node (lf 25414690469) (lf 6696456399899656) (lf 25414690469) (lf 25414690469)) (lf 32401366673) (lf 16807930421)) (node (node (lf 16005653) (lf 55617564) (lf 16005653) (lf 16005653)) (node (lf 8809175004832922) (lf 16786373238796) (lf 8809175004832922) (lf 8809175004832922)) (lf 128723) (lf 198921))) (node (node (node (lf 43330181) (lf 214357) (lf 43330181) (lf 43330181)) (node (lf 6588487205) (lf 26891292726) (lf 6588487205) (lf 6588487205)) (node (lf 102083) (lf 7330053738222628) (lf 102083) (lf 102083)) (lf 12674635349150792)) (node (node (lf 27560057477) (lf 26217609260) (lf 27560057477) (lf 27560057477)) (node (lf 16380782793894) (lf 11289880184852) (lf 16380782793894) (lf 16380782793894)) (node (lf 31864494795) (lf 8316591358901290) (lf 31864494795) (lf 31864494795)) (lf 8953355324476590)) (node (node (lf 47000211) (lf 10878110940184) (lf 47000211) (lf 47000211)) (node (lf 15988452903) (lf 7331286930716680) (lf 15988452903) (lf 15988452903)) (lf 15727897109) (lf 66973367)) (node (node (lf 17055261) (lf 25811255326) (lf 17055261) (lf 17055261)) (node (lf 16793233965) (lf 11289065703438) (lf 16793233965) (lf 16793233965)) (lf 130783) (lf 212253))) (node (node (node (lf 52252295) (lf 209251) (lf 52252295) (lf 52252295)) (node (lf 8199096845) (lf 48822330) (lf 8199096845) (lf 8199096845)) (node (lf 8036632797480068) (lf 6697971986495524) (lf 8036632797480068) (lf 8036632797480068)) (lf 62772939)) (node (node (lf 23526186631) (lf 52528712) (lf 23526186631) (lf 23526186631)) (node (lf 15449483827) (lf 28369254448) (lf 15449483827) (lf 15449483827)) (node (lf 8317833031813260) (lf 16244131530800) (lf 8317833031813260) (lf 8317833031813260)) (lf 29678161)) (node (node (lf 14592728181394) (lf 14588962711576) (lf 14592728181394) (lf 14592728181394)) (node (lf 48065177) (lf 8594763776269324) (lf 48065177) (lf 48065177)) (lf 60951) (lf 16807942717)) (node (node (lf 91811) (lf 24472742956) (lf 91811) (lf 91811)) (node (lf 8740697655) (lf 8598062579612686) (lf 8740697655) (lf 8740697655)) (lf 120551) (lf 202023)))) (node (node (node (node (lf 99973) (lf 220469) (lf 99973) (lf 99973)) (node (lf 8104935922943110) (lf 32257925166) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 34276212399) (lf 12251944214548) (lf 34276212399) (lf 34276212399)) (lf 26511909)) (node (node (lf 3938827) (lf 211321) (lf 3938827) (lf 3938827)) (node (lf 6589011495) (lf 53538892) (lf 6589011495) (lf 6589011495)) (node (lf 28104298121) (lf 8597241167111206) (lf 28104298121) (lf 28104298121)) (lf 32408705709)) (node (node (lf 6581132809) (lf 21244165136) (lf 6581132809) (lf 6581132809)) (node (lf 15717393941) (lf 5780425768183816) (lf 15717393941) (lf 15717393941)) (node (lf 8389164117101710) (lf 8387374836385852) (lf 8389164117101710) (lf 8389164117101710)) (lf 64349875)) (node (node (lf 14863981684872) (lf 16516862994460) (lf 14863981684872) (lf 14863981684872)) (node (lf 25685227179) (lf 6626363069977612) (lf 25685227179) (lf 25685227179)) (lf 56994457) (lf 32830017))) (node (node (node (lf 9705989) (lf 202053) (lf 9705989) (lf 9705989)) (node (lf 5372023466279846922) (lf 27427641396) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 98881) (lf 8601224480872468) (lf 98881) (lf 98881)) (lf 29150759)) (node (node (lf 10346570253) (lf 42807320) (lf 10346570253) (lf 10346570253)) (node (lf 14910508559) (lf 32244822128) (lf 14910508559) (lf 14910508559)) (node (lf 53843595) (lf 16790399770666) (lf 53843595) (lf 53843595)) (lf 34288819947)) (node (node (lf 28089588361) (lf 8457462797598736) (lf 28089588361) (lf 28089588361)) (node (lf 32930883237) (lf 6696731277808648) (lf 32930883237) (lf 32930883237)) (lf 32401363601) (lf 32946899124)) (node (node (lf 16530959) (lf 63516) (lf 16530959) (lf 16530959)) (node (lf 96829) (lf 7331287467587596) (lf 96829) (lf 96829)) (lf 8811378329097370) (lf 198925))) (node (node (node (lf 69127) (lf 214359) (lf 69127) (lf 69127)) (node (lf 8199099941) (lf 32260022326) (lf 8199099941) (lf 8199099941)) (node (lf 13576213061) (lf 12254091698212) (lf 13576213061) (lf 13576213061)) (lf 63296201)) (node (node (lf 14041896524426) (lf 51207214) (lf 14041896524426) (lf 14041896524426)) (node (lf 6589012497) (lf 16795911120916) (lf 6589012497) (lf 6589012497)) (node (lf 31863445133) (lf 12943168136240) (lf 31863445133) (lf 31863445133)) (lf 15195757161)) (node (node (lf 76309) (lf 23393754136) (lf 76309) (lf 76309)) (node (lf 10915272581729302) (lf 8597924335351816) (lf 10915272581729302) (lf 10915272581729302)) (lf 32941388501) (lf 128635)) (node (node (lf 7614993) (lf 41482270) (lf 7614993) (lf 7614993)) (node (lf 5696917197384345644) (lf 8596275873204238) (lf 5696917197384345644) (lf 5696917197384345644)) (lf 58981) (lf 217375))) (node (node (node (lf 9293624183622660) (lf 207209) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 25412589221) (lf 27430787136) (lf 25412589221) (lf 25412589221)) (node (lf 60658375) (lf 8316453114640420) (lf 60658375) (lf 60658375)) (lf 8812479994762410)) (node (node (lf 27829019279) (lf 63014512) (lf 27829019279) (lf 27829019279)) (node (lf 5516420955310679586) (lf 15971287879740) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 106063) (lf 16386939738160) (lf 106063) (lf 106063)) (lf 29676081)) (node (node (lf 14430743) (lf 34131213336) (lf 14430743) (lf 14430743)) (node (lf 98997) (lf 8313701114325004) (lf 98997) (lf 98997)) (lf 126681) (lf 6885977045520137278)) (node (node (lf 10280714512909316) (lf 8458291189422124) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 17062723127) (lf 11289871009812) (lf 17062723127) (lf 17062723127)) (lf 120515) (lf 197931))))) (node (node (node (node (node (lf 34309) (lf 201009) (lf 34309) (lf 34309)) (node (lf 60123813) (lf 6556686083450926) (lf 60123813) (lf 60123813)) (node (lf 8470158879) (lf 8596276678510612) (lf 8470158879) (lf 8470158879)) (lf 8530729332999330)) (node (node (lf 38081159) (lf 209261) (lf 38081159) (lf 38081159)) (node (lf 31855040141) (lf 14594331420736) (lf 31855040141) (lf 31855040141)) (node (lf 102985) (lf 8319476771639332) (lf 102985) (lf 102985)) (lf 16805841485)) (node (node (lf 7258857692533894) (lf 99964) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 6556824359486610) (lf 16792815707708) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 6020685853485732878) (lf 8597929972496434) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 32408720081)) (node (node (lf 48049811) (lf 11980286482460) (lf 48049811) (lf 48049811)) (node (lf 95803) (lf 6625950753114124) (lf 95803) (lf 95803)) (lf 126687) (lf 17557085600958))) (node (node (node (lf 75403) (lf 220471) (lf 75403) (lf 75403)) (node (lf 119463) (lf 24474840116) (lf 119463) (lf 119463)) (node (lf 25684696735) (lf 6626913899537428) (lf 25684696735) (lf 25684696735)) (lf 64346853)) (node (node (lf 44898955) (lf 199555) (lf 44898955) (lf 44898955)) (node (lf 6589009423) (lf 27681419342) (lf 6589009423) (lf 6589009423)) (node (lf 8177645701663940) (lf 8316453383075878) (lf 8177645701663940) (lf 8177645701663940)) (lf 16317982808236)) (node (node (lf 6581131785) (lf 23391656976) (lf 6581131785) (lf 6581131785)) (node (lf 10844766129644564) (lf 6274106492733448) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 10892382737) (lf 8389848737566780) (lf 10892382737) (lf 10892382737)) (lf 125557)) (node (node (lf 41760403) (lf 24997032988) (lf 41760403) (lf 41760403)) (node (lf 33738290867) (lf 8596687921632268) (lf 33738290867) (lf 33738290867)) (lf 63051) (lf 199939))) (node (node (node (lf 37032581) (lf 218445) (lf 37032581) (lf 37032581)) (node (lf 31590276779) (lf 47249460) (lf 31590276779) (lf 31590276779)) (node (lf 17070641) (lf 6626091413294116) (lf 17070641) (lf 17070641)) (lf 62770855)) (node (node (lf 4830535838627795972) (lf 51199006) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 32128196267) (lf 14311929716744) (lf 32128196267) (lf 32128196267)) (node (lf 14649955853) (lf 6909079025907754) (lf 14649955853) (lf 14649955853)) (lf 34288819919)) (node (node (lf 27955371144) (lf 37810192) (lf 27955371144) (lf 27955371144)) (node (lf 64318117) (lf 14311925768200) (lf 64318117) (lf 64318117)) (lf 16520779501712) (lf 126583)) (node (node (lf 15277104901262) (lf 6345165384997918) (lf 15277104901262) (lf 15277104901262)) (node (lf 8202775069) (lf 8316587332369420) (lf 8202775069) (lf 8202775069)) (lf 32815645) (lf 198933))) (node (node (node (lf 10235399) (lf 215387) (lf 10235399) (lf 10235399)) (node (lf 14641550861) (lf 16517134606390) (lf 14641550861) (lf 14641550861)) (node (lf 28642218693) (lf 15964957597732) (lf 28642218693) (lf 28642218693)) (lf 29152811)) (node (node (lf 6316367371) (lf 47793718) (lf 6316367371) (lf 6316367371)) (node (lf 10700453750265872) (lf 15349719267364) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 31864494733) (lf 13494268229680) (lf 31864494733) (lf 31864494733)) (lf 15195755089)) (node (node (lf 4973805503337735172) (lf 24467500056) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 50163367) (lf 8388192490790920) (lf 50163367) (lf 50163367)) (lf 32939281045) (lf 66975419)) (node (node (lf 18979) (lf 23398997036) (lf 18979) (lf 18979)) (node (lf 13219555535020) (lf 6626913094231054) (lf 13219555535020) (lf 13219555535020)) (lf 54851) (lf 199973)))) (node (node (node (node (lf 9739) (lf 197939) (lf 9739) (lf 9739)) (node (lf 10347922430116870) (lf 12530330135598) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 5733016363415919646) (lf 8314939138657300) (lf 5733016363415919646) (lf 5733016363415919646)) (lf 27576901)) (node (node (lf 38081157) (lf 205711) (lf 38081157) (lf 38081157)) (node (lf 31859235469) (lf 34141699136) (lf 31859235469) (lf 31859235469)) (node (lf 14114132549) (lf 6626366559638566) (lf 14114132549) (lf 14114132549)) (lf 6561189211801688108)) (node (node (lf 7259959083209862) (lf 10877012555792) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 8527424342803602) (lf 9638992943112) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 32132931215) (lf 8601228507404338) (lf 32132931215) (lf 32132931215)) (lf 32408981712)) (node (node (lf 6414433838244998) (lf 45111324) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8202769947) (lf 8596275604768780) (lf 8202769947) (lf 8202769947)) (lf 8670640303869078) (lf 33356409))) (node (node (node (lf 99987) (lf 203069) (lf 99987) (lf 99987)) (node (lf 61164169) (lf 7190830224801844) (lf 61164169) (lf 61164169)) (node (lf 34275683999) (lf 6909076073117716) (lf 34275683999) (lf 34275683999)) (lf 64342693)) (node (node (lf 53288587) (lf 219517) (lf 53288587) (lf 53288587)) (node (lf 14911036943) (lf 34146942036) (lf 14911036943) (lf 14911036943)) (node (lf 8177645701663880) (lf 12254897004586) (lf 8177645701663880) (lf 8177645701663880)) (lf 17074804303)) (node (node (lf 12853769) (lf 12388864649232) (lf 12853769) (lf 12853769)) (node (lf 47539877) (lf 5992768952880136) (lf 47539877) (lf 47539877)) (node (lf 28105874065) (lf 8601235755161704) (lf 28105874065) (lf 28105874065)) (lf 16808995413)) (node (node (lf 49100427) (lf 16520084232220) (lf 49100427) (lf 49100427)) (node (lf 25684694683) (lf 13487825772556) (lf 25684694683) (lf 25684694683)) (lf 113355) (lf 209815))) (node (node (node (lf 39131781) (lf 221519) (lf 39131781) (lf 39131781)) (node (lf 8245948021818506) (lf 12806281786422) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 35395) (lf 6274522567693348) (lf 35395) (lf 35395)) (lf 119401)) (node (node (lf 23257750149) (lf 45172268) (lf 23257750149) (lf 23257750149)) (node (lf 32123997839) (lf 12938342332430) (lf 32123997839) (lf 32123997839)) (node (lf 5984586550283113540) (lf 8386822664648746) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 34288291503)) (node (node (lf 4938833749578622995) (lf 39860248) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 32930876053) (lf 8597237140579336) (lf 32930876053) (lf 32930876053)) (lf 124627) (lf 66973427)) (node (node (lf 7824008685366414) (lf 8949221255833630) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8740170269) (lf 5780426573490190) (lf 8740170269) (lf 8740170269)) (lf 65119) (lf 214297))) (node (node (node (lf 43851399) (lf 200035) (lf 43851399) (lf 43851399)) (node (lf 8200149517) (lf 28502960186) (lf 8200149517) (lf 8200149517)) (node (lf 30791797381) (lf 6697284791723044) (lf 30791797381) (lf 30791797381)) (lf 62248651)) (node (node (lf 23526186635) (lf 51213370) (lf 23526186635) (lf 23526186635)) (node (lf 10703754299201552) (lf 15349720840234) (lf 10703754299201552) (lf 10703754299201552)) (node (lf 31867640461) (lf 16380497262640) (lf 31867640461) (lf 31867640461)) (lf 29678185)) (node (node (lf 28628560517) (lf 25809682456) (lf 28628560517) (lf 28628560517)) (node (lf 8668436843023510) (lf 9776968768524) (lf 8668436843023510) (lf 8668436843023510)) (lf 8599858840176788) (lf 32828013)) (node (node (lf 84643) (lf 24204306476) (lf 84643) (lf 84643)) (node (lf 25416001708) (lf 8316450161850382) (lf 25416001708) (lf 25416001708)) (lf 124645) (lf 208165)))) (node (node (node (node (lf 71301) (lf 212277) (lf 71301) (lf 71301)) (node (lf 5299825684776764422) (lf 25815449646) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 25954184863) (lf 6696732888421396) (lf 25954184863) (lf 25954184863)) (lf 28625445)) (node (node (lf 52769417) (lf 199029) (lf 52769417) (lf 52769417)) (node (lf 16243074880652) (lf 32264740936) (lf 16243074880652) (lf 16243074880652)) (node (lf 14114132489) (lf 16789862899750) (lf 14114132489) (lf 14114132489)) (lf 32408721069)) (node (node (lf 6581132813) (lf 16512031143952) (lf 6581132813) (lf 6581132813)) (node (lf 15719492147) (lf 9776431897608) (lf 15719492147) (lf 15719492147)) (node (lf 7825252091006094) (lf 8386962519522364) (lf 7825252091006094) (lf 7825252091006094)) (lf 6669628066400871474)) (node (node (lf 40185493) (lf 16516057685020) (lf 40185493) (lf 40185493)) (node (lf 5660817894048289818) (lf 8314938064915468) (lf 5660817894048289818) (lf 5660817894048289818)) (lf 23368217) (lf 33354305))) (node (node (node (lf 9703941) (lf 222127) (lf 9703941) (lf 9703941)) (node (lf 7931189803) (lf 13218330214452) (lf 7931189803) (lf 7931189803)) (node (lf 8950050334534814) (lf 8597925945964564) (lf 8950050334534814) (lf 8950050334534814)) (lf 29151847)) (node (node (lf 10339228171) (lf 217471) (lf 10339228171) (lf 10339228171)) (node (lf 14914706987) (lf 63608) (lf 14914706987) (lf 14914706987)) (node (lf 28089931) (lf 14316489170986) (lf 28089931) (lf 28089931)) (lf 6597218146260130862)) (node (node (lf 19499129481) (lf 7050087903559696) (lf 19499129481) (lf 19499129481)) (node (lf 25414690453) (lf 7329775102217224) (lf 25414690453) (lf 25414690453)) (lf 32401365705) (lf 6705727369736931380)) (node (node (lf 8194894349) (lf 28485658652) (lf 8194894349) (lf 8194894349)) (node (lf 8809175004828826) (lf 8315762698642444) (lf 8809175004828826) (lf 8809175004828826)) (lf 128715) (lf 201993))) (node (node (node (lf 51718789) (lf 218453) (lf 51718789) (lf 51718789)) (node (lf 8200149547) (lf 27428165686) (lf 8200149547) (lf 8200149547)) (node (lf 104131) (lf 8174478674646052) (lf 104131) (lf 104131)) (lf 12674635349149768)) (node (node (lf 11839114384516) (lf 12392877287470) (lf 11839114384516) (lf 11839114384516)) (node (lf 16378768215182) (lf 19886006292) (lf 16378768215182) (lf 16378768215182)) (node (lf 28105348749) (lf 8317003675764778) (lf 28105348749) (lf 28105348749)) (lf 8460704723606702)) (node (node (lf 47001235) (lf 23125317656) (lf 47001235) (lf 47001235)) (node (lf 10911423350197270) (lf 8175711867140104) (lf 10911423350197270) (lf 10911423350197270)) (lf 15725791765) (lf 17487962426550)) (node (node (lf 8139281) (lf 28495620126) (lf 8139281) (lf 8139281)) (node (lf 16793233949) (lf 6274107298039822) (lf 16793233949) (lf 16793233949)) (lf 114335) (lf 220445))) (node (node (node (lf 6977933276680327) (lf 199017) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14645746213) (lf 34140126266) (lf 14645746213) (lf 14645746213)) (node (lf 101959) (lf 6909078220601380) (lf 101959) (lf 101959)) (lf 62772907)) (node (node (lf 27821153927) (lf 53577292) (lf 27821153927) (lf 27821153927)) (node (lf 7932765715) (lf 29979867184) (lf 7932765715) (lf 7932765715)) (node (lf 8318658068976780) (lf 16245742149680) (lf 8318658068976780) (lf 8318658068976780)) (lf 29678129)) (node (node (lf 14592727393412) (lf 32252157976) (lf 14592727393412) (lf 14592727393412)) (node (lf 98999) (lf 5780426305054732) (lf 98999) (lf 98999)) (lf 6165082517612825622) (lf 6849877879488034876)) (node (node (lf 84517) (lf 25009615916) (lf 84517) (lf 84517)) (node (lf 8740697647) (lf 8390117441460238) (lf 8740697647) (lf 8740697647)) (lf 124647) (lf 204071)))) (node (node (node (node (lf 71303) (lf 210231) (lf 71303) (lf 71303)) (node (lf 85669) (lf 45674542) (lf 85669) (lf 85669)) (node (lf 34276212383) (lf 12939141603348) (lf 34276212383) (lf 34276212383)) (lf 62247653)) (node (node (lf 11278859) (lf 213369) (lf 11278859) (lf 11278859)) (node (lf 8468586027) (lf 53540940) (lf 8468586027) (lf 8468586027)) (node (lf 29180138181) (lf 6697972254930982) (lf 29180138181) (lf 29180138181)) (lf 16524545476812)) (node (node (lf 10876100105) (lf 6133919832889360) (lf 10876100105) (lf 10876100105)) (node (lf 8201194005) (lf 6273006981097480) (lf 8201194005) (lf 8201194005)) (node (lf 107089) (lf 8177093236006972) (lf 107089) (lf 107089)) (lf 65924851)) (node (node (lf 79387) (lf 24190674972) (lf 79387) (lf 79387)) (node (lf 25685227163) (lf 6696731814679564) (lf 25685227163) (lf 25685227163)) (lf 56988313) (lf 32825921))) (node (node (node (lf 18094597) (lf 206149) (lf 18094597) (lf 18094597)) (node (lf 25144679083) (lf 27696077876) (lf 25144679083) (lf 25144679083)) (node (lf 8740698673) (lf 8601361919826964) (lf 8740698673) (lf 8740698673)) (lf 62771943)) (node (node (lf 10342373893) (lf 51195928) (lf 10342373893) (lf 10342373893)) (node (lf 25681548967) (lf 11288269572104) (lf 25681548967) (lf 25681548967)) (node (lf 61710027) (lf 6626916852327466) (lf 61710027) (lf 61710027)) (lf 32409245391)) (node (node (lf 19498866824) (lf 26881331216) (lf 19498866824) (lf 19498866824)) (node (lf 49638053) (lf 7330049980126216) (lf 49638053) (lf 49638053)) (lf 16520780028104) (lf 32946890932)) (node (node (lf 5155429569463331854) (lf 66649116) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8740173365) (lf 8175712404011020) (lf 8740173365) (lf 8740173365)) (lf 32815701) (lf 199949))) (node (node (node (lf 3936775) (lf 217431) (lf 3936775) (lf 3936775)) (node (lf 6051088909) (lf 47771702) (lf 6051088909) (lf 6051088909)) (node (lf 5839625836689654788) (lf 12941289087012) (lf 5839625836689654788) (lf 5839625836689654788)) (lf 16524007557320)) (node (node (lf 14041895736452) (lf 17478143769646) (lf 14041895736452) (lf 14041895736452)) (node (lf 15179472429) (lf 16787447004692) (lf 15179472429) (lf 15179472429)) (node (lf 31864494789) (lf 13080607614000) (lf 31864494789) (lf 31864494789)) (lf 29679213)) (node (node (lf 7121154581) (lf 11977622576152) (lf 7121154581) (lf 7121154581)) (node (lf 50163379) (lf 7331424369671176) (lf 50163379) (lf 50163379)) (lf 32940337813) (lf 32831035)) (node (node (lf 17054233) (lf 34132786206) (lf 17054233) (lf 17054233)) (node (lf 5696916990821685276) (lf 6626088460504078) (lf 5696916990821685276) (lf 5696916990821685276)) (lf 51779) (lf 218399))) (node (node (node (lf 9293625257364484) (lf 209257) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 23264578189) (lf 14044574554176) (lf 23264578189) (lf 23264578189)) (node (lf 52792967) (lf 8386821859342372) (lf 52792967) (lf 52792967)) (lf 121453)) (node (node (lf 23529856651) (lf 83576) (lf 23529856651) (lf 23529856651)) (node (lf 5516420955041973266) (lf 16243057796668) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 14919441935) (lf 16799258171440) (lf 14919441935) (lf 14919441935)) (lf 29663793)) (node (node (lf 14433815) (lf 17475181279256) (lf 14433815) (lf 14433815)) (node (lf 50686617) (lf 5851894561392652) (lf 50686617) (lf 50686617)) (lf 111255) (lf 34291445439)) (node (node (lf 10280715586651140) (lf 32257400876) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 8471211567) (lf 6274108103346196) (lf 8471211567) (lf 8471211567)) (lf 120483) (lf 199979))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d486a63f984216c0c6226d284a611696c610f966e31d9b2a11a969a5a383de028841202a962659184e6137863a0a696ca5aa96d2338849e1ce96be1a98e7a1088e263fb9b021804d071889b4a129843e59b9b2a11a969a0f78cee126859216396365af80ca1a9841e3f88fe63d28f5241c90ee3d390224378d06105806602880b202a96265b0964604e889e0a68025341c45a5b1843e59b8c7611a969a5a38c123158c6231796ca5b096d2379889e38a8ca22f486023998d0600288c96d2c4a65a383de00b814e105962631584e65b25b2b11a969a3b9843e59255233478fc7262899a33a96c13b9c536188968e0f79b2a5af843e116966e154854e5b3963633b815a128849a1ce840a13f96aa18a862e59196d2140890b5aa96c65a3958a56496ca2428de62238ee5242c82a20982923888daa0828bee32180da2428e813b9d6ca5aa8e223b99521322d11e3f1490b2af8ace2c7895622a80e22898c8a2425b2b5a3854a4c5c43e59b446b18883de11a964602a9b2a1058bde4c59a716d1c4b613893cb4f2967d4c5c2aa18893156d0ccca11d5b3f1af96bd6cac46a59186225a383de1299b2a59f843e1169b2259b964a5b186a26c78c7669c8ffa3ff90023898e3a3d28f523d596d24028fe64388c1a109801a2f48cca5b285165aa8dfa6cec88e1745b1f1299b1e5a35b2359f84a66c8968d6cac46a59182aa02a86220f79b2a4c5860d6cac5025b284fa5aa84a60aa80aa5a383de1d684865af887e6ca8c0201880ba10f845a59b96c61528c7637984266cdc5d26cbcfe245390096cac2aa02a86220f79a724c5c6f60b8446b188846a59f931613e840a6cb531718883de4c58bda2f78c5e5b486465aa8746186804e127531718883de105802e00c93161868bf612753170f786221059b1a02896265a3875a1d196be5aa836e191887e5b49b321bb93156c6c0a2589802e5a383de13784e65aa96ca6bbc7466bb446b188968e0f79b2a11a9a5f12c84b658996ca0288c56105446b1889b1a1a89b2a11696c611a843e592966e5a383de6cd8bde3158c621049a5e18596ca5b0898a0138cca379899a11d96263fe81b63d2822240285d56cdc6226cc96d23068c760f7841600c806602880b218596265b08bf62279ad2262899a35396c96ccc3de3178e3a10580321855b2b11a86225a384a6102843e116966e59296c631d9b325b28cca3058de611d8ffa3d290ee4408ca26a58e626ca5b3318885166cbd6aa1919b2b5b49b2738e8e796c6c46a5a39b1a1299b2310f845a59b964a5b18c761088fe63d48ffe6c7db1211d9626332851a5b25b1b1889b1711a968e0f7843e116966e59296c631d84223f98f523ff9b1258980a21058c565b28cca12d84756c4c13e12c84716c3cfe66c2d1523ff5b070a685f56c0cf5a40a5aff1089afb6b885f559ec36e04f84c61ed84726ba905919ac3de19a96796bdc8a602c8c622385af32a98aae5b088a602c8c622395aef338849d6bad14e3fe5ae710885fa6b8cfe6454902127dc03e12649eb27d8b5e27a5adf3e09adb44d90796b5ce3a1865acf02881ad4f6d10a465d1363f451934f6919618c9656105968e116843e46496c54feccf6059849d4fcc2aa38e874618653cb1d196a9466c15a32791961058bda315849a5b285923798e164fe51934f2966e32793f24f68c7614d9192465919a00c806602880b202a962635496c25918c1e6b4967e1649acd6b4c13e6b48f4a3f88ffa10884721a885e61c3860e5a65ad33de907206482ca2325acf5b38dd238793f94fcc67e1be96aa22393f16b2d0023338f564388bd14f2d66e46593ca5929a67153855258d96ce0569a6333b8499697cc1231596ca3328de611d968b3478ffa453910159ec736491c60e18480322f78415354d62658d828608b9245352cd4a2f68d51598c3d603285661094fb34588fb1086cc4632f4217085803e086529b59596aa18f96454a1d66259e525f497928639a9299598d66236f9a5d59ed662698557b3ac957959ac0c231d8425598cdde3729a6555ecdde3b79579597d66259796721529679598d68a59a853e598568b158853a5a25ac70598b79596c15a33884a14f1c4ae1c693c5592d66e5a3853a59f563b58e964a18c965958ec63a18d96396b0c94a24d8b1d6afccf21264e3f2c78b7a38f8c0e3b28ead6aec7726adced63b48c0d6acc35201850a723e88fe10e496331d8429255c9622bd895533ac8a62b38c5a23a4ce733a8ce62de4caf45590a532accae2ec8ca9268c96a2684f633d89099295cba623d89722958a2d6abcece3c45aab25c89e16a9d686599854a5a85aa333b84a16a7c3461e387296a6c752058849d6a5ccca3465a930c2834e0e75a8f16784396a2cc4232f5a870d583916a0c5e61ad412f2c48afa04b8959373cdce3709a492d0c1260ce4ae72a48ae62d08ab169fd6ce5b28dc65a3415305281522de5a7b2ff8bda02a841569dc3d615b871611d5a730aa861569bc3ce0fe5a6b02781b1) (ReplayFast.packedGroup 6 0x10b846a5a383de3068e2a2f48cc212684fa14084fe5aa96ca5898eea37987be34981761754c4b0f4853610884261a980ca5af858a58d442f11a968e0f784a610b8bda3128c5631796c65b296d213984b6138962659f96aa053849a12785361c39b461ce969a5af83da38a843e59b8c761a99ae510bc4a65a383de10b96aa137962602884166bc868e5b45af3129842e5aa968e13896ca12b967e33883de13796260288416053849e1c39b4a5b09b6611a8c3210f845a197868a59b89565a696460f49af238a829a17f901e3d28f8e44b82d21ec8e716d9c0861a296456d2c0a227681bd10bc4a60f7842e0198f9110bc4a65a383de10b96ca1399b496d8ccf22de5b5b44d910910bc4a60f7842e6d2d6260288f916c6c3de3e45aff6cb85d96bec24258d50732a98aae5b08f7b22989d327688e910bc4a66ca964611a968e0f784b259f8ce241c96d21a684166d28d4e6c6849a127898a5a685361c3873a0f6829a5af842e274822e58d859216096ce59b8c7a1a99afd274db2a591869a11a8366274442f0f68536004813a58d859216096ce59b8c7a1a99afa10b49d30a683da06289d23de8aa63d28e864078e2617f5b2b0f780aa1a5841541cc4a65a384b259f83de33890723e4c67e10549d30b4818a3e491363e049b327489b22de50735a384b259f84a611a83de00b80b26c6849e5b0969a1c3889e30c8aae0f68e2a0a685fe4078f4a3e390720b481822324fa719f96a93d9cf663e95b0339c898a6c05b173318c6e3468bd2440914e4365b0f16696bd6c0caa62ab88ea5b05ad322988e969ec0ea2c7568b34685d2464cee644145eb33283d604f899a17a4ee7454900d17cc5365a383de154854e5b396360569aa117ad68a11e446b3b985ea11a870e18883de17c8c5e105803202a9ad6591969a18a96aa464967e1c996be4c5c8961f451930f785ea11a870e1888c5e10580326b5969a02a9646028962602c802e5a3849e33896ca139919117cc45a5b18ee617a846a0f796d217c969a4c596aa6b4864659f9a7a59145f311696c6306843e59b8c763b985ea11a86220f785f2179863a59180aa1058c5631896ca5b0889e69e967e5928cca1088bd23f991524375a7b1889a7a02a85ea11a870e0f7849e0539b4a35453173b985ea11a870e18892461888ee617a846a1c386ee1f352470f792453b9c5ea11a870e188968e0f784a63b9967e4c5969a10f845a59b964a5b18c766b496aa144851658996ca04f8cca3058de63f1847a1a88ffa1848f4a38e90ee44096d23288e626a55ad31c386221c596be1af86121838e3a0aa96d219196454c5cee659f84a617a846a179871a5aa851214596265b2813e3328fc759f843e116966e59296c631d84226c384793b9c40612985ea11a968e14084fa13f96ca5aa96261e493165a6862a3b9862e17996465b4843e1168fc659b96c631d84223058de63fd8d263d7cf5e443531717a846a1df870e188968e0f79ad20aa964619196d238e843e116861259b96c61a886be4c55ad317a846a1df870e188968e0f7860e1a8843e11686be59b96c64c5d6be31d8de61529b021744d074538fe117ac3d24c5446b6ca846a5a686225a3843e116966e5b18c763419ad210284066c584fa14084fe5aa96ca18a862e3058de659196d217a9b5a006889e2f384265b08fe233a8f4a6d7c98a4408d1d17acbca17a84223f88f4a402910217487a23465b5b5a3845a5b196ca37996aa10f966e31d9b5a1088fe23d29b396d6d68e11696c65b28de630596aa10f966e31d86a65af9b3a3d28fe24368bd23308cc65b39b5610980ca58d5b5711683de056858a24284a16ced00a6ce5b176b48d0611696c610f966e31d9b2a11a969a59f9b226c785ea3ff8f523f984260069b165b28c166975b1710f966e11696c631d9b2a6b4967e6c78ffe3d48fe6109801a00480024008f564388ffa3d2846a5a69b2217a840a34186225a3851614696aa589862a18b96465b49b166d4d6c26d3cace3a25b174028f7a3078bd23309b126c582560635b172628d3d6c4cdb66ce5ad3341845a5b1843e59b8c766ca846a5a686225a383de6d3802e00c806602880b210480aa58996c2591889e307862a18e96aa5b49b5259f9b166c49ad217a9002262899a3d596ca4388bd23308d4d6d4c29a5b08c1e2278c764648ce21278d4e1ce898a5af86a61088fe23f98f4a3d4907240888ca1808aa63898e81464d6c258996ca27a899a4645b4f341845a5b1843e59b8c766ca846a5a686225a383de1058bda3048c563188c5e5b296c25b48de62278e2a18b96aa697967e354814e12781ae1ce82225af85d61a99b034048422466cf563fa4d530f7841631896c231596ca5a3962627a899a4668d51697db42332900643acbd23d790e9341c6225a383de1298d06697967d341c4a611696c610f966e31d9b2a11a969a188968e0f79b4a34196ce6c084162f68c123158c62317849e5b296c25b484e2331889e38a96aa2f4873a43796be)) (q (ReplayFast.packedGroup 6 0x32e8d3d439c4020b3967e0f583de3f98f523ff91713f1cf8e59b4c2704d804e0b3964a59f83d610b85165b28cca11e8ffe3d48fe630986a23f14c2714596ca10082ce592966e59f842e0f7860e185870e3898e3a5b48c263e383d6109801a697467704d804e0b3964a59b967e0f5842e11a83de19d840246b845a5b18c76439912e5aa85165b28cca305847a3f190021a88f5618590e23898bd144bd0e619d840201382ce592967e0f583de44b91736c7870e1c59b3e183512f11696c60b3964a11a8676100842e5a38ffa3d2900a6c48dfa50650e759b845a5b18c7619d8402102813601582ce592967e0f5842e11a83de5a68fa65aa871a50384720d79aba3ff90022fb8f523d58fe6409842600585fe416ce2a39e96d13e9c45a5b184020b3964a59f83d610b846a5a3851214596265b28cca3798c1611e8ffa3d2900a44085d634781764c8467759b86763e3cc7611696c51a2ceea5b2467704d82ce59f83d610b964a19d870e11c8ffe3d48fe611a93c259b966258d81461a296463e996260b3967e0f5846a5a3888e59e46770b3964a19d963610b968e090828e48f4f473d1802519dc2ce59f842e11a93c25a381465898f8e5aa93c65a68676591836e4c34f8f10b846a4f0840e6ca96460d9930d354c42e11a93c20b3967e5a3867e19796aa4f1969917cc582037849a2fa8439121c55a1744483589842e11a968e58d828608b92410b3c42e5a383de10f845a59b96c60f48c760b3870e17c848633b8d5213e84fe5aa962612084a216385925af963621f80ca08b84263f8914e40285cd120cd5213f848633b905a10f966e120815a3e34d531218cee41682ce1c3845a5b1842e0f7849e00b814e354448710f966e0f4845a5b1842e5a396ce3748486100867e1a3865e5aa96d25a68c1a38a905a33896ca3858eea4699b15416c67e5aa82ce197969a1c496be1a296460a684021c3845a5b1843e59b8c760f4842e5a383de125849e312858a04d814e3f996360a196263d480ca08b917201d890b3d38025121c45a5b1968e5b38dd20b3870e10b846a0f784864f88e163158ce2105802e127448711696c65a396ce374843e59b82ce1c385f211a84fa14084fe5aa96ca4168e1658984865a687125af858a58d87bf0a1822e496448711a845a5b1968e37491ca3318c161c3843e59b83d210b83de121878621f9b165af8e261af8611121c45a5b18c1610b846a5a383de51a968a1bb8eea1848e3a5b442cf10f966e0b3969a19787be121890a1409059121c2ce5a6865e1ef845a5b1968e5b38dd211a8486140847e3859455121c45a5b1968e1ef96ce37482ce5a6865e10b846a0f793d24f8874638596aa315841602880aa589848659147bf0b3969a197845a5b1843e59b8c760f4842e11a968e33b87be58d80ca15384263f88f4a40290e616396be44b93d21d196aa21f85d236d8de65b28c56350512f58d846a5a384fe11f96260a1822e49450e724284fe3e347bf33b865e10f966e11a968e0f7815a164849a6a884fe1d696265af854a17ec29209592490b3c7be258843e59b845a5b18c760b38f4a3f88c4a24285024168cee13f85fa3e3505b5a3845a5b196ca379843e59b846a5b38e1615494193e3d62611a968e58d828608b854e49245fb10f966e1ef896211696c631d82ce3d28fe2312890a1408e225a3845a5b1843e59b87be2588c760b38f4a3f88c4a24285025b28de613e96aa13f840a17e86a65af846a3e39b565b48eea5254f8f58996aa591836e4ce490b10b846a5a383de69993c10b3c7be258843e59b85fa1a996be11696c610b846a5a383de0b3890a028814e1058bda315849a5b2858e3798e164f8496310f966e0f4846a1a3868a5b4964638a829a17f490b58996c610b846a35493d202a873a59196aa121c36e4c442cf44b843e59b85fa1a996be1a887be11696c60f4842e11a968e102840613e850213f84025aa96ca5898de630582ce5919b3a14d85f21538552121848a58d96ce24296d238a8eea17f8e720a58aa60bb45fb1ef845a5b1843e59b8c760f4842e11a968e0f785fa6c185f62ee8bca38a964600596d202a869e10a8c5e1058fe214084fe3d296ca589910237995211efc45a5b1843e59b8c760f4968e4088f523f987be5af854a1a984211efc43e59b845a5b18c764088f523f98c4a0f4968e0f787be1a8842225885f2153855202e884658d96ce0568cee082849a13f82911efc43e59b845a5b18c764088f523f98c4a4078f4a44090ee10b846a5a383de1ef85f215385521ce96365b396aa0568cee126840a14084fe10096ca5898de63058ca624382ce5919b565b48eea349898a2669af65b042cf4168f8e0a6836e01d82ce1ed832240ac87a1c247bf10f966e11696c631d90223d48fe6312901e3d2842e11a968e1ef96d21a3940e4f0873a14096aa5b28de66ce4f5b0e282091efc43e59b90223d48fe60f4845a5b18c7610980ca58d815a0068c4a40a8f5a439901e3d29102416900a) (ReplayFast.packedGroup 6 0x35496ca3ba9b023484d5300696561928082562959214396260db82d22a98aae5b089b223a4d03006965602083ce1928c360ff8fd644791323e58ffa3f8968e59f8bba11d847a31e801204f81425b3841e58996363408d525aa852641c8e721e682d1354c01a59580820f3864a30d83fe3f49136442851e5b28dee3b79a95340d5924f085a25af88020e49385309c01a59584a612a849e59f496300696562588bcf13484aa4f249631c3801a595964602083ce11d967e1d687465af96aa4a6887e0fc8fd244d905e0da87b51b1c01a59582aa591808200c804e3fe8fe259b968e0f38bb62f08422109801203296361b1870e1c6967e1d687465af96aa4a684d221f83fe3f38fd24549136403905e17485ce1ed87ba088836e5898d0206b850e5b2471b0f384aa11c46c700682aa59182ae0ac804e5a383ea1848bde2fb8e463908e3a5b486c65b2871a11946c73308cca1b1888f128967d1c6c01a595864a330958a564871a128967e33396ce3808dae2898b1e32f9ac22cd96c22ab94111c6c01a59580820f38bb60ff8fd244d8f823f391524038cc2564819259f8cce12a96ce11c85a25af88022018f0e0e4939d064c01a5958082162849e14396be129850a58996aa0db887e06485d22628db634f46c73328cc659f85925b3466b00696560f386a21b0842259b45fb19986c60ab861517acb362c745175b0846b006965618c863659196d210bc0ae33a440718883e200696565aa929a18986425a696d21b08e3a69c401b10f8019008c47a0088bd10b3d13643d40770d7835a018401b5a384065aa888e10196aa10b82ce59f966e592845a5b18c7601d8bba3d2900a5a385ce1748dd237996ce5b2846a146962617e822e006963616896bd11ac45a5b1968e10b82ce59f966e5928c7601d8bba3d2900a1748dd25b38de65b28cd63158db6350440710b82ce59f966e592845a5b18c7601d8bba3d2900a5a3846a101848337e85d111ac42e0b3967e59b964a11696c631d80762ee8f4a44090ee5a3851614496ca5898de630585ea3298d1e5b0890e2629af5101c71a10186be19a44075a388825af40771c6865e0b3964a10b846a5a380764f084825af840622193d5101c46a1c6865e01d842e11696c61bb93e66cc8eb25b440770b3967e33396ce33296ca2f3871a59b845a5b18c7659283d6145851a5aa962604f85fa00696be168963603296623f990e63d482960aa8f4e01d401b101871a197966e11696c631d801a0b3964a59f83d611a968e0f7871621f9b1e6c8967a3ff86a25918f520aa9a723f98c0210980ba01845fb589871a19782ce592846a17e968d1c6d66e11696c631d82ce592967e0f5846a5a68c263ff90023d48f563f99026108842659886a6004801658d96be2588bca33385fe5b3870e1c685a25aa8fa6354496359b969a0b3967e0f5964a11696c631d8c263ff8f523f984221a996be59896363fe8f4a402842e5a389623e385a25b38dd217485d622382563df4f8f100840a0b3964a59f83d659b845a5b18c765a68c263ff8f523f9842600580124008f56409846a3e996aa1c685fe3899059258cc264008f5640982ce592842e11a8f8e4f08d521c389613e3d66e0b3967e0f5964a11696c631d8c263ff8f523f984221a996be598963610980ba4458ffa3d2900a006842e5a385a25b38dd217485d635b887a08889fa083884e22396aa19f87cd309d66e11696c631d82ce592967e10b846a3098f8e1c3871a1c996aa5af867e4c544830b3967e0f78cca33396ca5b38c561204f8f0f5847611c8bca004801e1099ae217f4c270b3967e0f59b1e309871a04f8f7f5aa8512589448310585a202884812eec3d63f88ffa109801211e486f095962519dd1523df40770098076591401b21b86765a6801a013802e0b3964a59b967e0f583de116865e5b1841631d8bde10886a2185486f19d969a006813600b82ce592967e0f5842e0f78fe63d48ffe11e8cca5b28c56197841519dc01a04d802e0b3964a59f83d610b83de19d8fe63d48ffe11c847a1c68cca5aa96ca3158f9119dc1363f1801a19d802e0b3964a59b967e0f5842e11a968e0f7842210996621a886a600596365af81fe11685a25b196ce3748cce11e8ffa3ff90023d28f523d5900a44590261748d6a21e8ef221b870e17f896238a841631796d1006d66e3e382ce5928136006969a30990023d590263ff8f524458fe63fe8f4a43b900a19d966e59f83d610b846a5a3842210996621a886a600596365af81fe11685a25b196ce3748cce35a85d23bc887a21b870e17f8bba3cb8ca1309c2ce59f83d610b9b1e11e871a33296aa14596c9006c1360b3964a59b967e0f5842e3098fc600696ca14b8cca051847a58d8ed3400919a598401b3f18c265aa8402102867604d804e0b3964a59b967e0f5842e0f7958a56490e6108842659886a200696361838616055870e3b4876e2fd8e2638e847216896d240096ce3d58cce4388bd23068c325b196c226c9af6))) (q (q (ReplayFast.packedGroup 6 0x3f4914e45491363fe900e417840659f8542187c1421c644070069656134875a5af855621f86c617396ca088822e589850e06b41d71c386c20fa958a5648bee1828e4238e860610e96d200a80ea03980de2c79636061967e1d1875a1d984065af839e155837a4e34187006965630d83ce15084aa050847240091363f483f619296460cd82e1038c0ce1b0968e0fa801a59583ce03881861a2871e30984a259f861e2fb8e2638e843a5b4804202e80de1138c3618396365b1862219686fa05083f65aa8fca3f3914e4548ffa3e190da403871a00887165b396be6c4886636b837627e81d5187c1860fa86c21c784a259f8c260388612187865a01096aa10e819211386fa31a8c8e3f296c65b3914e3748cce444836e35a96be3bc88691c7c3ea2fa8bf610e8042187468b033868a10d87b51a2d68e03381861b080e20fa801a59583ce2fa8bee3238c8230986125b396c61c786221968dd2308967e0fd96aa0db8fca5af914e1658ffa58d81421a247b75a380ce1b080e20fa801a59583ce564844e5b18c221c7967e12a87225aa865a184860e3898e3a0ac82ae0aa96d2591808219283f23f28fce45391523fe90da40380225b3859a16796be0e79636050871a12087f21fa9395008ccce31b80211c8c01a59584aa1b083ea0648fca4538ffa1a2814258d9a8e16596ce5af8cce69d471f5b1968e03381861b080e20069656161858215f96ce5af8dd21c796aa134836d1c7d6c65a396ce37496360fa801a595865a184860e2fd8e3a0aa849e5b4964614285061928e161ef96250dbc19221f8fce3b985d1061c6c203883ea006965600f804e04d860e18786621968bee59196aa10e808213481923f28fd245391363fe8f821a2967e160814e58d96260db81851a2c01a59584d20f3847a1c68cce1c59b0e5b340e30fa8536038866b00f804e10e8bee18740e314d83ea038843a01080de18796362fd854222340e314d8bea32384a25b3854659f40cf5a383ea59b80ce14d854e592855215296365b396be0568cee1d684a1033d66e5a383ea00696560f3958a56480ce4538fca06496aa196866a17e83fa0198002001808a020807a5b0964658988a60aa82e20bb83360cb8ac61a28bde3918e420548b1e01888fe03888e226d8b7a1d2836218386be0e6468b0aa83ea00696560f39a7218686a21c38746107967e3f99b0a11c45fb196801a5958c365b48e3a17e466b0fa801a59584a613584aa136962659f96ca0539aed17ecc1239e419300696560f3877a13481925b4866638e85fa5b28c2e0fd83fa4a6808a5b08c5a2b38e8117ec3ea38e85fa199801a59583ce562959231382960fc83fa4a68c3a3089a725b096c61b288a602b8ace6b088e50a5cc4e0069656019808a020807a5b0964658988a62b389d1064c3ce30d86420fd40cf59b968e17883ea00696560f38fe23fe866a0a58622198865a19996465aa96d202084d20fc8fd244d910a1ed819259f87ba1c887161c7868a3b8801a59583ce02083f23f5911e44c8c36563958623a847a2f08bca33484221098e6e39c80ce3a58aaa1ad8b5a410915643248eb006965630d83ce004813e10996262f18c7639c96c62ab8c3e5b080a641c468b006965630d968e13496ca3ba8dee6a5419300696560f3968e5aa84d202083f23f491364428c360648cee338868a2f3419300696560f3968e5aa84d202083f23f491363e08fce454900e34096260db818658d815a12784a223a853216496be5b3887e31e85d21098dd200496c630f8191340c01a59583ce5a384d202083f23f5911e44c8fd244d910a3f391524038c36053849e128850e5b28eea2f3858e16496be58d887e03285ce10982222f08bc63488e722628aae06c80a65b04bcf5b296ce69f89633318d1923ac01a595968e5aa84d2020816a0db853206196361629659061c13a08b81851edc01a59583ce5a384d259180820fc8fd244d905e3f3915240396d23fe966e1c386c61ee96ca59f8ce21ed886f30f846519ad0623fe8fe20fa801a59583ce1a8866a1af841e31a8bb22f08c7a5af800200480ca5b3963621b83fa11e8fce59f915233b8592056900e128870e1d196aa21f85d22068db63bc8da921bc3ea006965612984d613484aa58996aa59f814e1d18592124429759b968e0fa801a595829618386162f78bf638e96d22f3801a5958c361c38ffa0f387ba59f875a1d196be5aa887e19083f63f38fd24549136403905e17485ce1b18db65b28d42143886d1eecffa3f8847611c8bc200484251edc70e1d696be21f85d21ed8db60db8d4214396251b1c70e00696560f39b4259f875a1d196be5aa887e3ba87b90a5cffa59b968e0fa801a59583ce013803201782960ac82ae0aa964602086c625886122f78bf63898e463908e3a5b48c3619283fe3f48fd644d911e4428f9644c8c26340849e35496aa14296ca23a8ede39c48eb006965630d958a5648aa62ab96c223988ea6b0898a5b18de63474d5300696561928c36) (ReplayFast.packedGroup 6 0x14596be14d83ce5b18c220a5901240291364538fd23fe83fa019800601e871a589967e141814e06b42972218481002c0225a6801a59586365b480265a385165af85360f386a617396c63088c761d0842244d8fe23f9910a45391523f290220fe800a022829618096c25b28bca11a8de616845cf008969a14596be1a9801a59586265aa86365b48632591862215682225a385365629592310888617396ca3a28e7a2b28e360959626147809e05481ad173cc2e37b87421749136404455b5a385165af888215640170069656008969a14596be1a9802614d83ce0fc8fca4538fe2407841e00585f5156c0265a385165af8536008969a00696560f3855a58d85fa59b859e16096ce59f8cce11d8ffe454900e17345fb1a985ce40491361ed874117bcc5a6d3455b009968e14596be14d80225a6801a595837a156900a4538ffa418881e2058ef61a996ce59b8586187967d156d68e14d85cd009d68e00985ee589801a595807a13583ce17e83fa308855917ed68e14596be008969a1c9967e009858258d85ee589822e04e801a595807a13585865b387125aa85363f38fd245491364038f82175818e36d9a7e374898a338850a5b18c3e35145ef14596be008969a1c9967e009858216183e61c496aa1c3968e006965621a87d25b29a7e3308c2e13685ee3f491364428d1e26285060a381b917bd68e006965614596be008969a1c9967e0f9870e21a96ca1368c2e1c496aa1f48cc2009858669f850614d83ce17e83f64418622454900e174887a1f3402714596be008969a1c9967e0f987125aa870e5a3853600696560f3966e1a9802658d85925b38c7a1088fe245391023f285ee589886a1f496ca3308c2e13685f917bc01a59580225a683ce135807a0fc83fa188863218d8c1230e96466d496d1009d68e006965659b80225a685165af86a61c496aa1c9967e1c385360f381c603285b61078cee3f88fe645391523f28f4e1ee83f217b87d2589807a04e83fa2ef80251f4c3e6053850612747bb0f9801a59584d6309814e58947b72ec83ce3fa8421199cfea3bd91364468d69145c0225a6801a59583ce145966e15f859a165968e59f96ce58d84aa33386c6400900644d906a3f4910e0fc862218c863659196d217e8c1230e9b5117ec0225a6801a59583f218d96d218c96460f383fa019808a0a596c25b29a7e33a85a32628d1d145c536008969a00696560f3851659f85fa5b28c2e33284c2168862218c863659196d219985e61d09136400847a00180120fe81d610747430f38fd23fa83fa000841d199c01a59584c230b83ce56295926d087ba400914e44d8fca3fa83fa0198002022807a109841e5b0962631a8c761a888a63168ace33a89d65b188e60bc89b60bb894a24d832e01682a638f45fb145967e00696561f486665aa85fa1d0873e1c3851659f8536008969a00696560f385a21ee863218d914e59196d23f287b60a583f9199c51659f80225a6801a595862612e85a117ec87e168862222587d5168c51659f801a59583f217e8fca58d914e16886665b3487f145967e00696561f4c4aa5a34517008969a00696560f9858e5a396ce31e8c4a3f8914e4408fca14584d613484da58996aa5b2873a21a45175b380225a6801a59583ce0fc862218996aa1ce88961f496ca69f8c2e3318d1e0fe898a02285151f4c50a1f443f300696560f383f20fd8066022808201e8c2e30d96c259196265b296d22768ce921acce2053850e12747f33b98fcd1c8cc821c847bf3138d4d1edc01a595958a56487b519ac1622de41c30fa866906ec1ba00b81c11edcc3a30b96c25b280ae26c8ce91d3cc8e33b89f610e472303784391c5cc5a39e466733386651b1ccce15c814211e45fb03285660f386c61098bb22f083f617e86891b1c3ce3f88fe645391523f28ffe0fd8bb61a2c1421598479199c56a31e8bb9182c89e26688c9181cb7a05489b606f45fb6ba8fc911cc02a08244070fa866638e86150dbd0d241f41d73418fc9064c9ba2778b79061c09e0b840e336e8961033c8fe01840235a383ea00696560f380ce1b080e21c381d614d836e59f84aa06181921c896aa113865a17e874e5b184063008e261828e3a5b484723f2914e3fe90da1c6802205096ce167963511cc01a59583ce56295920fd83fa1928066022807a59180625b096260548ac60bb4407006965612a85360fa83ce69c840659196ce020859e0fe96363f281424538ffa11c419300696562fb8c8e32096ce5b18c2210141871c3958a564802a01080ea03980de06496363908e3a1818b1e06196d10dbd68e03380e207585360069656161857e1d196ce5af96aa134836e374855b11396c5075c70e1b083ea0069656075819210e844e32396c65b38c22374840659f87461d696aa5af84d2156836d101c3ea00696560f384aa1518cce11d900244d8fd20fd83fa188808269c9645064c70e1b083ea006965600a803e01080de1859636188865a19996aa5b481923f28fce)) (q (ReplayFast.packedGroup 6 0x3109a8a43fcbee39e50f725e89f1439ce3639e50e305181ad437cece3c650db2be90d72c68339434c39e080c1fe080806111ec0de11e50cf2969aa9432cc626b448f723d8a85431cb1228e50c3217839142fc2fa0ca50bb02988e142dcb1a0e450af2df82c639a8ab142aceaa2178f19429c0f2256509b0348131425c856421508f04c908b01082e1421cece3c350832f18fb941fc09e06b4d7f04888d2254497f25f8d7e28a507b01382e13d1cf463f24ce73398a22261507723c8a0941ccc4e350431b04a8cba0a4828e25580a605181bd0c3c31a0c34bcb02981bd281cbca2814e8b0c2806139fce8a2f78e7d41bda6e1fc85dd41acc2269b50670c282b5418d19669b505f3aa8f0d416cc46238505305381bd413c0b23188415411c9aa2de503f024809a2b5430f0c38061008c3ea0084a372e98a350fecc3a0fe45f30f985f1038cc16038468b0f48689182cc2a182401f147801d1d3c3e61d3466f19b93f1107c3d2107447b0f89a8d109c3d210943d70f58479230c89e23048c722788c522fc89e22f48cb22788c92adca922ad43f70f383f5282cb9a2824ab32a48ab10dfcba20df4efb2e78ef9284cb9a2844a072e68a05283cb9a28343ff0f383fd40ed06e40e4f8b4358f893dbd1363db4bd34548bd1242d152242503345490753f3d1523f3502f45491053f0d1463f050274519141408d14640c4e2f4558e2d3f1d1563f1429f455829d407d15640b4fd34588fd1400d06a4484fff41a90fd3fed06a4204f734348f713fad11e4194f974478f953d1d14e3d14fe3453911138bd12a38b4bd34378bd12d6d0ce2d64fd34318b593f1d0ca2d64aef42f8aed3f0d0ba2bb4f8b4308aed0a7cf8a0a74fbf31d842b0f484293ebc3020e445fb2ea85f9205c3ea20547230f887211b1c3d61b145170f985153eac3e65964fa70fa9ad519ec67a6cc4fa30f890a53e7c3e66af4f932ea9aad3e3c3e66a844170f78415392ca9e3924f870f99a990adcaa20ad443b0f88439124c3e61244ae32a58ae12b5ca962b54adf2a58add261c8ae26148e322988e128bcba628b44a30f984a1125c3e6125449f0f9849d126c3e61264a332e98a3128acba628a4a3b2e98a393c6cbaa3c64f0b2ea8f093c4cbaa3c4461b0fa8619185c3ea185460f0fa860d184c3ea184439b2eb83990e3cbae0e343932eb83913c3cbaa3c34f172ea8f15239ce9e239486b0f988693dfc3e64fe4f6b2eb9a910e7cbae0e74f5707c835621383972eb839517ecea617e47b72eb87b5268cd1e6d6907924cd15e435908d187c8f2268893218790893d4cb32397884a366cd9a3ad4f4f07681e6018484b2cc8b8e2124f4b41b8fad3bacec22018ad90a5cbae21782953b9c1a201843f32ea83f139ccb160ce4e6f43590ad1c6c3e61c64e2b2ea8e2938fca922c882ca3998b822ac455b2a5855938acd923c445a32158baa1684e172eb85a1379cbae6a14b4f2e7904a41190d6451909a45a8a0e2d38ef9212ca920b0884936acb622d98769212ce5e2ac45ff2eb85fd0fcc84a0fc4d9f2878215366ccae44f4d533af8d231ad8d031ca8ceb4108cd34559051312d16240f4c373668bcd309d16242d8aed2f3ce9e3a98c0d2f2d16e2f1d1264254bbf29d89ed2eece966a04bb714e99bd2b6c5e66a74ad32eb88566a14ac72a78b7928dca6a28d4aab2eb8aa92abcb0e2c68aab2099a8527dd06e3f049d34519045258d1463e7494b2ea883e3c38b760e449373b28ec630348eb02782e201381bd239ca9e3b18e4915cc572677488f2ea8ece2158f19220ca962e48ad921fca962b648472a58ad1205c2aa18347fb2ea88623648f151f4cd9a3678c0d1f3cc423a147bb35e8d8630347b70d481da0e3474341b904d1c6cce21264713179864d187d156421460345190a917fc8460c59a8517ecc7e3c245f74358fbd173d1563ea45a30c09a850fec08a0fe455b2e488ce2b545170538586698447703e8fe24538f6911acc963248b1d108ccee36a43f33b382973aa8f0d009cc1a3ac8ca1008c40638e805e303401f27781bd001c0225a6801a59583ce56295925a3802600184a612a84da13584d259f96ca58996aa0f98ce221a814e6a687560648016591808218c829a00783fe3f2914e40785fe38a87be5b4401f564958a5a3801a595800613696ca12a967e13496aa12983e63389a9a135962621a87560648c12353401702781bd001c0265a38536008969a00696560f3855a001801659b83f23f2914e3fe901e10885fe007871a0a54423001968e006965610896c60fc8fd244d910a3f391524038fca45391124078ffa005966e00985165af8536008969a0f38bca2f1847659f85865b38dd235a85d21fe9b0611a9645120c69239e446b001801659b855a08880265a3853600696560f3847659f858258d822e589809e05381ae06c850e26296ca30b8d1d108c006005844e59b429759f85826be400b4358fa1001c00a59b844e008969a006965618996aa1568222009968e) (ReplayFast.packedGroup 6 0x13834e0e4889620d986e612843a1288792608983614e94412c9c34e4194b231c180c64a7480765f84aa66e46530d287923af8d01031c6ee201870603186522c883a21d0d2fa3c792f5194c3a24b892ce4b68e3e1d086512c8c6fa39f8ece20a870620180c649286ee0e892e24b392f646982ca61d880e3cd8f124ae8d924bb48071c180c61c4c3a24bc40c749287061be86ee03190421c48b2222593b652f95562c98e7e55b8e6a42b83ba61d90b24a3903a201933a2ab95712c8c0c64ed86ee03187122c88899201c80620494e63d1943d2c8c7e620f882652f95720be8cea539471303187064bc40c71c186ee0318b221c4883e20a93ae0af8e6638f90b240e93a61e3864e17993a11c4c6ee1c180c62c882be225924a21e8c262098c723998b8238f90b23a4903a3d287124c582be0d1878e0dc983e19583ba01e84d637e8c2241b4c7352d91ae5374c274ef8b573c793b92c8cb2220992a52c8d2e23998e3e0b292ce42c92da40e8b21259ce6638f82ca1e385e639b40c71c1924a1be86ee226877a2598e6638f82ca42c903a19380c63098b5631c4caf13584f26114c734b385e64b64c27031889a1de86ee1be8706492896639982ca38f90b240e864e4b385e63ad92d9031c89a1de86ee1be870649289660b28e6638f90b240e865632b913e3d990a22a493124ad8e960be90be44383ba01b8c2239f95be61288a23098dfa31c80c64b5cca603e92bf3dc90f90c6ca7a0c64b571de82ca3998e3e42c903a1958f4a2e087c62ab8e7e4e293ba2d598494adc89a1de86ee1be870649289660b28e6638f90b240e8656180915a3d28b8245293a22ab83ba4ad4aaf3b38aae3c352b71de887a52683460dc807a39f94c21f7984a3cd8ebe1298eee418c5de30b9062404496725992b35578f1e55651af0be8eea557496739f89663b38f0e2ab93ad259cbaa4b882be4eb94b655694de4e58ab63988b8e0d191ae3af985a56f95b656e90222d686121838966391834e2de52ab2878a854a8c08e06c526725a8a0d490c3ba499520b4a28f2a4a552071028bcd420cb6e3c45043410936e0b192a1410c2be0b292e53a2c3123a24fb32098f8b1f188993d1c3563a6c1f20e54ceb3a685e633a4d03179880234086513adc2ca2e08e661bb870638f90b23d2903a49286fa39f8eb61de88961f186566128f463c792b62d5d2421358b560dc4f4761d92aa4bf92d64ac83563bd881212a839661f92be16498353add86e1eb92aa366c8262264b7f20d81f20e6494b2be8afe2524b23179878e1934ab72d98b6220f90b62acc83e3c34a033648e1123bce963d447132c88d9a2ac46530bf93c917dc1d2420837d0a7c59e5e941cf39a9875002c2fe2e88e9623987061be8a920028b7e3978ab23cd90a21808fb230988ee07394524b094863af834a20088a22d6837e0eb94762598a02071925629e8a2e51f41cf3a58e5e2df8ab232b913e3ad8c9e42c8f6640e8f361c191ae4b691da47794e222890be53692ea03c8a7a3878e222558c521ee400b2a482fe2e88e9652392064bd920a53a8e66179834a2008bba6869042412883a4078cae0a7800a17d8f8a51087121948ab642f837e07383fa01c80c63d153cb2008bb94f1cb7e3978ab242c93a64e6903a46b4e6f39b864d4f0d76a12f99794e7d1963e0539753785e652d538f11b98a665984d65cf538732e8a7a255533b52291ae53953233988e5e52047331cc931753a8f1e53b47331cc914b5308f1e53147334c4914a523955a3998a923a592f655d93ba0be88061cc514b4c48f1e524955e4be8e6246b8e6e42b4e2f38b9316452996213a97314c5c4aa13584d25ce514b12e84be5d54e2f38b98be5c184c66264e2f38b970213798a144ec4aa13684d26664f9b12e84c26764e2f12c84ae5c34c4b12a84d65d34ae702a8a673178415246d2fa4ef83ae4a54913299947d228ca9224490a242c8cae3098f6644f832a2468eb51ccc34a3b08b9e2ee85e6410904a31289d238b901e33485f63e2913a45a871219487320df88a23ad8efa1b183ce3088c726b249132a48ae62ad93160ca8f9a3d98c2645289114c5c91624a8c2644e8eb54c4cb222cc92e11c4c78a1c4530f1369a054a6cc564a652eb4e992da0eb92691d0c74242c529b1468415498d4863ca949121dcbae2ea8875494d2524a3525b39992613a4ce923a594c5494d2f20eb93b5492c7061be82e9490c7aa3988b222df8ab242c860240e915a19584da3bb523f4bd83ae4ee51cb143871940dc82211f876d122c48a3034e6f39b903546bc7921c451a73998e624ba51732bf8391458c2fa3bac5e62018e9a33aceea33a86b5457c5d2455db0a40342f33648f150bac2f200c82e9454ca760a1514f00b813117cc15a17c50834208a11451c14e126514320a91373648f91244c9123ad51333638a2944bc83a3688f1544ac9363c251270288415448cece1da511f20c89363c3511b3cd9405445cffa3f7511331488e1443ce963ad5107)))) (q (q (q (ReplayFast.packedGroup 6 0x135989d45cc09e0bb447b3238479253c94e118895145bcf123c58ea624d516b20f8f4d459c0a642bc14606c4fc72a08f1b3888a1e3844efb0f883de1194ec302a8ae13adcb6645c8add358c0aa02c8ad5356cbe600d8c060b88e7a21f4b9f10e8ea63238f192d3c11e11980a20a44b4729690ad2bbcda23e44a8b38e8a733138e7902bc84602b887d291c6123918e423c34a0739e8c5a2b540af02b82e1257ca7a32e895d258c46a10e49132a2855a2a146b72c5831228b898201845cf2dc839d156cb36156437b2cd895d0dac49a33b8ce238642b71be948a1c192c223782b62d3925604793360e8939a0da947a068829229d83790dac6fa00291c247182b61c192c22378b4e49593360e8939a1739416047948a1bb944e0da82921ad8a7a0deca12498436b26286fa00291c247182b61c192c22378b4e49593360e8939a173941604786ee51382fa5228e962cc819e02993de244828e0da81f651d947e0de94862918d0a16f8d4a67b49131ad8a0624445cf20d81f22df839617392fd0dac28e0a481c607d809e51f8b9a23c896a2908aee282836a42495b23f046b751d82fa3a58b3228f896251f8b9a23c896a281827e0718a0a4248fc22d186b65248a1320f88991adc8121ad4a073a5809e02982722818ad62d9839620f92e9281c19e4f793362e28afe3ad8aaa0e387e620f94520cf94921e58b9d258ca6a498883e07d839a0e5827e173cafe2d9838b02780a62b542b71be87064b086ee513948a3a58b321738b4e4958fc61f993360e8939a209883620f945250594923b082b609f828a04a8a3e51d838a51e86b651f8a6a49846b735888f225a8a063be438b29d92610adc7e60be91c647081c607981f6076838a0e1947e0188d623be916a45b89622748bc61ad85e20ad82ba0ca80f20a48a3e3568a1225a88f251e8a7251d4d5b28f8a0e2828d5a23c948629e94753f1c6fa1c192c247191c24cd83a24e68f4f0318f4d173c6fa1c192c24ad86fa1c192c2173945220991ad173c6fa17393361e6948d334ce8a0e3472f59c832660945cf1be87064b0929a4ce87e623786fa1c192c21bb944e0be948a3a593360e8939a20f882620d949251494163b08346173872e4988efa3558cd23588a6a51f4cd30a38462387472f459916a33489d21cb86ba14e85665f24b9f3b08b9e358896a3be91663348fc61cb959e15095e5173c3463b087e605a91c6470814607981f60e28386018947e3588efa45985ce334872a1cb85e211b82b64f782ba06983722e294792bbc96a29088f257d8a0a2f18aed4cec6fa1c192c24add1ae47191c203193120518062079929b4958b4f0ee9335237c6fa1c192c252286ee51391c6470800a22593360e883ba4e6925603188de2d38f4f3d393112d3c09e0298eb62b58b4e2ad94913adc19e4f781a251e802e2bf8b363798b7e0e69476514849250581f609c87fe11b947e29099a52d3cf1e52348df22586fa1c192c24cd83a24e680c60ee92561de86ee51382fa5228e9647191c2002929a4bf94164ad933a07181e607d81da3ad947e018811e0a48a3e4da83922bf8b1a23794923588b4e1ae841a5978326610853a60b48df2ad8ab22b5887e3b188de39e536b28f947e4ad91c64708b660cf8b760d594524da94923c48ab22be8e9e2b588d223788da1ee8a7d4dac2fa3588ec22d38efa1ae91661068cd2597872e0c9853a610533b09f811e4c44eb70768eb54c4c0c60e683960c49ab14bfc0c62df81f20c4839609f835204780614a6c0c649582e200b809202a827e0a481f25058eb64a652b720487fe5248aae5144eb707c92fe1f1948e3ad84a233c8f124ad52ff4bf84914a6d29a51492ff2ab92eb52392b73c794914a6c7fe4e393de14a948e47191c23c78f3652494863818d3634b924b2f38f15077c1de07a80613d4c11e04380613d1c0a24a6400b1be800a3d18f5246bd39a0e89335469c80e5fa4f5300286fa4928f4652294821bb944e5238f1e5248e5e0be8e961c1931247191c239f883e4cd82c23cd8f5256f948632783ba2288aae031925651d860e2268a7a23987de3888e1e34d87b942fc14608450af36389723878a2a32c8cb62c4912930dcf0e30d8f11419cece20a8f0d410cffe3f74f471be800a1c192c13adc1f20768f8d3a0ccba3874c7320983561da4b830d583952c8c90607b8a2d1cccbf63a0437b04a9385031c34e0c28391002c0c64dd80c600293690a7d116230400b031937a49286fa39f8e662c882c63ad88961de86ee1c180c62e08c724c490ae3c790b240e864e178829e4e9949a00287310a7d8764d0930a4df86a6203837a3e498220a793293adcb221be924a1bb87060318b8231c937a3c79346226882a4df4e6f20a889931cce7e0b18e664c48c7261b87924de4c731c38e6622598764d088024f193b92e0c0c61bb93422e080c631c88964d18aae33ad37a3c7937d31ccd9a4d14b832c882c6399924a1be86ee1c385e639f985a184860e0ab8bee2fd8042) (ReplayFast.packedGroup 6 0x2fb843933dccf61264d03002870907ac12a07a4b2f0ef8d011c7c83a38a46db33d9ac9070c6da15f875a070871e12848a32cb88a1498ca964984d5b0168d591adc30a1ad511f3aa911d187ca4218750c74318f15437c852437570f139970d235ca662358415351cc561008d456eac1fa2979ba725c8a31236c8da2b55ba327389ba28a5b9f40c90f16e6c85230d4ac73039ab62b15b973aa88323c54ce76da8ce56e4cc9e443513325c8a5a44c5b8f29a91316e2c8e61ee5b8700d805a0b85b8305481bd6dfcce63c35b7b4008ff56ddc47e1695b7307e8d9628d5b6f34e85316dacc5231388456d9c2fe0df5b5b04982916d5cce23e1502340890556d4c11e09f5b4f29d82916d2c10a6698289235c8d62b85b4729d82896d0c0420d848d3037820902dc8d240f838a35880b533ec6524d0448f25d848e33e5b3f1e7934d6ced02219347172b5871621f5b3329e8e214c8c3b24a74e6739993225234e6718893223999559261ccf626151372149135033c8aa033485b3aa885a0bc5b233aa8f096c7cc3e32f447759a80c211d5b172f98c0639e50ff34d8c5e14a4bd72f590fd6c4cbe23008e796c3c43a2408c8e28e4beb2f58be92a6cbf23008eae2a65b0b2f88bf232f5b0707e8a7d6c0c1466bec0d208250cb02c90c96bccce21285aef3818f092d6cfc22d65ae71628fa96b8c0aa6a35adf05182096b5caf22115ad30aa8619172cd0a172817a5d95acb05984a123fc8fe17a505b338849d250c9424165ac70aa86621855ac30aa87696afce363b6411723f81162565abb2f68bf639e5ab36a68a71417c8324175aaf3aa8f156aac4321695aa33138c522b85a9b2f78bf634f5a9333884956a3cc561055a8b05381b56a1c6022d65a8336581fa28c5a7f11f85a969dc15a16d5a7320a8f91699cd2e30353874e18e1123dc95a23d8955698cc5e39e5a5f2ea8ece6b1876d1cccbda1cc59ef00a802e082550f32c8cb624d54736348f9a65d546351c8e62397946151cd472399950d2a6c8aa2a68b1d669c196067806165ad5224c259072418a7d4ced33a64184da12a99b5641d9fe130997910dc43613984b266b443767a84ce65a40ef0c180ed07ac1ea23f8435633d6fa5bb84da5bd503b12c903939cd9ce674899267641072bd8e71040c102000810562bc84e379589f3aa8e9e185587f2dc838d340c3c648a43b74a983b6486434b0d28d01443cb3244355b30ea95b12abc8562ab4f9b12a8f9940dc7c640d4d7f2cd8d7d4f1c14e4f150c30c590c10fec3ce0fe460b01f86091d3c5861d3466f0fa866d60bc3022aa4ae71a78ae5339cea63a789361ee8f1117aca9617a415f2de815e339475f1d78b795fad1ca22657a74f485255b4d9ce5f4854266356cf29a96cb22b88aa44c56c7303965a48056c322499b95afd17e0e89185596cf364834983078898228b53e74f98d3e3368f09577c852421540f0568cee50355db576965a57784d2570565b12b9659576d5ee57184ba57651cb05391ca20888695a6d38a4ab83a24c7565700a803e06d55f3595969a13484ee57c569b57184e25744f7b0298c523de568f3628d82303567f05391c9392ce4a303567b57195f213095d93fec0ca3fe566b0f4966910dc43603b566f09e81ad597c3e61278bfa018565b12a95cd595d60a57b84da573564b0538491591c3be4a956373f68f7203d562703e95f73dc8fd9504c4b250455e74de8bae56fd3ba56ec3a24bd55b74ea95b30e892dd567ccca0f54beb2fa8d3d564c65e1da558f3318d1d562c22602f80f5561c1d6520555f0f09239548c3b60ea9229537c0c248d54db030842952dcf3a55d547f161947d526ccce0f55497374948731b8ca5520c0ca15e923731e8425488d2360e8922151fcba62ea8cee3238db151ecba62ea8cee31f8db151dc15a3e3546b3db9011515c4262bacca61accffe3fd41cf0b281cd1abc6b22ba86ad513c15a1608499062c07e2309ade062541b01b9a6d505d3da347541304f8cce15185d645583d54fec0ca4fe540f16484994fecc763fec54e1759b2e1094bb32ec8bc23474f7703e8ffa3dd4e9b20d8e994fcce3a18550af023826e42b53e73358d3d4f8c2a605580612e7c0de2e7482f0c5882e0e653df2ce811a0b783394f5d75662f84f267653d312584a205385314f2cce2315850235153c713f80a206f47134ed87124dd53af63584ea5da447311c81b14e6d39a66598f612a99d54e6d39a12b84d262b539b63384ba65c539733b91454e3d38e63d977e13599d54e3d38e5d884d25c5538f13a84de63353873638a82388536f011804a2f3536b4da936e64184e263a536f13484da68a536b63099e613b99c9195ce66195503b13999a9195ce3e0b290b240e86554ced8b664584b663552ff5c7991613998d54baccee12552c352294e617994bd4a6d29a4b099c212a98e14b0c4b613098b94adc04e0bb529b661995e136989d498c1520e281ad495d2565c284aa5d4525712f84b262e51af5cd995e)) (q (ReplayFast.packedGroup 6 0x42991e9198d18636a917e19883be479466336a86624634dab36a918e2e2982e48091e63cb921536ad18e1688b8b0b991dd1a7c8461a78ad51f0db120b88ae1198caaa2bf85fe20988a60178a921f08b8a1f088a62b788461988da92e2cb8a1a48ad52e2c40636a4a93229803a01782e26c48add223ca922234ad34258a932c68ad1120c6161dd42e748082e659691f90b9c63e47c98aa461917e0e883ba46391760b991ee2e2896a0d1917e2e6920e3af848247d86432a49a862124483483917e0e8848246342e746183461c388a62fe8056190920e12791a246a82e6120c482630cf1e48542e7461920e2e3917e00e8c020178be20b991f639d8e5e21282c242c98366128f4a12c8371120c8a63008be22ad894a21184822b551ab1e6879646a58ab1c1863d629c83e3eb4a0f664996e13498a9190ca760698641254c1ca283431721782960c589515d6c59e084551f54798c262984b25c453db3318c2e34693da506551f54784d612f9965547d75a12a973d35dcce25134d7335c8bc235d54b755c94b6547569b34d9a6558bc26224b8101502d686501c24258c540320d883e43ad44650f8f1e51043d30f48c7a43a53ff21881f26ee53ef0c098ad4fac1d65064a673588a65423c09242353cf0519a694c7d3da0fe52af01c962d447c8326ab8d86447456764997ca1599961467c33210b8959446c0c618399353bac39a0e58b1a2dd8ab12abd05627486ad291ceea4ab911a50091a246793fe5018f3a4fd82b61be86ee00293ea4c78aae29193ee50287fe4f3871e3648ce70bc8b625438e122be8ce5502c79217987de680531f50094063ce93f61c196993bad31e0ad87061bb8ee94abd4025028f1e5014eeb7168eea20996993bad2ae4fa93ee50282fa3ba5c5b20a883e50093ea4e293ee1949405446d11a500531f4fd94063ce94013baceea4c75c5730f8e023505c5302f892a03e92be32a465b1cd865a1845bd76f58215250c9c225046070298605713cc4642e5c4b2ce88452bacc7624a807230a970e59a8d0a2ba5c472e48ec1515cc76032945503fd0f243e82c63dc80fd710cc761ac409b026911170fdaba3535baf2fd8d4d1a6c69a39e596b1a68a65639cc3a231911744583f93b0c0b23b050ab4308b7642a54cf07c8f4e0e2903e09f50c7368908342090c5532c03e06c54bb53394ba53256df3688f11598c4e65ac5167270916558bcc1e6eb55870d58ece215876d0f5cc7a333856a0f5468b3419aea5988bc21a246b310986b2328556b30f8d3d542cb9223389e151bc3ea0f987754a0c23608a961d062c99a062525f1339899496d25e4969281518d462549950a39a946d557d62e09296dd496ce5e4964de30fc9bc64ba8f09373cde23739a3e36e9a41378da466938de26944f9b557913a3e69961557d8be63e84b6628482f07d882d548c3ba49354db4e483a24ae530301b94da0759a6d469c55235b4a0b07491a517dc8f217d49f727d8a0924cc9323bb509f3af879a0d187292e8c2962d2cb7643049f72e890924278fc227d8b493ccc5d2404919a520482312688221274ed3377802527aced21a2487f6a88ae221f89da2cd90b9191c99224888c10cecf320ce956a3ca951d190cd3a27a463f479920e3ce920118bd44250f8f3a50b43ff56183fd18ac62a54893520e9927518ac62a55793a918ad96a4c0462718a863e70f8642189985918ac62e18a990218e98d918ac62a19198e518bd7fe600862e6035c3f18f984e18d986d18fc64a18f86326834c2730993b570ed2fa70dd2f670ccf1e4bc491b246923f4a58f1e4a4491b2468f1e48f558f371958d70bcdc2563585f70b8082022985d70bd80202198ed57dc07257d80f92cfcc220ff43d710980120f549532dd839d044cb3e0338062044895170ac0d242f434f0d3838d0c1c306079838d709d21a0f092dd708c6be18343b70ed92dd707c05200d81b5706cc5a42e5c173108e79704c04201382113ccd5165588f3255c556b544833b3cb8f4255a42af18388160ab8339703d3b64ec8f2a4ef5c0b0a98361701d1de474920248391c6194918d57dd5f60fe5c031f18e6d6ffd37a6fecf364dc5bf705684a152ecf3652e5bf34ee9bef3cd93b16fac7fe3485be721583564218f922c6940e0e75be33c78f3655a5bdf05684912a8caa22a582ed5c3cc1e59a88c240c8fe50b1cc3a3f390320b183fd13ac4ea5c35a771259a7612740b72cd80b56f6ccf21274a072ce88832e48a062205bd728a8a3224182096f4c99a6f3c13a06353d7032854e10944eb6f384ea13484d65e044eb6f3976613a93d56f3c4ee13c84da5d5570f6f3970e5c184f64f5570f138970d6f3d8d25c684de63e5bcb20888421c25bc733c84953a1c2a60b84a9f2a58a9e3a15bc30ad87096efcb160e35bab3659ba92d2cb4a0df5bbb0c083996edcece3c2490b03f82c70b188c505bc89e3f98ff240c890a3dc88c205b80f96ecc06a305899a6ebc92a2305acb1d68f8d38ac60e1848042) (ReplayFast.packedGroup 6 0x41e40e705a8b623b199363b39ad22ce904a1f589520bd8b5211a80e654593aa19486f652840e71e68eca3b38b762da8baa0c090c23eb8f023bf886203994a250b85e668298c264c416b4128ece1f589520bd8b521e6834611a8ec62dd8b6e3ae8b625188e7e584960e05a90c21849a0e17994a105ac62a5458b8e5418f360b28e3e54490a242c86023f48f4a45683723bb816a33f898e2ef8871412c46a5194b533b3846a5348b523b394e22548ece41283220e891de4e991da49a943720f8ec63b28ece2dd8b6245a90c23a6894a0318eea226802a34080ae6fd87de66990fe39e526b0ee9269412cece1c192d93d8ceca2d8883a364834a4924cfb22a82c246a96463638a392d4c2f63cd8b512eec3a24b64b533b394e5254cece4d18b7650d89526298b524cd82f64dd8cfa4c24953254929d2d4c9524a786f250d49534cd83222d8943653589522d286af1ab8d01254d95a3b18e7a3048c4e3108c5a69882f63b3943653593461e4937620f846a3ae997e4dc8e223848a3e3558d8e4d88b4a18493420be85e63a587fe2ee9a163489a1263799be4128b5202284da41b8f62254597f4dd8f360bd595b3b18e7a3138c420bd93764ca8a026fe58e70eb9229535d4360bd8ece4d193764c28652529c6ee4d0543711a9351446d0c21c44aaf2dd8b620e480c62bf80ad1abc83e031894a02b434b6da91190bdd37a2dd82f60d298a6523846a3b394d61e387d60d286ae3b18eca3ae90aa18494a61799a0a63987e62189a9e2ab9435639c34a63982f50d2c2f611a948e0d2951962ada0a66e854615798a9446ce1240acc4631088452edcd3638442f70bd95bd222c3a24ee42f70bd8b7643087090bdd48e4bd8ece2dd8eba20f94ea55b878e0d18daa3a690c20e4944253082f61ff85e63a58d211abc6ae22292f52b6c52a291488b3c0888a2dd8fae523834b3b38eba1bc94ea4ee956e530878e0d2488b11a95191abcece53a8f02523846a3b18ece2dd951a36a83a24ee8e9a4308eea510861253088a211e85e61ff99822ed911911ac6ae5238f3a1ab9489039c46a03947a31488e2e29146b30328c7615386b11abc6ae3ce8ece21e87d61ab888a65693763b38ec62dd90c218487a23b28eba3ce902a3eb8f02218943e53994be4b08ada6828aaf6308aad656c6ae3ce995a65bc3aa4ed595b1ab8f3a4dd59372ce8715639cb763eb46af4de83aa1ab93b95fbd92615e99dd21bcc5621b46af1ab8ece53a46af4de8ece3b18b7643086125fb887a1f586ae17994c11abcb7643094c23b28ece3ae87ea2b69a024158f0221889d268286ae51098c315e856a62ad7ce6fd997d5fbc77e6cf50d321390d15f0c70221242d70c982d55d6c5826f7570f15785d5142c50a291453314c8a45526c03e3e35007323859a10e4dd3333949a3748c6e401900235a57032da8b063c2549b15194995b3cc764f5413704d818d5b2cc7632956c715494dd5a6c6825a654b752d95b254551f724a91f52a7c6862a756bf02f823a03e569b0278aa159bcc7a5209b7a35b44f712b9781131c4c613d9732132975513dc4f61339961131d76665d84c6676565b59684d613984b262c565b596971a12a9749596c4b613697012a7cc4e2a75647012805608254b752d95b23c795193c1cb123c18a293a9cea63a7969956cd4b63cb8f2655b487354f8f3a53e48672199b2221c47630fe874a68d475f1d8875d2cbcb2e4b792760ee93512cbcb2e709929d562d58a67d8dde67e558b36f8dca67c51230d5912151dc92a2315323051827228780de5d652173b39b9947dc0725c342c702082c50a7c08a0a751f301a95893bac83e3ba4eab02298e5378ceaa378464730a864521dcc3a21d414312d814147bccd6715465b1af8659459c27245951eb09b9b01474ce3270551c71639ac9261c50a6d54167059898533dc16633d51bb5b282c146ad6ce0b051a317085ba4fd48d72e488d5463c35e69751770699b6d257c12a25746971a580aa0b8487702288c9039c87610e80e669e50a70c093de3d34fa722583993dec08e4384f6760984be5bd4e5f023814e59b448722184850a7cc3a0a783f90dec0a63de89da0de91111d2cc2e69b41431508142567467319c874a0ac8fa536ad2920ee93792fcd28a4bb83ba4dc48db2e488d92c2cbae2de8b0a0e44b8b5fe96ee60284e62914b2b0f9802e015815a4c443536f784920d48395282cc2e50649f767098d218c984523bc8ee656855e5f048ef154854e5fb48a31649475212c84a56c93224d4484b4c296464ea46ff20981f62e046632188da208190810b0c2c246186620ea91e5198c6622e282c20dd920247c8bfa3008c0a0158bf22f8804a5b1832a0fc882a48391d247e86fe44d9b12471821e46e8e6228246635af82c10cad8c248342e70bf896a07488f22ca8a4227d42c30b991de4618daa45f918e48091f22e6920e19891f60b08e5e21290b23d983be4798b3222988aa17f8aaa4748afe0bd8e9623b88a20ca8c9e))) (q (q (ReplayFast.packedGroup 4 0x1ab872a21682f625483a23cd93b5216c0e620f846a3b18b4a2dd8b620e480c62ab8afe0c48bd639e9a62310871610e82e240f84651f9c7fe4e4472b0e893b11abc46a0398ec62dd8b621ca883e1f98b4a1ab894a0e483962c683123c58d8e0b09436084816a1c58d011f9c46a21687e634047fb0f883e616a47e7039872a1fe8afa19882c211a8b623568f611eecec63b287ba49246af3b180e61ca8b4a11a8b622f98e7a1ab47c3438802a42f472b2da846a34087e62da846a2548b520bd8ec63b3872a6f08efe0e893a23bf82be184879a179984e4e293b605a8e626f69a0e39e9a623138f991cac46a2da8b621f09bc22da846a2d489521ca82f51f9cb6a11a8b5225482f63b38b621f78cfe1f08eee1cacefe0e893a20af879a0d18eca3ae85e60be93b64628e623a5864e348901e1f987fe44f93924438d9232787293bfd2a61c486524b347c3017803a22987c13bbc46a2da9bc138fc896614472761d98361c99859263cbb62634cff00280e52efc02a4224bb70e883a64864b6b1bb80e5263d2a60ee92391cacbb649246031e6834617988021ca9b3a415446b1c180e50dcd56252e86524ec40e7039846a2dd83721a887090dcc84a43094a105ac02e) (ReplayFast.packedGroup 3 0x1f78c9e1c980e6073883a11a8ec62dd8b620e48aae2528e8a6988c4e1c5809e14a4c9f11a8b764308d01216c1ce2dd80e620e839520ccec63b287d24924727470846a45e82f62d480e611a9b8625481ce20e83e62f983ea3b182be39e872639891fd202c3a245e460317987fe38f984d073c46a21682ea3bb86ae0398b5225482f632781ce0e886024b286524b9460318094ba3cd92d1180c2ca39a8eba18041cf0e888324ae92e22028e7e0734c9f32786ae0bd8b7633f8b763cd90c24ed4cff43093b1327c46a340885b2168b6b1ab846a0bd8b4b4bb8f364bc485b254885a)) (q (ReplayFast.packedGroup 2 0x11a8711039ceee1ab846a2d482f603987d20dc8f361c4485b2168aaf0e89bed216cf364bb47d30bd895211a86ae0398b761f48f3644647d34ec83a24bb47271498f9a29141ff02b82e9039c1fe2dd81ce039883a42d8f1507fc0e6073883a2268ece21688a207381fe3b187260b087d2) (ReplayFast.packedGroup 1 0xbdc3e64718e49036c0da3d641cf12d823a150814245585d5039c2f625486ae07380e619883722ab8b690dcc1ce0398662)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14317174956040),(2,108737),(5,14041897835146),(6,14315832778760),(7,8353908593595524),(8,8636282449259699),(9,24754744513126),(29,6838640511356036),(38,16313948932745),(43,4403268670215762066),(45,15146926024837),(49,49888915),(51,7085755747341444),(54,6732192562617994),(56,12815647582245420),(57,66975412),(59,6977933679333511),(63,3330936772264372472836),(64,18151611834377),(65,26749511816),(68,984109663875323186975876),(69,15971962423431),(75,17004902058137),(77,4832754656851532292),(80,20493046666767),(84,8811378329066123),(87,2310156276534588028047),(89,27702433451),(90,24199113355),(91,713739135547895835644922884),(97,12389946041485),(98,1007151529888315349514),(100,4511953607518925965),(110,27425579149),(112,25682597543),(115,3948146684861961),(117,151333),(119,3500961728144154244),(122,13836142322311),(127,4403268665779235474),(128,3500961729889246852),(133,14179607584911),(134,16524007542981),(165,34291150495),(167,5232362018853),(171,3897666902407590536),(173,98868),(176,105667),(177,13832415303971349),(179,203625),(181,4974933053048885764),(185,572496128179279692062239),(186,28501422229),(188,17556547402927),(189,310080955790626680631388362378),(193,10947106513543),(195,6838365632402564),(197,34273574542),(198,16588827089041),(202,66684537),(206,66707648),(210,8495819702513877),(211,21380015758),(212,6697835918612127),(218,8493750723630730),(219,207685),(222,4277589541349825160),(223,10066995192540174),(226,15147331820165),(227,21381065870),(228,25543128214),(229,25543128206),(230,25543126158),(231,13078081645710),(237,13215385853976),(244,7335878853892539431),(245,10505161318356519),(252,66942647),(253,20079522633765),(254,39209687077),(255,2003120250418372100),(257,32931145362),(261,15692245060228),(263,20210785996294),(264,8953355323399339),(265,20217228447238),(266,20217230544390),(267,32936921749),(269,8317003665267213),(270,15829952974470),(284,3681070253720017546),(285,1894048284620624388),(286,32125832847),(288,1182827106078055689958546),(289,10703760611107372),(290,2236207379969595496098),(291,4511989757319149231),(292,12805221734026),(293,16105367754923),(294,16103756617354),(295,16105367230090),(296,16105367754378),(305,8316453928329261),(314,16243072505901),(317,2180107440857894114828),(322,31859234348),(325,16447085301389),(332,16243072505900),(342,28642218644),(345,3392699689545523247),(348,4294045636832810511),(360,34274623129),(370,8313147726518801),(371,13975596903566),(378,8670639898856598),(379,32935078037),(380,12530075127439),(381,520199608588817691063318),(382,34291176167),(383,49114783),(384,913061159662505250020884),(385,2309849960702234670221),(386,22279762250253),(387,12806297577106),(388,16655125670067),(389,16654588274322),(390,16655125145234),(391,850138279326084241416),(393,8597929985124405),(394,50412688),(395,50420782),(399,100032),(400,302808701339180123039216665),(401,11407237869474308),(404,4406369501080095),(405,4263158245247005),(406,32530856627),(409,5318195852086902318),(410,4511425704497862283),(411,16861685962389),(412,32932980379),(413,201485),(414,16860746438821),(418,26737793322511),(421,13010166950546),(422,16868812356261),(423,7755433906367141),(428,2165675699791482383),(429,1922197201079376878724),(433,20493313791503),(438,27295046827),(447,14250884808337),(452,41496696),(453,8529765377337492),(454,16309915047562),(455,17557084275375),(456,16036111404687),(457,16243074091068),(458,16513910192665),(459,5991532003873817),(460,32945055924),(464,34131210776),(466,20080728492548),(467,16448427742887),(471,4006951489216804523),(472,2697482941874087938564),(488,25277581452),(493,21380014731),(494,4602519489358691490),(495,16868142848172),(496,7259960962522765),(499,16868813678772),(505,6132946891992606),(508,156453),(510,31993716387),(513,3392981428391664165),(514,21917351453),(517,12806297577109),(520,8246431608559242),(523,14250883759761),(524,4602518591441034914),(529,16797136956100),(530,50412696),(534,8455127412568605),(537,4511986727751605406),(538,31858448013),(539,31869717640),(540,27430810188),(541,22276404709925),(543,8601302889474189),(544,8529490094680212),(546,21238921753),(547,34288006815),(552,32126883471),(559,11405519212284420),(560,11406618723912196),(561,11406619797654020),(562,11406619798702596),(564,6133578140294794),(565,3844292071432464516),(566,14872049166469),(567,50690612),(568,15695473642116),(569,34289608370),(570,7190004537305741),(571,4295741783590068783),(573,2217796243169519673480),(575,8670639898832007),(578,784631559498429036333632516),(580,8458914655447184),(582,17475993411705),(588,6003201149542381628),(589,8989294401258658),(592,16039741299332),(594,34282504863),(595,14871377054916),(597,15970888681608),(599,16590437715089),(600,2051487103508289498246),(601,4263158111562269),(607,16592989691590),(608,14321486209675),(609,31859234459),(611,21246320669),(616,5858627669931890732),(620,4511953607518947994),(628,215863),(634,3736558744915471),(637,4257672156356307504),(640,17555875025071),(641,8529282855940756),(642,20080728492553),(643,3753621256268700202),(644,34276210847),(650,16383207118022),(651,14321487285390),(652,16383207117966),(653,8495816743920270),(654,16383071587470),(657,88108),(661,27836912270),(665,4421283068725254309),(668,32946903732),(674,32945563827),(676,14872046561432),(678,8952115276639382),(679,32945579709),(680,28367202948),(682,25953123990),(684,17557085586079),(685,34283553439),(689,566865534806481813436712090),(692,66942623),(693,15147331848340),(694,16240656586796),(695,16796599290004),(696,16797136160916),(697,32928516757),(698,1967268544432590345),(699,17551299540655),(706,8811238468959898),(712,14321487258247),(713,23932512403),(714,25546276491),(715,50409616),(719,20080193718788),(720,14863981684881),(721,8988604113454242),(722,32252164632),(723,15970879480453),(725,21239755294),(726,295536007888346133676176406),(735,13286388870289),(736,25550470798),(738,4257461050132154388),(743,4602480794114018959),(744,66940575),(748,12814822678501420),(749,20438859293),(750,12802238987805),(751,24199113351),(753,217935),(754,14045259307658),(755,8989020060222626),(756,7083676930625537058),(757,64343732),(762,32274501324),(764,32252174448),(777,66665502),(781,4602483407068946082),(786,4401504215877573157),(796,8809381163263135),(802,204577),(810,24755147166280),(811,8313688345028621),(820,3500504126221522052),(825,1206522869371594757201570),(826,66646556),(829,27291900075),(830,8988603439733918),(832,28501960856),(833,199463),(840,577218187818277337052182),(849,8460567277824677),(850,32274487468),(852,591385287266886272693270),(854,7755433902163608),(856,15147331832453),(860,12886153900104750),(861,16309646347919),(863,14665218624645),(870,25953400479),(871,8423450695245967),(874,37812249),(883,4295746327954907708),(884,1164148172610763511306),(888,17548074113195),(889,25550470806),(901,25550470809),(906,6556824359492775),(907,12942121703469),(919,14385500985993),(921,28501406325),(923,34276210875),(924,4258729891902814256),(927,64334004),(928,32408969417),(929,12390349482628),(930,6836922120737924),(932,34139075191),(934,13286388872337),(937,4602378753078287010),(938,5782117832741),(941,4403303646150344340),(944,16797136145029),(948,24754743726694),(953,1894291770786889143430),(954,34276195982),(958,60901000),(959,3284190121668930072),(961,8989016565060799),(962,34291182830),(963,34291182782),(964,34291178686),(965,34290130110),(966,16593130200719),(972,1035019521535541005839),(977,31856872077),(979,6838846670840452),(980,6836920374334601),(981,25144671889),(983,208749),(985,3067664660862093844),(986,25543124622),(987,203529),(988,207625),(989,11439870881041412),(990,11839114910345),(991,27295045803),(993,16105769883291),(994,25953924781),(995,16448965138058),(996,34288008379),(997,204565),(998,8316453934626861),(999,17271987721866),(1000,13839371951271),(1001,13288267918478),(1002,16311526184591),(1003,25543128217),(1004,25953131167),(1007,20217633197574),(1008,7588219999861902358),(1009,2227092236094366883983),(1011,201509),(1016,199535),(1018,204607),(1022,2021204812185214991),(1023,208745),(1024,208751),(1025,16449638321798),(1032,161589),(1033,215929),(1034,16042431721685),(1035,201581),(1036,201541),(1037,8809381025897114),(1038,4258094769580038669),(1040,185125),(1041,2310120247737570400922),(1043,26488166565),(1044,14041903602308),(1046,16311525660298),(1047,34291155639),(1048,1034983492738251759620),(1049,34290107067),(1050,20080191621636),(1051,1034821363151666421764),(1052,16868546303148),(1053,11757088458445326),(1055,11839786261130),(1056,17555464748174),(1057,34290105531),(1059,7049264363806857),(1061,34290103967),(1062,7047339143139972),(1063,11056491107476509),(1065,3843905729190507153),(1066,34288004767),(1067,27417975433),(1070,15695473642125),(1071,7259957204163206),(1073,17551299534478),(1074,28507736741),(1075,8495681052187332),(1076,917867026478157557998724),(1077,17002741966984),(1078,33191962760),(1079,17556546614959),(1080,11839114910340),(1081,33752991924),(1082,66673710),(1085,8318657663932555),(1087,8636763336955020),(1089,16868545237172),(1092,16313948932740),(1093,43638872101),(1095,4602166747720937122),(1096,8985096865277087),(1097,15692245060237),(1098,4602343361617167522),(1099,17556538491567),(1100,17555867409094),(1101,34288793263),(1102,8316453904472613),(1104,17555863729839),(1105,16103756617357),(1106,34139075126),(1107,7047339142091398),(1108,8493540665006216),(1111,10527832438758444),(1112,4472477100292633),(1113,28103220877),(1114,4600510672747176580),(1115,8988400770710690),(1116,14592727393421),(1117,8493546444507281),(1123,4601426638418310795),(1124,187185),(1125,203557),(1126,203559),(1127,2263913103353794081429),(1128,13217237851665),(1129,3377775690885187002919),(1130,34288797329),(1131,3212555566740691498),(1134,34288804035),(1137,16449637537418),(1138,16312470165133),(1140,33216123572),(1146,11978432912009),(1147,32140284588),(1148,18145167022601),(1149,3699591022661129),(1153,4602378266265078434),(1154,17486997156368),(1157,8987709010697890),(1160,6766276462522896),(1165,20218436406790),(1167,34129113616),(1168,12526286289433),(1169,6556824359491749),(1172,21246320760),(1173,6274107029609003),(1174,14592726067728),(1175,3068225480511735821),(1176,2309849961116699009165),(1177,11759150178277902),(1178,12801165244953),(1184,9638992945679),(1185,8601373761398897),(1190,8315766739854381),(1192,14038137640073),(1194,8460701361315983),(1195,22279223282185),(1196,34146939476),(1197,14592727389828),(1199,185097),(1200,12806297546803),(1205,529875341137305143610372),(1210,16448965138603),(1215,4403828036941666852),(1216,1840990801943611913),(1219,2180108774565633874469),(1220,6838846670838916),(1221,34140123706),(1223,49007581221),(1224,16452050296461),(1230,8601227446249517),(1242,8316593789500461),(1243,17556679805063),(1249,4602167302579916944),(1251,8175715634696237),(1253,16447354001037),(1254,8175716446294061),(1255,150285),(1259,4401293109648187437),(1264,4401504215877311013),(1265,27425327757),(1266,16524537583269),(1267,14038809517709),(1268,4259644135578359460),(1269,20217229233679),(1270,2237733707352918537),(1271,14657823253125),(1272,3500503850672786564),(1273,8988952148429004),(1274,20285678963209),(1275,25144671897),(1276,16860746704530),(1278,2021310365301481487),(1279,17546996429457),(1280,25954172462),(1281,3391712454533980680),(1282,6624438387745288),(1283,32123213455),(1284,3948284123815949),(1285,5282166917628467244),(1286,20079520533001),(1299,16103487917711),(1301,2021313873754738191),(1306,156425),(1307,17205419656858),(1308,4258024414541537325),(1309,5840366359381545476),(1310,16455286217899),(1311,32136582823),(1312,39489129999),(1313,12674085459118152),(1317,12674015933009969),(1318,16448965138055),(1321,50621468),(1325,130240),(1330,14038137638532),(1331,1040916718497013514714769),(1334,11978435222557),(1335,20218436406793),(1346,8318177032639689),(1347,8989295878964386),(1351,6696735056362541),(1352,11976528378393),(1367,5005819829559822),(1370,16524545479372),(1374,32242981481),(1377,17548748608671),(1378,16386971722288),(1379,6561154026617987628),(1380,4510297602475248282),(1383,10492439491008010),(1388,66682945),(1389,13215385813021),(1390,20433616413),(1391,21246310429),(1398,15349720893485),(1399,34290103983),(1401,58536060),(1404,16247776430125),(1405,1299467442984063494),(1417,10313970974198788),(1419,18156055965705),(1421,10310672439315460),(1422,4401293662086260232),(1426,12805221734029),(1429,14041896524423),(1430,8315216172442157),(1431,3356741605425482884),(1432,2180107296821870860808),(1434,20217631100425),(1435,2021525393109437967),(1438,8318859116306477),(1439,31855302285),(1442,586608428849825266818092),(1443,4367980327575576226),(1446,28369562253),(1455,9293628614382084),(1456,12943169452082),(1457,20218437193225),(1458,12674084652486695),(1459,20217631886863),(1460,3537448471198988335),(1463,17557075360943),(1472,66968787),(1475,5480325431006601231),(1494,12804953034383),(1513,4259644135578360484),(1520,50424478),(1530,16312469378701),(1531,4294052922708221455),(1547,25953123993),(1559,6909078241572869),(1567,27287956622),(1575,17556665624210),(1578,1126084885243068006032431),(1579,25144671894),(1587,4257178474545162252),(1593,19335493657),(1601,8458639104904839),(1626,16861684124292),(1627,21237891613),(1641,3500891359399975558),(1659,11978433175173),(1688,32946874533),(1692,34288009915),(1693,4295673070035752614),(1695,8386962402400934),(1696,8493755160682129),(1698,7189454645172868),(1699,16310720350852),(1700,16311526185131),(1701,6561611630827821099),(1702,32677944012),(1704,16317309627028),(1705,3429361804456779272),(1706,13081308386446),(1708,16868546287796),(1709,8847113526539938),(1710,64345780),(1711,17488500085946),(1712,4510297602468162195),(1713,32528492181),(1715,11841933744778),(1717,16797540657860),(1718,203589),(1719,6132957785692806),(1720,16310720350869),(1721,16312200418959),(1722,199467),(1723,8989227832695505),(1724,16311526184586),(1725,27432946341),(1726,6132957785691273),(1727,10387094950403088),(1729,4330823221704991375),(1730,32273436867),(1731,3736100264967216262),(1733,64317603),(1734,15693453019780),(1735,16524545215688),(1737,32943204531),(1738,15693453019797),(1739,156455),(1740,16593130197649),(1741,10387094950403116),(1744,12803069777031),(1745,16588946611340),(1746,984044684813380163542153),(1747,16588946610312),(1748,19498866821),(1750,27957469836),(1751,6996807129196185644),(1752,4241209726855632538),(1753,10066998415078414),(1754,16317309628629),(1756,16589228957329),(1757,6697904772566158),(1758,188199),(1759,4602484304986602658),(1760,2309849960703174187652),(1761,24201998485),(1762,2356363878522562372770),(1763,8988604112669841),(1764,13245351814262297),(1765,34288009911),(1767,185157),(1768,8390194910039181),(1769,16383207119502),(1770,16589230792337),(1771,16730702321836),(1772,11407241090701833),(1773,34290130107),(1775,26751087758),(1776,24474890292),(1777,17273598859435),(1778,13150566047384),(1779,4830535838628321796),(1780,2473829706062095981060),(1781,2198916658883004014218),(1782,17273598334602),(1784,34154281593),(1785,17548610459295),(1786,577218151754020396217366),(1788,32253735454),(1789,16105367754383),(1791,62976540),(1792,34276210349),(1793,13425310263454),(1794,12803069782666),(1795,34154298398),(1796,14179604701327),(1798,16863704746637),(1799,14041901506701),(1800,13150431831698),(1802,7259957204163209),(1803,6561154026619312172),(1804,20434450968),(1805,39910936),(1806,66662424),(1807,8636488332961964),(1808,2165675699790695942),(1809,16796194523781),(1810,16797136160921),(1811,16039071025805),(1812,1108825956158499721732)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26726,get4 s26726 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26726 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6b814e052876d299cb3a4138a667124ccf5c686365db4c370ab81720609271044cc360444b230699b4525cd3be3c793b50efca720c142af0ef82ad057cbae05743b310084650eac9722978b220ec43035a199d224899cd0abc2ae0c083aa3ce93b9259c356434479f33380c231e856a193c4266de8d690f0c1ba2e492610abd19e0ab864e42742af47f87020c08f3a52383c249583023ce889253083021e7887a25985e655681262ce82ae1f599b946cca9623f99062c743c30c083c246c52570c08f3a53a51ff168909d476cf423ce956546ccf3a4a451a72b48849467c3023ce92f5430c1a66d3467f6d2828d12fcece425888e41583f2215835612f91da3a78d7a11e90b61f4867d3b5cc7a469448f3b5848d429cc1e51d506b3b391b13dec5064954f3301b9069358c26e3de464701c864530dcb3a4b5494302989412abcd8635e8d8e0b08c0d05bc06a05b40ff02080fd0cdc3364674a9b1538f311a6cc5e1a64a0f308945525ecc4e70f487761883665df485f27f857a59b481721888311fac1f24b294cd1e0c3060b843b321d82850c0c3c20c0411329b811254243032ab83b2555928e0c0996e47f920221e90a621794b50c0d96e2ab83b2555830253987822ce887a1c08c364b087d620596c10c0c30265b43070e28d6214a430317f87ea65b90c23bc8aae2838b3a2eb83020d587b630d8a9a0c193de0b691fe018411325e855a2338a6e0b68111430caae55c85a265b4ea73638a6a6ed8ea63864a0f0ec955519fd46e19f8cb643046eb22a88ae283464f1ba864d30dc3022d0483320c8c354b8c2c229a84e14b5c2de2364f6b1618db1260dc123da484f0d5884e51b90d1041c98204152d34f487254b2c3e20f985a54adcafa1b7525f0b081dd0d3c34e04143b30ec909f21e95b1408c03e10e479f1e0879e51447f732e9b310ecc3b21fac3c24a343b30ec996e1fd864f03982950ecd96e1fd8aae4ff85a21fa83b253992c2522956e19390224274e6b39a956d1fdc7022ab47eb1fa949e1fd9429048c12211947ef03486ad1fac7ee1fa941d476c7ca56145735f2857265851bf5fb97c916cc86216c51b321591730d587753f4cf8e2288fd1445c9ae2728b7933ec8ae33e4deb37a99d1193c2ca39a864d42dcd3632d8e21415c8562e04fa729a9a813cbc83a5b74ee700a94c928ecb6e2dc876928dc0e64174a3355595523cd95591eec7ba6df4a0f28e82c121dc19a3b9467f119867e564482f6f995851dcc1661d746030598b7913bd11621d42831858625046c3ea0f78625041c1f629a86fe04184ee07d90b629a86020b88119041c4ee07d90b629a83020e38b724158106180828e0cc811b0f78c062f983ea39e8626470410704693de0a0917204144ef07d90b629a86b613b86021bfc28e02382891adcd8e1ad44ef13b92124788f2e47f44ef07d90b629a828e0a2808e18086b636384ed1adc1f629a8a3228d8b726ef460307d80621ad987e2c844ef07d84ee0c08fa513bca6a07d828a0a3808e0b88d9620b86fe183877a46091c245e84ee50991be45891b113bd1da0af860247344df2d98771134c4de13b84d2135978913bd3ae67844df64098d6137971d12ec4aa66844af28384ae12e84ed12bc4ae63c4eaf38c8ead495c14e005524b19299c538fd6ee38f97f948ed70a62e84e663851af49591ad488d79a18e976d477c92a3064f5b3bb8f59463c6fa3d151571539155456dafe59a51576bf96cd306c0c231d92d51accc1a3ac86b1201d15618c8805455d83e12a982944fcf52119513b667855e5f1512301c9c5142dc8ae42d511b3818291443d6766678f9b5b1991d28ad6225e196c65ca44af28384ae63244ef66484aa67444e322a88ae28a82c1132cf9a13b84ca12b84e262c44cb63484ca62644ef3e6913a13b9471131c4c62914a2f22a88ae0b08a6a28b50a305390a128bca2a5038d9633d8a2d43dd3c609f50c332c8c0d42dc8aa41582c113dcd960b0968d131c4c642d90c212c84f5430d0b666684de5d250b713884e612d973942cc04e00c81bd3b1cec65fe50a302381bd422c54e647507b5369329415ca6a28b4bbb2ee93a5412d3be0e8937d0bbc03601682ed40fc3a24be42030809311407c1f26d443b759683b53f4c1620e34f63139995d3d6d83260984e65bc4f4b65e974e13999b53bbceee12c84ce6114eef5bd84b65be44c329988450edc3b613084f249744c35c184c25cc4ecb5c784b262d4ec72da84b66024ebb013803206b4e4b00b92b538fc4b25fd4cff3179125327c4c26114b6b60c982613697f52d4cb6e3c08a391dfcb9243d44bf3b39b7d0f1cece1dd43b759698d265d84be5d943b30ec879e1df93490ecd33e1e094590ebc3b60ec83c60eb93a90f1c3b60f183b10d7c49a33d84960d78b792abd2f20ef93750e7c4964638499057c15e0e743b30ed92220ec9239254c85644847d316480d228782761abc15a08446630c980f511dc56a11ac06a11d437350b943a3d0943d) (ReplayFast.packedGroup 6 0x57f9a3630e852665396c60f48fe627e9032230891624987c25b18fee3fa85520718a4613a814e16286664da8cc225b8d5e221849e41d870e424881e20682fe1aa8fc1149d75a51388d20d59b610b5c07626284ea27089ae27281a60b184a64d58d650b1c4a64d5872613a814e0b595ce57298fa63b8cc630a8d1e4408f5e341901a5b192ca121988e5ec82c663a42d712993561c984ea053806e1d88fca3f78fce3418f5e40396c64b284864e980e2580960a6539a2a0b1c8d2160875e03fc38614940e330b958d01dc4ea1c982d60388a4603f84e237382c667498be67699de675892e01b8c2e36e90f243e90323dc864667380a66a2822230680fa4eb80be01d97c90b1cdce13894860b198fa63d98f23318c1631b892e52590ee43c8d063f890325b186464eb98ee02980765ec855e27f8d6d01dc3e65d6944e17c80de01d8cf21b086ce1da42c701b84da6909a4a099892e308949630690f243e93ae3f38f722cf96be18893de51385f21b09a066ae863669540ff1c984ea05380fe62f99da67799d601b8c2e06e82725f280be0b1866243e42c731b8dba3b4890e24a853267840ff2918e121c984ea053935652180fe63d93d25ec81022f298ed03fca4613a87261369a4a3088c6e03f97de08e855e0409a3622485da40482ce52580262439c1a695410324a92bd03fcc22136806e09c9a8a02780a66199a3624a949643c90fa03f90320b18f7203088c604093ae2a985c616e85820029431038c2d612987f24d580e22929a526919a4e63f8c2e282826624b806e3f68fde3f3906e3068f723ff900e221995203e8ca61759a2e02e8c6a14d86ce10e4a4b4d584a629298fa63d98f2305826624b94963ff901a4d24a4b4d584a650d9a42692892e3088f324109495234c58223440e30b584a603887f313a98be67699de675958a30b93da2828ede3f799e23ff8dba243892a14cdc1a67340e312982d613a935614c80e26949a4e63f8c1629240e34d580e263e97de69292ca1fc8f31038d356331919263d97b23058c6e15792ca404900a40382ce3f8902e3288d6a3c780e1464d35630b8a0a3f78fce3ff900e4b297da4648dba243892a70697d1359da524d698fd292c06e509453313a82724d582d6384825e48b42d71c984ea05382d638685322928d6667499da6778dc24d74d6713a82d614c8a4a29180c2386935652196c63fc8f7250784da33198f22178d665ec541f69098fa099806e03e890e2489c4e68d4d671548a461c98cc6199932d292c0c238684ea12993fe67498be67699de370806e2828cc630b93da31e8fca3f68fde3f8836e3dc8f5e1919c2e6739c4e24380fa2928d663c795614ffc0c24d593fe6949a4663f826601b8a0a3f6836e3dc864603e9a3a2439c4d4ffd6c61548fe63418fce40285d609998f22829a4114cc53211399254d7c1be4d780a626499cd14cc5324ff4dc7099823a5f54533129935613a82d6113988e653994601b8c2e099941d13ac4ea14c42d71c9814e37180c251d98be677806e0b5947151dcdc6250945a4d5947623b548769484da63f5477250945a4f454734f497ca51bd4823fc86633dc81ba0058222198983d199cc7a14d858a53786664da54630f99ab66f64ed74d593d223bc41a3b597de23b9a5208e8e765204ed729184da63f97b25b1855208e8e77341900a35cc89217643d329187260f49a525b185523b58ff633090021268d721628ef64da43d313698fe3318ed50b5c942129945a62f99ce67699de01b876230b889e36f8cc63f58fde0f48f963d78e264d98c4239e8e7618886922a982d660f545b129946237b84a6516946369498fa5b1806e0758761516c4a650d98ee63f8c2a3318c7a5b185523f98ff6341902e400900a515cd1a511cd6a3c985d150dc4a64d6542b221854a1744dc737193ff291844e4ebd3ae6234dc74ff84a601b844e649994e6548dc630b9427097941f224906d4d5cdee3769a51170d22e4cb85c24d553ff113988d4f7d7ca13697dd4f4c27206e53af64984da65353a75f497ca5f897de30e958d4e2c3fa1fc84854d9d9da67799e23318ede34651935f791923b797e54d6ca0a3f3900e097934b22485dd464d7e24f697dd283c91e2834ffb08b93f937ccdf2091854e3fe85d64648bb14cfc4da30b9c2e15491024428d0646592360008749498dba649853273238cee28788a211e83f236c531b4ab9b9e36e530726892ad4afc07230796be4af94954b9c6d62c752d7264829d3ddc0723dd86453f1c2723f18a8d3b5d6c66de8ed54b2c23a5c34dbb36e948549ccc5242e526327f9365495d3264d681d24c151ff072935a05e9319298c0d202390be2989099401d49a4014b533638b523c2519f53b94c61ff9445434c83a2264ec733886da19ac66a128452714997a61b69b61327cbde2fd8d412dacec62da84aa3274a3b0b88e866b0497725d8f7e2088a39427c09e0249b4d2d5d09e0c883a22d58711427c3a24ef4b3b12987dd1dbcbde6eb414b)) (q (ReplayFast.packedGroup 6 0x363889e115823a48a4bd325b800e2328bd24ca843e116885e09c8e212f4c00e25b88ca0288b3e1578d7a363843e11686fa38880e64ca885e4388d9e42f840a4db8ab125bc55e2cf896e0034bcb2e490292cfd3524dd8f3a4de42f70f980e60bd4b1f073991d2bdc3f22284abb2268a4b20a88a1285c83a50e49ff20e92d127ecf36546496f43489271c98cee39b92d123fcdee37f9a410c4cdee37e9a49045ccee16486ae2468db20c481162eb8c8623f90c9245c91668c491b1648d9d245d7d24fe9941234d77608b97d1232c4fe4e548c700286fa235407701d98f50bdcd8e0b08d8635e8bce0bd87b9230c65e1a39b890a7c29e49d48b7378874d227c2c20f7940e481821642588a1217c85e5f1853a5ef488708b854e5ca485f1509089207d6321509675206c26609397791b7c6de3a884f51fcc58e22647cf5ec97ce18c97a11dac75e226474b24692511b3cdc65aa824658c46c35b398f51aad88e5ec98f61ac9901040ccee3238f69003c00e04099da6778dbe4dc464f54491da558400f003845a384452f31e864d02cc0a202c89f1040c52e040466701a80f9198d786154972917ccaf62be85c73269129170c15a2344527149995215397e1157ccea4dd45472d89ab633c9abe2b8452f116800d0ffd6225ac899a5a9401b588825a006423b08e962208b9631036cba60568a1a16283fe0368aba2c744c714b84c5121d662588445348f928d08ec23a09396e510bc24e5ad43ff2e9858a285875e6fd410338481010f5d5626f895650f3d6765ad966614e85d2404900a4669aea0f542c75b185526cd429f4a48f3a4a341c35ac8ede5ae414b097940503fd6765ac814258c40e344e854615097e1020d9965ab9a4a07397d901dc4da692400f01d80e267699de5a18dbe00384a602080fe38699d205282c503fc4a613a8e5e1c9408313a808e4148725003c0e267699de36f98be30b8cc601d968613a8a4607084e238699d2003898a0698d1e44291960fe874a0fd99ce020862226d89d660f82c613a808e6768dbe57a95ee1c9814e0f980d203f93e26728b7a3bd80e64e0400f67699de36f8cc662f84ea42b97ca21799260038452675400f67699de36f8c2e31b800e673829e43c802636e99e22439c190a7d9da6778dbe30b8fce40b874a4d9808210b983d070c4ea01d80e25a1808e67699de36f8cc662f8726053827a06c8c2e26289c2347931e673414b1298d6213a40ff1d780fd038d3560388e1a4dc400f24792d5000cc2e33183ce31e85524cf83d2264874a0fd96a6000800e02092365908fe610b902e2f496ba3948d19038d35601d84ea052898a27080e269498fe52196b668e8c2e0fe829e13b8fca3f7890e2a98d063d78bb23498ede69681c25f893d61129951070c4ea09e808e426870239f40e313a80761c980e212981c23979651070c4a613a87261368e5e5ac40e313a814a27289ae270898a4d580761c9814e29181a603895ce57298fa59498ee3318c2a34791023d78d06406848663a875e03f97b21579482174988e21e845215f8e1217040ff16280fe6be40e305284ea270898a4d580761c981c216e85c611280e25f783fe65345c711280e26539a3615483fa4cb8fce162900e1219a29038c0e2440910a34191960fe874a6508002154923516ec98a13a89c207082d31188e11070d6b25a9931e038414b01d872613a814e05296b6023827a06c414b4d5807613a814a088827209e963259496b215788921368cc630b968a41b8ede02280825ae96a610b9641052d35601d872613a814e16e84a606c8066027808e02996525ac96425a987623318c2e3f28fd63f78fce3f88f963d78ffe40380e234684865a8814a59981c25a586320a682d222d8dba11396ad16eca466a2808e14cd65213696b1149c55215797bd0ffda36075d48207583f90b5cc2e0b58c7a0f483fa1d29a2200084866cb92350f4ccc63f28fde3f38fe23d7900e51542d7650938a64f414b31e8552511407701d8e1a05299d267699de37093710b1d2625f2414b01d8e1a040d3564dc407701d898a13a89c204098be67699de6738c2e05299d624a9319052c10213a807626b89ca677898a62f99da3318dbe071814a5f289c2673889e30b806e0f3844e6498c7a52083fe3f9862240c8bd22328e263958aa61f399e1052c4a66768dbe33195ea57b872613a814e09c852664986663e7964a2de875e052835667b41c730b9416282410301d84ea27289ae270898a0b582c629181c652183d263d98ee04097b10f4c4da4f79a4a0409a350b1c4ea27289ae270898a12981a60b19a4e63f9a3a24a829d0b5d35601d84ea27289ae270898a0b58a4652181c60f498fa63b97b23318c2a08e855e113988e31e96c63f98ff6341902e400900a3458d6a3c985d90f4ca4613693de08e855e113994e39d96c5071ca4652195f24d58a3e1c984ea053827207195ca63e8526331988e19983d227e87c1071ca4652195f24d5872613a814e01b84da5809606) (ReplayFast.packedGroup 6 0x4564ceb3d0968530ec236248c45a13a452f030852d08dcdb600382ae08d82221fd8de212981a624884fe6bd8c3a3888fc609e85663cf80823c893fa58c4c3b116892308d8cea08d8de206984a61fd822236d800e0ab9c4e248826e09c89930f485de40491966b68f6e23b80c2507864728298f219198ed248c23637881a606781961298922049827a386826252d853630e8669248c7f6713822236d800e0ab836e38283d217790124658f6e23b80c25078a0a5ec98f263b899237c48ef37a96510f4d9da62f968667499ce24892d50dbce1a0db88ee5ac83d2594436f62f836e5a14de308d8e523e58e2229d82724f18de13e5c45a394c2363948ceb33a8e21394c2361c98a2e05387722ec90b23948f52395ce1a09c87260538a4614c88ee39597c9394ce524e54e5703081be019946e6774bb329d8e56386423708d8d1a3e584a613f84560288e2236d800e0ab8012102814645981b22628a6e1a2842614e9996663825e24a926d109c0c21749012403919a40b966a1098bb2692468b676996267599ce3058cca4c1440b02880121598f2267697ca65899d61028c161a28cca6d74f233c88081102d9da1028c766754f9708d8d1a02881ae438814e378c566347c2623844d1b3848e221c984661f494b6364866a415862908dc45a08d426352d8d9218b40135a196b259d853a1749012402900e4669aea40b80fe567814600481b2109898a2ec423732e87721c9814e08d92a218f94b62d18a4e0b494b63828d92674862e70a854e5f5423708d829e3468e0a00382ae0978261346c2360a7877218f94b65438f0a09780222cb809e4364c7b34799d11f0d9ba34698bd08dc236129800e0ab96865ac96520f48de25aa43d330b8db638289425ad96a61548c7a0f483f908dc7260538cb61dc8a4606e81ae00e829e52d87ba2d18532052858a1f0414b05282365f2453314c96853dac7062fc457b15e9c413d7c06e58d8a0937ac3fa5a948ff48b82ae49e485f23f8dea676456721785650c4c52646f418b0c4818a676407763d80765064ef7097853a3888ef659d4f4309297553cfd9da5a199d66738f27305892a01c8c193c8db3659a4ef7052889a24688262284dbf649994e4eb8f2262342d75ac965214c96b66a982d5349c82a19a4d074d58dbe6764cc7088814e36d882243084a6507946a17748ef13a8db63868272250945a23b4bc3136806e30b941a41b8fce099900e50a9a250dbd9da30b99de3868a7609c81be5f284a64fa9481071ccc63bd857614b402367698be30b80c257a95ee13a87260538db606c81ae26284a6071941a3308bc23318fca3f68fde4c099de341836e3d786a23828c7e1098d2667485363b7864619a99e26738c4226d89d6008875e66e86a66724f2301b906116ed65238685ba5ad4ed313a80a65164ea312981ad36fcdbe6774e770d9986d395c36a394cd9252d4e27097829d098c2626744de309a9275199c0c2199422b08a96e608d96210e3c38e2124dcf5ca96660949945371c36660642630989275358cd6250e49fb27e864d370d94e652957a6554d9f36783d536ec03606c449332490221244d9f36795723c8956d367cf2a3cd957535bd28e3cd9291358d43e3cd944127ec9fa5458f3e55b49fb3d089f927ad946664856a691491f24789e9293c29e3588a4e359d5465528f3a5404d6330894f1232d67623296b5308d5323ce95352f4c6c65ec49eb24b96a5247c91e24896ad08ac22a092963125bd7865ca856a5ce49033c29bb66f148cb15a966515bc8ca15b9952158999d232d98a68b856a64f456f15d856e64748732408a811dfc87254e440f5508d1654e423f651966608f97bd102c0a24f181ba06c9962129814633289ea5f241cb4489685003c96e2f4800e6769372377845a675418b37799d5003c00e308800e1578d8e35e8d662cf8bd257a99da57b87724ca88ca5d584c6104889e5f28d626758e220628d6e318840a1038c5e12699e21df81ca4964d6f36382c23618d7a2f38936447906612886da4ba804e05884021838b7a6e28d6b2e48e7d062cd7a363889e5f28d626758c1604e8a822438d6a318840a67391fe0624d6b36382c23618d7a57a95ee2f389361ee911e4198ab205984a24ba92562e5804e100899a18399ce2b09b89358cd8e0b08d7a32d8e0a5438bce6748ab208c921e0749225232c45a38888ca10f8d61232c8ca35a843e1594d6b0288d8e0b08d9e438883e10287b9359c00e308800e2cf866a39b855d358c8ca09c8565072ceb23b7944a072954d357c2625a14d1f08f97c9346c63260f4d173c7953d33cc22a5f24ceb13a827a11947730f783e61c9466b1c98cee4b44167059877219a4c3b41588492f4c96e2f4845a0c493712f4c00e2f48c23364855d2f4cb3e25b800e2f484c6308855e104c7f633b91aa116845600287061be8e2229d9af6104882a228827d104c0e60f787ba3c38c5e10284122be8ade28e8495006c81a0064c230038bd21318cee25b855e))) (q (q (ReplayFast.packedGroup 6 0x4800213a82260038456068c2ae08a86fa08684866bd904e24384a617790120b38f6e06886665b993fa5df421b676968667597563cf8c1601a9af62438c19004c922000c226004800208682c6020c18a1c18bf209b81a602088990b1c462000421b00084560898002118818a42b808e004800e0ab8726053800a4a881be2a9822204a827a129889a08690ba2f68d9e20a89fd086c21a177891640491960fe98f64fe97b1086ce720f441a35ac96ae067cc165b240030898012000818a1c1889a00380a736792ee008c83e1ca40030088012089800209c889a116821a34180a60698081029c89a116821a341872605382b61be86ee1c18272250822200382ae1dc81a2129819e02985de516901246588ed086c72631f858e2498421029d9da62f968602980c22438f5e0e89b0a0af983e4ec8e8633441a31c9814e29190b2005882214c8bf633b86163b587c1000c45a000408336781aa20a883a5928565000c022088801208987721c9800a1c186ee1be82b600081a62e48d9e03985fa08689e222b8cf63df92165778afa2f24003217800e0ab877202084a626488a631190ba24380a60008d9e249883a20c40a767698be5a1806e28280c258940831c9814e217800e0ab8a4642c88ea06f85320b180a6030808206894861549afe5b140230048226008818a3da4023116802106aca16367402300482261c9800a1c186ee1be82b62a580220b58b9206a836a25089ae0db8d9e2ea80e62498b7a3688e8624443d362f84ee673436f26b8b922a587260538d9e2ea80e63c28f1269c8b7a2be883e7028ad50dac85e2fc421b23382190bdc0e63c242d71c98022129814e06c8032029809e0b182d62a38a8602d8b362d88ade36791d23c28f2e24942d702780a621783d202080010b1cbde3108281020cc7e32f8d7e02d8d9e2c48b623c3883a24940034ff96b65ac96aa0009651008c14e06e81ae41f8b9202980b64418ae1004c012008827a1188e21008c226004800e0ab84623888e12115808e36d87260538e5e1f4800a1c186ee1be82b64a884a62e48a6e270813242380426178ae210187c21f3854e1749012465919a1d886c1004c226020898a0088e221198a7627080a200287061be82c612984fe36d800e0ab80121a2842614e999a6639996305807209791dd0b1c0a23ae82e223540231168021068d9da67499ce0c08f7503fc14e13f9acd008ccb632c808236d822600382ae1dc8726053800a1c186fa0ad8a962e4802208881a60688a762918a2e386836a14c95f25188cee14d84f616380c2127936a28e80fe18187661f085da404919a10786a64c398d903fcb922788ae238e8975008c00a2e48a962a986fa1c9898a36d800e0ab80fe12981aa00882d6382894216e82c668e84ee63f42d71c98cb632c8e1a0bd88a626d82d611486ce16488a251e87690b5ccb61dc950e0b5402300896850bdc7263868cee43383d227882c22db82d61148db216486cd0b5c7721c78d261ee40ff05381ae41f80a62b89aba036c822226408336d800e0ab80da38884664f182d608887f609c9af61598f3e1768082404900a4669aea59a80fd0b5d3c602881ba06c84a60518409036c45a03641c75438f09036c72605380da0718e0a39584a6067836d071c0da08882260ad86fa1c1872632e9c4e36d800e0ab8e1a33b81c60b584a617790124659ada22688ee030864633142d71c98cee05382ae29188ea4e5882214c985e14d80c217690123db80f650782be2f09801071ce720c09529036c2260ad86fa00287260538cba7138cb636d8ee606e81b200c803a02782f63828a8207180da189875a70840db2a590e66ae91d23c284520368149071c1c63b482d5071d9da5a199de67280c207142f712982260ad86fa1bb870600287260538cb632c87720038e1a0f4842a0bd8ae218984521518b66471860e40d83fe43a442b43991d24fc842a1b387ce114921a15383a22ac871e4e4442b16488a231c9add0ffdaa6152826668942371168189058cb7a1d781623e3414b0529409089c9fa08d84ea11582261fd822208d84ea0fb84c636d800e0ab8c3a3888e1229d8a6a33b9af63cf893e121940e16488a2129840217790124669ada3db83fe030806a03d83221c286a20fc842a31a8db10ffc2ae5ac83fe5a9860a53f8656517448724f82ae1218916177807e404900e3db867630d866624a9a4a6f497d930dd6ae3fe9631121c486139818269297de68d854e47d493f5df97825888f265dd423b1989afe58896c65e1422708d84ea115823630e893e3888a5a1318e1233b84ea089829e30d8239089ce2229684c63848cee13a96865d5829e08997ca30dc59222794b524fc23630e8de2389800e36d84c63848c361298cee38884ea0ab96225ab8ffa58c8f1a164889e2a094fa045893e0ff4de313a97565a1806a67599da3058db600382ae378890e306817653e4de336d800e0ab9af653e81763cf4c370ab8a465038c365b997565df962208e854e) (ReplayFast.packedGroup 6 0x34a8225073ce1e32e92e21e8800249c82362918d4e0738bfe3378cda45b8f063c242374b88d2e089c1c2086cb3e0ab91e1073c4ae1df818a2248302308418b53c8a4254040d715985ae18b4007001818a1e8800203581a207389ba2738d62159856e051883e6f541cf06280d606880061e88d62159856e051883e11c40d700189f9011d0ae1194007062800606880021e880d634a8d322738e1e13881c20118a126b7856646d40d7062800600087a2073821a1c190ae387808e1ba81ba34b8d36035893a04c80524a841332f385c5035ca8204c9082035936e2d4421b11881cf0628006068800236d8ef21e8846621b8e0e13881ce05181ba34b8dba07041cf159924e08f86ce071d962677879e5a141a320e85a9001c00200181a234e862e0a791a203841a300187a2000862e0a7856642b80e211988ca383826627a40071e880020018d3a273829e2918e1e12b846209a8d5d001c18a16a87a216b90ae000886218f81a234d8d2e0a7846632e8e0e070877e07199d20978005071d1e22948c21070cbce07141a30519c1e06d9656023820e119886e383950e3538f0a2c4897d062c18a367418f3758dfe677418b52d818a1e890ea11480e2159826a09789ea2328706298418b52d814316a883604dc7061d241174be83ba4df4103482928d03dc56616b8371038d926658856a677406b15f9005003c4922404003003843e000400f1c9800e000806a1c186ee1be82b603980e2249872603980e269c8f0a4b48e2a3248e9e2f6843a2ef8e7a18940e3161883a3c4408b038857101bc6fa039400f00389f901acd9e003c06e01a800e000843e1c985861138e2229a8926040406f000843e01b4077166889901bc00201a8c8e00384ea1c9858651f866a1138e2200286ee2a5843a3b989ae2728769003c00201a808a38894b6364813629d81164c9800e11090f5003c06a52d8d92000811622d84a60228e224c9813629d9b320888c8e36d800e0ab84ea19a827a41583f210e80ba13a806e42e9c1a304814206285de4049196506807663e99023b780f5062d9da62f884a0c88f5d050d6ae5ae81c203dceb2549406f04e85de40491963db88ee212832203d807201b98ed04ed8be5a199ce03f95f504dc06a52d8d920228e220008c8e04d932618a8316415949a10e413701a808a38880021c984c611093220084117000843e1c940ff673892a67540a72079685022c44e00040831b38c7a5a1406b00080271138e11008c14a0a740132bd8479000c01213a845600080a60048922652994e649972a13984ea1318dee00382ae599824e00285de404900e6b68f6e19d9bb265080225ef80263708ace37140273888e123c681161648cee2278451008c06a09384e66f396be2438025004c012115800203f8022370994e6528c1600480a66498dee00382ae1c9988e02093ae05392a2088812a41b9c1a0224023118801303f80a6000994e6498dee00382ae5998012119994a1c186fa3058136088814212984fe177991e04e901240382ce3db902e2269a960088272651402324b8caa58b80226f8414333f8dc104dcdee2fc40ff029800203f808e1188e2209e845604d413b649991e12d97be159915e05041371c9988e4eb814e00281b22a9898a27084ee65040ff0298002653992637b966600484666528e220028aa603f827229d97be4f18b1d03fcc1602880fe64784b633281ce5ef814645981b2650898a01c89a242940a7029813611584e904dc9fa0298136388827a1158d1904dc0a60238002653992637b800e0ab845e32d8cba62393ae30b8a4604d8222069906e238808b022994104dc002029845e1c9814e32e808e1dc81b20b4863e52d8e0a2d18a4e65140a7000994e6498dee00382ae5998012119994a029972a27e824e1398e2217790126b69bb2650829e045ca761fd9af5029c9fa00484660288002653994a30596666498dee38880a664784b633281ce5ef814609c916606c99422629305029c14e4f184fe2ec80fd009c98a2669af665040130009666653992637b800e0ab845a0978dbd000c00213a84560458002089800e004818a1c180260298899009c6fa1c1818a08884ea131800e0ab8e2238487f629d8a6a33b9af6068821a24f815a164940e22884121298d9a36c85de0878c6a2f590122ef82ce21d802639d411700084ea08d81163da8225045c01200084ea13182263888e1233b811629681361f4891a16488a21ab86fa704889e60b8bbe1bb82b61148db243a8bee2f586163bd983e678863a66e413700084ea1158012388811629682c22628e1200084ea131822600382ae1dc822a00287061be82b62a58b9204e848631889a641384a6177900e19d81361ee845104dc58e2ed818e15395a658c96e61d7806a04d8f8d063d40248c413b08a84ea5a199d65d58f3e5f28c7601a904e04e84a60638f820b38f6e00991f267882be17b983d045c00213180123848cee38884ea08982c63c685922a0889e0028b3604542c7)) (q (ReplayFast.packedGroup 6 0x31580d633883e6091822e35386ea05382523878a76075829d032c9fa035800600080ca056824634d822d032c00200180d633883e61ba825238784660718a7609e81260328d362f381323c28b162dd838d032ca4635380ca4e341c700080060f98ce203586ea0948466387827634d8d3a2f38f0a071893509dc3e633886ea0948a4608b814e4e38276032cc4e0328eb2134427709484663878d4e2f38a6e3c281a21c080e5094cc3e070424718f823333883e62f3916e6ed9ae508bc71a44d9059079d7ca08c99d1075c45608a40d70358d9d032d38e0388c1231384d208b81d664999de5f280ca15e41d713586a9066d7560919779064c22e13440db62b8849035c00200180d603681923878a7633885023158d4d064c0d638780020018ce203685023158d4e2738452115818f33a819206340db03580020018ce20668d3a3878a7629b846652d870603681a300f914d066c0d60008e1e11981e612981a229e812609d809a075852652d819a08ed4020b141d764998be67797ca07599cd068c002079800614384a6035846636d845252d8006000889a068823a056858a3ea88266be423b0958cf1068d4b621e81a25d5866216290e908bd7565ca86b25b941e700180023388d4e3138bde52d86fa1c182b61bb889a208802e01386160b88625071cc9a24e887103fd1565b940d711880fd01ed8be03597ca673807a0fe939e6f341bf096822e5f5419b16d819a43a41a35d597865ca8a9a5b940ff03f8d9d066c52606640ff52d80020018e0e03f850e04f8292114419b64999de15d99c904fc13e06699d220696a9066c2520969685064c25633a40ff001800203f97ea0a440ff000800611480fe226413f5d5881a58840ff33891ca208815a08a40e306f80e1035d9ce26599d1001c00611580d503dd2ee1ca9371038d9de37299d5035c00600082f60718ef208e81be03d8222035887a46380e206440d703589f903dc2f60718ef208e81be035800600080f606886fa3d181e60668d6103dc2f60718ef208e81be035800600080f60ac88fe07980fe09388ca59d813e5ab42b3028851a438423b649996267796866758dca1e741bf3768dfa693419306f8191038c0e2376999e12c9785089c83a35841c70358d9d066c8ca093814335b928903fc42e5e140d7001845600183de03f800231581424b880d63bc8db60bd8e1e29d86fa3d182ce08e41430018456050413f04f84b2374414306680d603f8ef221e8db607981c6050824e59d84b20f3414336d80fe3bc80d60688002001819a05081c608d8e1e21e924e038856e291883e33e822508dc56608a924d050c19a03f80020018e0e13882b103fc0d621e8db6001814208882360bd8e1e09c827629e8a766bd819203f80e206fc5de0f3901246681be654999e693853a59a40ff6499962677968667580fe11d42f7116800506fd4123e640e303885da404919a28a84b24434143001845606680d61148cea05090ea25b824e232401b00696865d58252674419b03580024638005035cdb6000800631583de52d8ef2035819a4b881be0ac8e1e09d8a7608e84020b3cd2e2f382f508ec1e60718a4635380e212c8cc208e42b33bc8db631583de11781c20718cc234b8a4603881e612c823b647999e14b9675079d7865ca973a1e7962106fc0060f794b60008c5606692e203580a214682720518e1e0708d2a06f41c70719925066c0d652d8ef2000800631583de066863e0a781e6387822629180e218b881618a422731583de34e8d2e2f381323c28a1a24d88fa2a041e736d845e383801a0718dcd066cc560f780a2146814618f81b634a89ce0708e1d038c0e225b84b20b341935d5823a5ca418f0979621001c0061e8800208981922ea970269c81a2226883e1be82b6079831606989ba273819a2778a460398b7a0d89c0a0ac818d0c5c1e608987a200181920ad86fa1c1889a20f81a26e59a72000831609c826e051846621b956a4f99a9a6ac8cde18486263c18bbe087418f1f084ae201818e62398fe1549439079c2261e8800606486fa226883e69c97022ea80024b881e60da8a7634a89ba06689de38781c20398b7a01683610dac0021e8800607982264b881920ad86fa1c19b960c582d609c8d2e38781c26c59b860464317159822606481a23ba870641e41e721b8c3e09e8e1d064cd9e08980061e8800208d889a00287061bb86fa2a581e645d8d2a29195da0b18d9a20d94020e180e20648eda39198aa4b0931611b82cf647855266741e708987a200182360ad86fa1bb8706000826e21b82723a092e236d887a08882ce43a80e227a88ca0b584a634b85de4058c8a0b181e60fa9b166e18625079d0ea21e82220dd8d9a07d81e60f299a60c983160aa98aa4b0931617994ae52a8a4252c4317606855261a42d71e88d4e2fd9aba0b4c8ea42c82810b3c226001823607c87060b1c55e099c71208fcb561d0423715985ae43a422727e80061e880024b894b6035827209b8e1e21b81ce) (ReplayFast.packedGroup 6 0x26808901dd0d227e404327e8006000844a10f8c8e33583e21be87060ad86ee01d8dae10e804201283aa6a69ab21858bbe189407701d8005026d67e09f408f10f800501ec44a0a3406f10f8e2d006c006112827d001c01a001809a3638d9201b807a03f8132000407b0008006026801a364806e59f8566098800202680d601b807a0018e0204386ee1be87060ad813e0068d9259f8e0629184ae4e6856636d8cd64938d4e276826a023413f2f78c4e34c82d1043c06e0018002026801a364967e1598262000809a001801a364806e59f85661c191b600680060268d92000806e59f856634d8e0646e8d8633589362f38ab241e407b0068006026800205c806f035801a001809a3638d92043813e1e887ee0008006026813e1e880d60068e063648cd601b807a1258e6e0a7407b00180020268e0204f87a2381806e0f980d600691ba3618d8e3648baa33584a634d8d3a05589362f387ba059829e1e883e646e87ba01b8d9221e90661be800a01e8f8e2b0804e7089b8904fc456043c09a0008006380846600080060268e060068d920f791ba31580d6363810e04f87ba085883e0a7410f001809a0008e0604f80d60a78006000809a0f7801a3358e0646e8c562f380d6364906608d85024ba40d700680060268d9200080d6043967e04c826e159862d05cc45604cce0646e8e02119886e3be88c23d1410f00680060268d8e3648002380817204c84661e8810e228815a2b4821d04cc45602680024468005035c006000809a38080d64638466049826e0008006026801a364967e1598eea41e40d7026801a000800638181320354173026800200181633818289026c09a27e415757595a257a959657e8dfa3fe40ff09b9c29035c19a1e8409b05580fe035801a001800235881760508162063800a06889da0268172119409b3358c7e0268dad068caba1e8418f0008cd63158d42146845604f417705d818e59f819b2268a4a0a2418f15987a209b81a647b846505dccd63158d420698131055c15603f80d600680020018cd634f8d620508c5621b816205c87a20568a126be417328491e9058c56659f806d055c22203f80d621e801a000800633581560588466047812a4448bea3528d6236b84a605c826e07887a2226882a3e34173159967e01e41630008cd63518f4604c41570008006335956903fc156000800600680d605c8cd603f898a26f89ce27189aa0028aa62a5817611987a21f48d6205081620e784a60f488d222184ee5ec41632ea8f020584177115818e05040ff0558002001801a03581723358a8e4aa86fa1c1800a2cd80fe11981222518d3e6a68d6229c9b6a1598ade2d8816a3e3882a28e40ff11580fd055c01a001800233580d605d8a5e36b8c8641989aa27189ce2ea800a2a5889a3c08ec62de87a220f845609f81566d0821d05dc002001801a035817205d8466049811e09e86fa0ad889a1e8882a3e3804e70882e26a6819329c862505dccd63158d3d05cccd631f9b1e36b8a1e295956903fcd464f28f4608d40d74348019026db1e2898b36253407b011807a035408f64997ca62f99d228399cd011c04637f8df667540476748dfa68f401b36780020068006381808e011809a03f8133115829103fc09a000800652d801a0238046380846614881262288fb20b140d363d83fa68c409b0008006006808e0118e06114813e115808e000800638194b60068046114813e0348d3a1488592228815a43a820a209855e02680fe09699461529a2503fd72a1529771026d75605d840d011cd3a380851a011408f000801a34e84a652d887a0018e063808db6023806e11480d60a1812a026845601ec07a177891640491960fe988e63d91565ec406f01b81be079408f000801a52d850e15990ea1c185a620d82c5006d4b6000801a02380961be9a8d035d7565ca80fe5df408f29180020018e060238e2e503828a52d80020018e020028706291808e38b940e0068e0636d8cd60358b9204c8cf612689e623381a104cc00629187f238b40d71148a463538c4e0358172157408f000801a52d8706023826e22691ca1598239023d4b6000800600287061be8cd6006813202381ae068816a15641333538bde31386ee1be87060b482b5006ca4652d887a00080063818e0236d8cd604c8c56463801a353898a11486fa0029152105904e2a98b923b0940e01989e62f58a2236c85360648302066891e66484b25de419b66584b25df419306485da404919a6b688be5a9994259a9a31064d9265d599d611a968504cc0060008e0211940d7064938d032c4aa663406f06696e5001c00200180d60329a7201b8faa20e8f163c48afa2d886fa1c1800a2a49b6a08c406f01b800600080d603283e61ba831204c80e250e81aa16d413330f822645b406f001800233880d60329a7204c8d3601b82323ea82c244b8afa00286fa1c18a9101bc0020018ce203580ca69c813234d83e61ba8bce01b8f0904cda7620e8495032c9fa00180020328502)))) (q (q (q (ReplayFast.packedGroup 6 0x4cd86524dd41bb06e94ea1e3948d06ec7ae1e6945106ccbce42141af3909ac506ad14a52f41a325c903e0e89c35066c19a2ed98e64a7419b2639309063d3764df8f2a4dc417f05f9c02157418b6ff937505fc17e3e2882620a8c2505fc7060ad87c600087ae56e417712981b9003c83600341732608e9e2c68afa2e4816602b8bbe05a82e217b8a72084838a17389f1059cafa3a78715055c83e03180e646a871e2ad905e2ac8eea2528d023a781da2e780ae3569a62474913d041ca6a0558b160c28105055c1f61ed834d020c8362df80823a6414b00087b2291414716188b504fc03e2ce413b00f897904cc03e1f7412b00f87e1045c03e1f5410f276927103fcc4a3b240f32e99baa6dc8a6a3e981fa2c08b5e2db828a1bf9b81038c1164a5403f1be803d035d4a20ab9341034c9d6181403f00f94b5032c4a61f640a74ea82ae4c2409b54892b900fc03e023c87a01d408b0fa83e641a91d500fc6fa00f40832d98afe1fa403f00f951501ed18a202918100fc6fa00f80770ab8b3d00fc6e61c086fa01d93f62cb884a27e86b65408b9a4b793521f294d20d1951a3af8b8e47991e2100807a53e896a00f8642541403f1be80764fd91e247987ca2cb89fa100807a53e884a4b78b325288e965468082023809a00f407b069807a2c88d3a228852900fc6b654094f24fd93521f294d23af8b8e1de896a062808a34388ba00f408b1a18089026cb325288e964fd87ca5348ebe4d48b8e3938e5a022d3f610087ca1ad95020228a760698d3a2e4852a1b689ed022d3f602294f223c8b9a36d840250b87ca53494a21ff877a4d483460be8d2217891e6478862253e896a2d686820ee8b2602680a603c8f5218787b622c8afe2b740a702985de40491960fd95aa0c9957d029d5ae0c99581026c36605f95ae41b95a9023c9fa022cb3604a895e32e8fa20ec408302282ae0209379022c6fa54680831c086fa02088622cb81f20e5839a2dd8b1a3c340831be8f3a1c095b64d4407b29d8e1e0388e1901dc7021be84a646987d901ccd9220e87fa364871e20e8ce501bc3a24ed406b0ee8141013c3222a98d01011c8522bb403f2e18932267401b077867d004c0124a0955d004c25e0908256585400f0318201001c7561804003001844a006800600380de000808e011803e01380121e89ade42f94b636390aa1c8843a3878c926bb94b603987022cb404f00f8046023801a001800e0378002013814611386ee1be82b611e843a3878bee2738bd606c80320278281013c03e023801a001800e00087a23ea8d9a170403f011808e006800e00183e2000804e00487a2051827252d863e00f8e1e30f80e2073403f037803e11e401335d8d3652d8012091404f01a87a209c804d01ac0de35d8faa0568fb20878a6a013c44e1bb847a387404727e804e001800e037801a01190be00086ee10e8c9611e9ba22fa404727e800e0138272088801a000967e0238006037887a11386ee002804610e8aa6325837a255806a026952d01ac07240485de62f83023aa99cd013c08e006800e00180021e88faa27e8d9e0049a7100fcba2363821d006c0061128006003859616785820f8800200689fa113843e52d863e3c588322be8b123148c4e34d895a291939a02680fe3088eb253d402352d863e1ee401b001800e1658899003c00611280220068002003967e00f808a052924d00fc022000800e59f801a0018cd6323803e3808e06020829e49380a601d86ee10e80ea0de89565b4892a49f403f05089fa02089ce01e8d3e55a8c5223d8b36002400f008801a00183e2000822a01a86ea0a78452050924e6e59a722ea808a03286da338800e1288e1e34d8d3a00f804e1ee8bce6c3843a20f87060028a82325831e17a406b08a801a0a7822a008801a0018002114814201a806e291406b36382c20f88d361ee911e20a806901bc8b601b406b01a843e1e8407701d99d5032cc82111843a1e8803e6bc40bf1b492e5008c00602f844a006802102fc006112800600683e202f80ca0528451032cd921c7883a1ba8f1645b8b620028afa0d240bf00680020508d9e020822a20e89ce4318a85026c09a4e6892a032409b035968501ec9ce2a340430d58849006c006000804236d807a1138e1e29d8a7a02680be0069272034967e21a913652d40d3291844a10f844e088808a4e680ca0348eb252d862e16c80fe3138d4e5f09ab903fd9e212e9901034c0d23ff901a35c81ca5f240bf026804201e80061138e1e29d843e00086ee1be87060ad801a22691ca04f82d5026c04201e80061138e1e29e8a76112843e36d822200084a6006850e49c808a02f8099038cc3e34a81c252d40d759d84aa59440cb63b80ca67340d33078caa328892a31b96b502fd01240291966ba80be0fe9a3a5f486c666340bf63f8bd2628407b01080060008e0601e409b17597ca5a180be04e40734659ada23b80d23cc98ee01c90a501dd7da1509995010c0060008d9e010844e11280e201d943a) (ReplayFast.packedGroup 6 0x1298d49077c4a635341d71298499071cd36291412b129812906ec47e29141970658a45069c1a6291415341f969a3928b92054413326281c204c41b7193870603d41831a7817d055c54a2ba41470ad80021e987aa1e2934d03cc4b207e400701a8a4605183b642c80060ae803e1c180f228d882a3b3906662787762d9816634041471d1873a00182ba0798db600f801e1c1806a291887a08880f228d815669c828245090660519bc23408d8e35e940e32d81ba059818248e863a4bf8ac206d81c662497b6455990d071c06a291887a08b84e65b691565c541b70ae97065ea98c627d83662669255060c63207b84f206d40f300187060ad802715782be70e4007079803e1c1806a29182461ce87461bb800a0ad8a9600982d6077816a00181c648e92fe03c81aa1578182070953906ac06a69c914235e849903cc06a5c496fe5c1823a1a9854a3b781aa4509421001c03e1c1816a1d481e601a8a466ae81e21268f5645080f21c4855e001823606095e63449599071c1d607142d701a8a4600f82461d1873a00781e642888ea1198cb60a081aa0b582ee0bd86a660784da60442f761c84da61042ef60e84da61542d760197fe1a997f1009c74e009426717f81cf09981cd077c06a29181de2e242470ed88ea2da423b5c688ea602413336793b655b806a052803e04c801e08e8009070c236013c2463c7804d00ec03a070400f00e800d06cc03a06c407300e8071006c03a00642d300e85f1044c03a04442cf00e84bd0b1c03a3a942c300e87e90acc03a213428b00e9b890a1c03a259428300e87b909ec03a3a2427700e8ac509bc03a669426b00e830d098c03a4f8425b00e8f4d095c03a4c4425300e8bcd092c03a6ad406f00e8c0d018c03a018404f1c192f64de804e00f806a29180021e594ea3668889013c24a1a8801e09187063c7937a4bd806e0138d9e4ac888a08ec03a2098aaa3d38afe08e424b0918f1e1c1806a291937a4bd948e53087a6000813217f8889091d57600e937e48487064be806a0528d9e00f813241285fe2098aaa3d38afe340823b42788d908dcd1655042332258775046c11a4bf422f5bf84e6621408300f808108acb822c2838237942270318199087cf625cd421b01a996a00b803e6ae849d082c43612c99e664a969267c8562092820907ed97666b99aa648968266c81fa5d2420b24a8469080d9c25db84b266141fb095892a152846907dceee60c41ef48e99c2135976d079cd9e00d818a1c18ad21c49bf221695b9078caca2e541df32b98cd046c11a13c99fe1358119076d5c257484b657141d713584f267f863667041c70468cce18d81b71369751046d79a1369769041c27e06640ff01a8d4901ed91a1399721016c4365d0405303f93c2635401f086801e470403701a8131007c06a2918c060f983de0f88be60fa807a046801e54791ae06d86a618d8e7a312992d007c10630180360148be61c1800a39e805a0079b8621f41b70f983de0f883ea54791ae1a9988662084b25bf411b225810501ed1ce04186f201a813217f8079016c06a29183e60f7805a00d83ea4a6933a18e82e22da41070f983de01a8a4638b84ca2f98bfe35389da4708c0629c811a6e181060bb40ef0ab9465017c90607b80ed015d466012c2ae4cd403b48382c200e88ae2fe8c020178c0a22a80562f8804a4808f3618f91fa0ca806a6e391322ab81b63539a7259781c5072cb6a4a6863a4ce41c701a8a4600e8be21319b1a0ed410362e98d618e97f903ac10209f40bf03a80bd070c3e612241bf17f861906ec506451418f0e5819905fd04e13041732e49b69057d5be4de41072e49c49040c1fa49740e30d09b65026c10206383a67034083399948a39a955501bc1de4de406b05f806a00286ee1be82b61c1815e05c81ba01b810605582c202081d643a9c3a02694be4589571026c3463a4914a17991620be81ca354957501bc1ba7018bba0d181be01b83a24e893ba1798e960be8ebe0388d2201c809906fcefe4bd417306f8156157415f01a800a1c186fa05f81f606281ba0578002367894a2ad8eea22580e62a48d5a1fa81da0318f123c3916a3e380ae3a783bd057c06e0e89bf1038d3163c794924ef83a219481e21bc9149026c8021f9406b079806a02686ee490409b529806b079806a05f815e0c886fa0ad926a45885e603881ba039871e00088963c38e8e0d182fa0c88daa0268ebe6fa415f079806a05f800a1be82b60c8934606685e60be855e4d1937a3af81c24dd8e962a591861a8883e03980723c38f120718b1a3638d2205c833e2ad815d079c1e61bb87064b341e701a817e079800a1be82b61c192f206e92f645e92da45f86524a98002078889603980721ee894a0318ab63c38f1234d8b1a0598fd21e0406b062806a07dc7062d292f5079c7064a741e370c92f9077d4ea55d94c252391624bd41d74c594e5073c6e228d855d072c81246741c74d0932a1ff9345070d37a4d187924cd41bf4c2937a4d09346)) (q (ReplayFast.packedGroup 6 0x40c8f724ab817a19940b302a8aa100cc706084402b00a803201a813e1ce898633881de30f8c5607883e604380b22ca839603b838e0c68582081901e38781222a040b300a803201a81e204380b2047c70606640b301a813e1ce870605780b203fc1a215740b306a8f92056816100cc02a338806a0778c4e315810e22684d200c80023b880af1c1815d00cc06a20988360c7402b00a814600a810e1e8806a0f3802a0438c5602b803202c868e39e403331580ae00c865e1bb861502cc0b205d40af01a86fa0ae402b01a803e22580ae0ca819200a800a1bb80323b08bf63368b66185877604f40af01a810e04e805203f83ce04f9a721c1855e01a813e225803e70e83a20208c2606f80c60d58aaa1dd8afe2d880ad03fc70633581ce055810e03f8e0601a8192014806a225803e007805604f820a0a4811e09682131c48e62057420b0668ad21149c3a0ee855d064c19201a41cf0438cd601a87a2064cc5607741771e88ec2002410f01a83ce463870604383861be82b61bb830a1858191043c13a00f81161c1838604f83ce04381be18583f2073410f045870604f810e0fc8265043c03e04581761c1830a225813e0798d020c3887e0438b622d981d62b787761c48afa59f82f208f855d080d84a12a983502dc0b606641f71c180b507bc3460d48b2a0b58229075ceb62b840ef3798b2a09e404b01282b603b9331070c8426aa41af0f08069042c12a045405f042805d060c3b62b6416f0dc811504ec13a04541570da811503ec6ca06b406f0fa8e3a01b40b32d884dd010c02a04a402f59a8ff63ff8ff23dc8c760308c1e24a91f632985ca03e402b1bb82f600a803e0e088961168066010836e025802e31790e66ae813e1dd81d602c859203cce1207940b70708711009c02601540b309f818d019c70604a4043010806605b4043010806700f8d6a04e404300f838200a812a0db80961a683ca0f39b4e04f8e363179b262a7802e010823204f838e1ce845a3878592063404304a803e1118af205f800900ac36e025802e00a803e0d983822d98b722dd8042261869a38c83ce0f289e66bb8e0629d8a5a04a889610f85aa08480121144043010870601080b636d836e2d98b7202c8672019875208640670db8096019803e0d9838210f86ee116889606080f2016962a5e4972e5e5825e0f8405b12d807a016973e5d1815658641830db809600f83660e0831207b83f610d81b6133818265941b70829975060c4ce01e899a1cb86a64b140f313980f1010c0422d9816f00f83be39f40b72d9803e31783de02d83be1cc81e6032873e06c833902dcb66079867200f836610f870a05b81822bf92b60db8b660c4816e02d8b7202c81e600f845a10f843a2dd80960e0873e0eb827e2d38a7e10b8a1e219416f0db8b662dc80b2079803e1c286a2116843e10e867202580660d983820c4873208b83ae08881b607d82020f6829a05b846a58a97925cb82aa5e5446b12c843666c99220aa968105bc36e025803e0d9838207b969267a992a67c80c23ef8c1e24a816d10ec356032404301080c90aacdfa0f841ef00f83665d7976630a836e025961e0c496f60198056116843e5d8972624a8dde030819e43c90fa40c8f7224241530548175018c11600f801e0ba816a2ef866e0aa8aca0c18061071c5fe3858709045c03e01a843a04581c60078021045c06a04581ed119c70a0cc8465085c216004442b2af8e7d091c6f621241ef10e81c607b850a091803e007806a52d8252108906a3b3884a18a9aee6d64103040842a60e8636612442b18c9249109c42a10941bf00f865a03181be18540df0378961111c9c641141171cd8115105c41652d444303a862910ec06a27e442f6c18a8d10ac42a642863a637442b19286326864427614980618d9875108c06a045441f16786dd105c252437441301a94b506dc08e06d8d0a53e440f62597f218e9889102d63a593405700f88de015403760b8035101c2523c3440353482ae4d143ff0ff937a4d487864d143ff0ab94d21e69519051c14601a43fb3d299fe13397690fdd95e08084ce5d443e330791dd054c4a6054418312981810f4c4a620b43cf129876d00ec03a291417f129817d01ac06a29140d312980d1052c4a6052401b0068a450f2c4a632743c312988c50efc4a629943b3129907d0eac4a60f0439f0ec8a450e6db7629143070c18a450b3c2ce29142c70b18a450e3c4a61c6438b42d8a450e1c4a642c43831298cfd0d7c4a60d7437b1298eb90d4c4a60d4437312990710dbc4a665a413b12981390dac4a61ef4367129904d0d8c4a6449434f1299be50d2da7e29143471298cf50cfd0fe291432b1299a8d0c9c4a66b8431f1299a9109bc26e291431b129940d0c5c4a643843131298ae50c3c4a60c6430b12988e90c0c4a66ca401712980150bec4a614542f712986790bbc4a649142d71298f9d0aec4a610542471478a4508ec51229142371418a4508bc4a63e141fb13e8a4507bcd2e29141e3) (ReplayFast.packedGroup 6 0xc806a014933a00a89de21f800900cc00652d402301a8021001c032001806a18a80372b4813900cc00601a803e03980321c28296091403300380060458182069806a00f801e27e813a01d94fa0b191360fc85a218b87f6545802f02980d635994f23a5880e0b940230239515001c12a2258032003803e0078056039813a3c38afa3a7800600a80da04f8a72062817200b80820084007225803e0398f0e3a78afa04e8a3600c8baa003805606080060de83aa6278e7e072400700f870600188823404033003803e039812a2258f0e04e8afa3a780fa0f18b660d6870607f818629c8181008c20260340130218029003c03e003806a04e803a1ce8e7e2a581ba07e811608d89fa52d80220fc90862f78c423168afa2c6870a017812e2818b424e1400f04a803e00c80be004800e2eb8baa1c1802a26280b5003c01200a8b922a58032225807a262898633889b20d7800e71288462be8afe3c3805900cc896004807a00a89861c1800a00d8f0e01c803101ec75604e407300a898a2eb80b500ccce2225802a2e49aa200c8a96262898626c8ad62bf805b0e480b500dcb922a58afa2c389b22b5403300f801e0398405004c13a004804200f9aba39f87561d4873a00c80062628b9200d81f60e581f207b40372a5803e2ea8f0e0d7800e05940331ce8752005834e047401700c855d004c7521ce8012005831a3e48d9e1578e1a048803311483a60ee8c263eb9c39005c0121ce8056005811a2e08031005c0121ce8746015814e005810203b8dee1368b8201680ae0908d1202e81f61c181aa03d401705380361d5875200f80165a683b21c182ea2e484620a391162509ad500dc036004873a0158b8201c803204640731ce87521d5801201c8cee00f801e05380165a6870601e8d9e2ea81b20348c6501ccf923848d9d00dc0121ce874621e805604080ee1398dee1368b8201680ae0908d123b799125c79156053989602e82fa3e481f5004c03a01a845a03c831a1c184561d4873a0e580120538105004c03600e803e01a845a11583660028ade2b88b362e481e64f1801209f80b900dc03a00f806a11684561d587521ce80b200d8706002819a01c831a09f828e3de91162bc807d01cc056384821201c40bb05081aa114407b00e806a1d4873a3848e220c68122063403b00e812a07e403b00e83f252d402300f801e00889f900ec12a1d1873a01a823606e807a27e94b632c8cb600e407b01a803e1c28322045805652d862e2ea90862be8b1a2c1805e10980ee0408556152810e112896203780ce02e807a016824e3d7405f2ea803e1c2833211980de017410f103810e192863264e410f6088636605401338882222a08f1a00440db34c8281030c3160954087711800900dc0c600d8695017c27e004829d011c046017407b5b596ea18e96e1016d79e5eb863a5ee402f0b28a31006c6a200f836611586be10f801a00b8086133843601e99720169671021d7265d8975e587805b030810e3ef402f1398059006c03e0d9815a00680da5d297965e4962a5cb853e021802d01bcf5a015815601b801a48841573d6815e13384b6055415f3d2863a087415b06d9765055d7525da863a5bd40ef03b8156687863261e4157192863661540ef645980a18e98e103ac08e4b740db40e978e12d973d033c40a58e969e192963d00ec03a1d188e502fc7060ba407f2e4817d01cda724a183d501bd9fe611863a670406300f8366010805600680623bb84b648897921cd80865e3853e115962a10f972e00b845a5e54063010801a00f8366015974a3d296f218e97361cd8456116843e016401b01584b21398019017c64a3d9404713584aa19296f1006c62266d836666b8c32115968201f845a10f99b2648997624a8c7600b80ee16f8ca5003c69210a801e39f8aca006800e011870a10c813a2ef816a04a9bca04581ba0d2830601885a636582e209a80c6107820e0e282720cf40471a4801a0038e7e01c88962b2842a1579c3a0ee83a211482c2309400f079801a1a4870a10c800e6ae816e39f8aca2f5842a007813a2ef812a6f283f206e834a06081c20c18da62888c5e0988ba609d400f1a4801a027801e011812a00380ae1c48f3603d40471a4801a06182a204e806a036401b1a48e7e2a58bd610a801e0cc832e0b682de04e828601b80ea1c1812a18a81a6065826e00681560338a7e2e9805e01191b202f8ead033c69200780ce0cd415707a910503ac1e6110406f1a48e7e0b680ea1c1869239f813a0b7801e0b6832e0a18bd604a811606e8156364806e0568e223ab86d618a884209c839903ac69239f82de04e93ee0cc801e03a870618a415b1c195de52d406f3608d8a02786920078e0a3108e7e01b824a05681860cb82b20068629056c2a60b69bca1dd4157055815a09c8e19055c156384415b4f38e1212386920078c42105415711385ad04fcf923c38cd6094413b04f8421048ca76001410f3fd8ffe3f9903224a92ae342819d03bc92a43c90fa))) (q (q (ReplayFast.packedGroup 5 0x15c006022405300180d5013c00618b404700191e1010c006540403f00192dd00ec006008862900dc0060294033001951900bc00652d401b0238019009c0061c240230088026000402b0018b3d009c0061c383fd008c0062b48401007c00618a401b0019515004c00627e400b2128007002801e004806a006800602b401f2098011006c82a0024007157800605240170018951004c006226400f00183d1000c006000400b05180070028006079400b27e8007001800a045804200f832a00494b6001803e00281160ca80960108c560c9801e0a0800e03283f21cd828a116843e6ed82d24358709003c0060028c5600f801e2258281002c00a00d8015002c00a01a80a602395162cf834200f8006003845e3848d563888a3e0fb801e015877a04e94b634783f236383a20358d6603a82fe20381d2195837e17d95063ee94f20448bc649994f9003c01604e8ad20038e22002806a005813a0fc8d1e01d8e123638a02001823a0068a7a29d94fa00b8021006c21649d40170028411003c45a001400b04a800a00183022f786ee6b18706225800602a800e00f82e23a180c604e80ae0f180fd002c89600f800611680420d9800e01580163d6806e00682ee002870601881d608483f9005c896001804200f83660038362028800a1bb8bde06b8ae20e1813a2d88b66120400700c8056003802601a80162da80060af8029001c006157401700c8896001855e00580062d5803200ac0061c19c39009c03a045803e0138026027802a3a8870605a402b00e804e00a898a011800607d402700e804e00a802600180526d38d9d014c046001809a013803a00a804600980066d38135013c10a00e4047011803a005c116013802a001813a0dd83561578132005404f00f81c6032404700e8116225812900ec00e00f801e00c806a2258182027803a09680c100ec00e00c806a060800600f803a1c1830a013871100ec03201a800e00e8182225800600f81522dd801500ed67a07684da12a95e1009c032009833201a803e014830a262801e024803a225825a011405300f801e009809200e88960968332003818200a898a011c00602d403b00980920cc803e00e889608982e100ec0260cc8b2d009c00652d800e01a803a00a8b6a0198006009403b01a8006003803a2da8706009403b262889600e800600f8a722a28e361c1800e04e917202d403b00c806a00e800602080460198025011c06a00380562da802a2e4887e0118e3d00ec00e) (ReplayFast.packedGroup 2 0x138046014803600c8e960bf880e3b887ae1ec804a0b1804207480e23ed902627486ba10687020e79b9200f40070018001009c02e0098001002c02e000800a009c3f2001400b00e802e00987020024027049802500ec03a00b400b0088009010c0420ab9361007c376007400700183fd)) (q (ReplayFast.packedGroup 1 0x23802e004800644d870e0008036015888e0058856425800e36389820b3989d002c01e000c012002802e000801a00a82ae00980220019136) (ReplayFast.packedGroup 0 0xa)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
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
  have Z343:=zu 6 1 [2,14,22] (by decide)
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
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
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
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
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
  have Z802:=zl 15 0 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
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
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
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
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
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
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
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
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1753:=zl 33 0 [32,35,37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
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
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  intro h16 h48 h64 h78 h84 h88 h92 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s26726 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 20 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u84 Z920 84),(R (R (R (zp true [21,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1584,(zp false [9,17,29] [] 0 0 (by decide)),Z1584,Z1584⟩,bk113.1.2.1.1.2.2⟩,⟨⟨(R Z166 u20 20),(zb 53 0 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1128,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1128,Z1128⟩,⟨bk107.1.1.2.2.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(zu 53 0 [52,55,61] (by decide))⟩,⟨⟨Z343,(R (R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u112 112) u124 124),Z343,Z343⟩,⟨Z1280,(zp false [29,53] [40] 1 0 (by decide)),Z1280,Z1280⟩,⟨Z2009,(zp false [24,29,30] [] 0 0 (by decide)),Z2009,Z2009⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u92 (R u84 Z1453 84) 92),(zp false [5,17,20] [] 0 0 (by decide)),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,bk107.1.2.2.1.2.1,(zu 62 1 [60,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.2,(zb 26 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u84 Z1018 84),(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1609,(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),Z1609,Z1609⟩,bk113.1.2.2.1.2.1⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 59 2 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1151,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1151,Z1151⟩,⟨Z1875,(zp false [18,29,33] [] 0 0 (by decide)),Z1875,Z1875⟩,(R (zl 53 1 [52,55,49,61,21] (by decide)) u126 126)⟩,⟨⟨(R u16 Z361 16),(zp true [7,21,25] [] 0 0 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1325,(zp false [3,9,29] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2050,(zp false [29,39,53] [] 0 0 (by decide)),Z2050,Z2050⟩,bk113.2.2.2.2.1.2⟩,⟨⟨bk45.1.1.1.1.1,(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1496,(zp false [5,20,33] [] 0 0 (by decide)),Z1496,Z1496⟩,bk45.1.2.2.2.2.2,(R u64 (zu 63 0 [59,55,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 33 5 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1071,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1071,Z1071⟩,⟨(R u16 Z1633 16),(zp false [17,18,20] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,bk113.2.1.2.1.1⟩,⟨⟨Z267,(R (R (R (zp true [13,47] [16] 1 0 (by decide)) u48 48) u78 78) u112 112),Z267,Z267⟩,⟨Z1186,(R (zp false [3,23] [40] 0 0 (by decide)) u88 88),Z1186,Z1186⟩,⟨bk109.1.1.2.2.2.1,(zp false [20,24,30] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(zu 54 1 [55,52,22] (by decide))⟩,⟨⟨(R Z401 u80 80),(R (R (zp true [7,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u92 Z1345 92),(zp false [3,20,53] [] 0 0 (by decide)),(R u92 Z1345 92),(R u92 Z1345 92)⟩,(R (zl 39 1 [38,37,35,47,7] (by decide)) u112 112),(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩,⟨⟨Z761,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z761,Z761⟩,⟨Z1522,(zp false [5,29,53] [] 0 0 (by decide)),Z1522,Z1522⟩,bk45.2.1.2.1.2.2,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 42 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1102,(R (R (R (zp true [26,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1102,Z1102⟩,⟨Z1754,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),Z1754,Z1754⟩,(m.sepC 52 (by decide))⟩,⟨⟨(R Z299 u78 78),(R (R (zp true [25,47] [16] 1 0 (by decide)) u48 48) u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1209,(zp false [17,20] [46] 0 1 (by decide)),Z1209,Z1209⟩,⟨Z1982,(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),Z1982,Z1982⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨Z472,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z472,Z472⟩,⟨(R u92 Z1388 92),(zp false [3,33,39] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,(zu 41 1 [45,33,57] (by decide)),bk45.2.2.2.2.1.2⟩,⟨⟨(R u16 Z791 16),(zp true [21,22,25] [] 0 0 (by decide)),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1546,(zp false [6,18,53] [] 0 0 (by decide)),Z1546,Z1546⟩,bk49.1.1.2.1.2.1,(zb 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 23 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u84 Z925 84),(zp true [22,25,41] [] 0 0 (by decide)),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1590,(R (zp false [9,18,23] [] 0 0 (by decide)) u88 88),Z1590,Z1590⟩,(m.sepC 49 (by decide))⟩,⟨⟨Z176,(zb 54 0 (by decide)),Z176,Z176⟩,⟨Z1138,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1138,Z1138⟩,⟨Z1840,(zp false [17,51,57] [] 0 0 (by decide)),Z1840,Z1840⟩,(zu 53 0 [61,37,21] (by decide))⟩,⟨⟨Z349,(R (R (zp true [47,62] [16] 1 0 (by decide)) u48 48) u112 112),Z349,Z349⟩,⟨Z1302,(zp false [29,57] [46] 0 0 (by decide)),Z1302,Z1302⟩,⟨Z2021,(zp false [24,30,33] [] 0 0 (by decide)),Z2021,Z2021⟩,(R (R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88) u128 128)⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1467,(zp false [5,17,30] [] 0 0 (by decide)),Z1467,Z1467⟩,bk107.1.2.1.2.2.2,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 28 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u84 Z1025 84),(R (R (zp true [25,28,47] [] 0 0 (by decide)) u48 48) u112 112),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1613,(zp false [9,24,30] [] 0 0 (by decide)),Z1613,Z1613⟩,bk113.1.2.2.2.1⟩,⟨⟨bk65.2.2.1.2.1.1,(m.conC 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1155,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1155,Z1155⟩,⟨Z1885,(zp false [18,29,54] [] 0 0 (by decide)),Z1885,Z1885⟩,(R (zl 53 1 [55,49,61,37,21] (by decide)) u126 126)⟩,⟨⟨Z366,(zp true [7,25,28] [] 0 0 (by decide)),Z366,Z366⟩,⟨(R Z1331 u28 28),(zp false [3,17,29] [] 0 0 (by decide)),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨Z2062,(zp false [29,53,54] [] 0 0 (by decide)),Z2062,Z2062⟩,(zu 57 0 [56,61,25] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1500,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),Z1500,Z1500⟩,bk45.1.2.1.2.1,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 38 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1089,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1089,Z1089⟩,⟨(R u64 (R u16 Z1645 16) 64),(zp false [17,18,53] [] 0 0 (by decide)),(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,bk113.2.1.1.2.2.2⟩,⟨⟨Z272,(zp true [21,37] [16] 0 0 (by decide)),Z272,Z272⟩,⟨Z1190,(zp false [3,39] [46] 0 1 (by decide)),Z1190,Z1190⟩,⟨Z1955,(zp false [20,29,39] [] 0 0 (by decide)),Z1955,Z1955⟩,(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R (zp true [7,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u92 Z1349 92),(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u45 bk43.1.2.1.1.2.1 45),bk43.2.2.2.2.1.2⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [14,22,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1526,(zp false [5,33,53] [] 0 0 (by decide)),Z1526,Z1526⟩,bk109.2.1.2.2.1,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1106,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1106,Z1106⟩,⟨Z1772,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z1772,Z1772⟩,bk49.2.1.2.2.1⟩,⟨⟨Z320,(R (R (zp true [26,47] [32] 0 1 (by decide)) u48 48) u112 112),Z320,Z320⟩,⟨(R Z1223 u20 20),(zp false [17,53] [46] 0 1 (by decide)),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1986,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z1986,Z1986⟩,(zu 55 0 [54,51,23] (by decide))⟩,⟨⟨Z484,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z484,Z484⟩,⟨(R u92 Z1394 92),(zp false [3,39,57] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,(zl 41 1 [40,43,45,33,57] (by decide)),bk109.2.2.1.2.2.1⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [21,25,28] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1567 u126 126),(zp false [6,29,33] [] 0 0 (by decide)),(R Z1567 u126 126),(R Z1567 u126 126)⟩,(R u49 (zl 48 0 [49,50,52,56,32,16] (by decide)) 49),(zb 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 24 1 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R Z958 u20 20),(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1600,(zp false [9,18,57] [] 0 0 (by decide)),Z1600,Z1600⟩,bk49.1.2.1.2.1⟩,⟨⟨(R u84 Z183 84),(zb 54 5 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1142 u88 88),(R (zp true [31,55,61] [] 0 0 (by decide)) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1850,(zp false [18,20,53] [] 0 0 (by decide)),Z1850,Z1850⟩,(zl 53 0 [52,49,61,37,21] (by decide))⟩,⟨⟨Z353,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z353,Z353⟩,⟨Z1307,(zp false [3,5,29] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨Z2038,(zp false [29,30,33] [] 0 0 (by decide)),Z2038,Z2038⟩,(R (R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88) u128 128)⟩,⟨⟨Z565,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z565,Z565⟩,⟨Z1475,(zp false [5,18,20] [] 0 0 (by decide)),Z1475,Z1475⟩,bk43.2.1.2.2.1.1,(R u64 (zu 63 0 [62,61,55] (by decide)) 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 30 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 (R u84 Z1035 84) 92),(zp true [25,31,41] [] 0 0 (by decide)),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1618,(zp false [9,29,51] [] 0 0 (by decide)),Z1618,Z1618⟩,bk113.1.2.1.2.1⟩,⟨⟨bk65.2.1.2.2.2.2,(m.conC 6 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1159,(R (R (R (zp true [47,55,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1159,Z1159⟩,⟨Z1889,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z1889,Z1889⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨(R u16 Z371 16),(R (zp true [7,25,61] [] 0 0 (by decide)) u126 126),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u92 Z1336 92),(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2081,(zp false [51,54,57] [] 0 0 (by decide)),Z2081,Z2081⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨(R Z665 u78 78),(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1507,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),Z1507,Z1507⟩,bk109.2.1.1.1.1,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 41 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1094,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1094,Z1094⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [17,20,29] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,(R (zl 51 0 [50,49,55,59,19] (by decide)) u20 20)⟩,⟨⟨Z286,(R (R (zp true [21,47] [32] 0 1 (by decide)) u48 48) u112 112),Z286,Z286⟩,⟨Z1194,(zp false [6,29] [40] 1 0 (by decide)),Z1194,Z1194⟩,⟨Z1965,(zp false [20,29,57] [] 0 0 (by decide)),Z1965,Z1965⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u78 78) u124 124),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1360,(zp false [3,29,30] [] 0 0 (by decide)),Z1360,Z1360⟩,(R u109 bk107.1.2.1.2.1.2 109),bk107.2.2.1.2.2.2⟩,⟨⟨(R u16 Z778 16),(R (R (zp true [14,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1532,(zp false [6,9,29] [] 0 0 (by decide)),Z1532,Z1532⟩,(R u45 bk43.2.2.1.1.2.1 45),(zb 11 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 48 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1110,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1110,Z1110⟩,⟨Z1780,(zp false [17,24,53] [] 0 0 (by decide)),Z1780,Z1780⟩,bk113.2.2.1.1.1⟩,⟨⟨Z330,(R (R (zp true [31,47] [16] 1 0 (by decide)) u48 48) u112 112),Z330,Z330⟩,⟨Z1254,(zp false [20,53] [46] 0 1 (by decide)),Z1254,Z1254⟩,⟨Z1990,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),Z1990,Z1990⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [11,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1440 92),(zp false [5,6,24] [] 0 0 (by decide)),(R u92 Z1440 92),(R u92 Z1440 92)⟩,(zl 41 1 [40,45,33,57,9] (by decide)),(R u64 (zu 61 0 [63,57,29] (by decide)) 64)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [21,25,55] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R Z1571 u78 78) u126 126),(zp false [6,29,54] [] 0 0 (by decide)),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,bk113.1.1.1.1.2.2,(zb 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 25 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u84 Z967 84),(zp true [22,31,55] [] 0 0 (by decide)),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1605,(zp false [9,20,53] [] 0 0 (by decide)),Z1605,Z1605⟩,bk49.1.2.2.2.2.2⟩,⟨⟨Z189,(zb 57 3 (by decide)),Z189,Z189⟩,⟨(R Z1147 u88 88),(R (R (R (zp true [35,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1859,(zp false [18,24,29] [] 0 0 (by decide)),Z1859,Z1859⟩,(zu 53 1 [55,49,37] (by decide))⟩,⟨⟨Z357,(zp true [7,14,22] [] 0 0 (by decide)),Z357,Z357⟩,⟨Z1315,(zp false [3,6,29] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z2046,(zp false [29,33,51] [] 0 0 (by decide)),Z2046,Z2046⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R u92 Z605 92),(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1492,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),Z1492,Z1492⟩,bk43.2.2.1.1.1,(R u64 (zu 63 0 [62,55,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 33 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1063,(R (zp true [25,31,61] [] 0 0 (by decide)) u126 126),Z1063,Z1063⟩,⟨Z1622,(zp false [9,30,53] [] 0 0 (by decide)),Z1622,Z1622⟩,bk49.2.1.2.1.1⟩,⟨⟨Z261,(zp true [7,21] [32] 0 0 (by decide)),Z261,Z261⟩,⟨Z1164,(R (R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1164,Z1164⟩,⟨bk109.1.1.2.1.1,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(zl 54 0 [55,52,62,38,22] (by decide))⟩,⟨⟨Z383,(zp true [7,31,37] [] 0 0 (by decide)),Z383,Z383⟩,⟨Z1340,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),Z1340,Z1340⟩,(zu 39 1 [37,35,7] (by decide)),(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨Z696,(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z696,Z696⟩,⟨Z1517,(zp false [5,29,30] [] 0 0 (by decide)),Z1517,Z1517⟩,bk109.1.2.1.1.2,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 41 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1098,(R (R (zp true [26,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1098,Z1098⟩,⟨Z1731,(zp false [17,20,53] [] 0 0 (by decide)),Z1731,Z1731⟩,(R u84 (zu 51 1 [50,55,19] (by decide)) 84)⟩,⟨⟨(R Z295 u78 78),(zp true [22,26] [16] 1 0 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1198 u88 88),(zp false [9,39] [40] 0 0 (by decide)),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1975,(zp false [20,51,53] [] 0 0 (by decide)),Z1975,Z1975⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R Z1382 u28 28),(zp false [3,29,53] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(zl 41 0 [40,43,45,57,9] (by decide)),(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1539,(zp false [6,17,29] [] 0 0 (by decide)),Z1539,Z1539⟩,bk49.1.1.1.1.2.2,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 51 1 (by decide)),Z141,Z141⟩,⟨Z1114,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1114,Z1114⟩,⟨bk43.1.1.2.1.2.2,(zp false [17,29,39] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,bk113.2.1.2.2.2.2⟩,⟨⟨Z334,(R (R (zp true [38,47] [32] 0 1 (by decide)) u48 48) u112 112),Z334,Z334⟩,⟨Z1261,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),Z1261,Z1261⟩,⟨Z1994,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z1994,Z1994⟩,(zu 55 0 [53,39,23] (by decide))⟩,⟨⟨(R Z511 u78 78),(R (R (R (zp true [11,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1445 92),(zp false [5,9,20] [] 0 0 (by decide)),(R u92 Z1445 92),(R u92 Z1445 92)⟩,bk107.1.2.2.2.2.2,(m.sepC 62 (by decide))⟩,⟨⟨(R Z904 u20 20),(zp true [21,31,37] [] 0 0 (by decide)),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1575,(zp false [9,17,18] [] 0 0 (by decide)),Z1575,Z1575⟩,bk113.1.1.2.1.2.1,(zb 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 20 5 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u84 Z921 84),(R (R (R (zp true [21,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1585,(zp false [9,17,30] [] 0 0 (by decide)),Z1585,Z1585⟩,bk113.1.2.1.1.2.1⟩,⟨⟨(R Z167 u20 20),(zb 53 1 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1129,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1129,Z1129⟩,⟨bk107.1.1.2.2.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(zu 53 0 [52,37,21] (by decide))⟩,⟨⟨Z346,(R (R (R (zp true [47,61] [16] 0 0 (by decide)) u48 48) u112 112) u126 126),Z346,Z346⟩,⟨Z1287,(zp false [29,53] [46] 0 0 (by decide)),Z1287,Z1287⟩,⟨Z2017,(zp false [24,29,53] [] 0 0 (by decide)),Z2017,Z2017⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u92 (R u84 Z1456 84) 92),(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),(R u92 (R u84 Z1456 84) 92),(R u92 (R u84 Z1456 84) 92)⟩,bk107.1.2.2.1.2.2,(zu 62 1 [58,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 26 2 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u84 Z1019 84),(R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1610,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),Z1610,Z1610⟩,bk113.1.2.1.2.2.2⟩,⟨⟨bk65.2.2.1.2.1.2,(m.conC 8 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1152,(R (R (R (zp true [38,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1152,Z1152⟩,⟨Z1876,(zp false [18,29,39] [] 0 0 (by decide)),Z1876,Z1876⟩,(zl 53 1 [52,55,49,37,21] (by decide))⟩,⟨⟨Z363,(zp true [7,21,37] [] 0 0 (by decide)),Z363,Z363⟩,⟨Z1326,(zp false [3,9,39] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨Z2052,(zp false [29,39,54] [] 0 0 (by decide)),Z2052,Z2052⟩,bk113.2.2.2.2.2.2⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1497,(zp false [5,20,51] [] 0 0 (by decide)),Z1497,Z1497⟩,bk45.1.2.2.1.2.1,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 35 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1076,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1076,Z1076⟩,⟨(R u64 Z1634 64),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),(R u64 Z1634 64),(R u64 Z1634 64)⟩,bk113.2.1.1.2.2.1⟩,⟨⟨Z268,(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u48 48) u78 78) u112 112),Z268,Z268⟩,⟨Z1187,(zp false [3,39] [40] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1939,(zp false [20,24,53] [] 0 0 (by decide)),Z1939,Z1939⟩,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨(R Z402 u88 88),(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u92 Z1346 92),(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),(R u92 Z1346 92),(R u92 Z1346 92)⟩,(R (zl 39 1 [38,37,47,55,7] (by decide)) u112 112),(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨Z764,(zp true [14,21,25] [] 0 0 (by decide)),Z764,Z764⟩,⟨Z1523,(zp false [5,29,54] [] 0 0 (by decide)),Z1523,Z1523⟩,bk45.2.1.2.1.2.1,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 44 0 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1103,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1103,Z1103⟩,⟨Z1755,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),Z1755,Z1755⟩,bk49.2.2.1.1.2.2⟩,⟨⟨Z300,(R (R (zp true [25,47] [32] 0 1 (by decide)) u48 48) u112 112),Z300,Z300⟩,⟨Z1215,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z1215,Z1215⟩,⟨Z1983,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),Z1983,Z1983⟩,(zu 55 0 [54,53,23] (by decide))⟩,⟨⟨Z475,(zp true [11,26,37] [] 0 0 (by decide)),Z475,Z475⟩,⟨(R u92 Z1389 92),(zp false [3,39,51] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,(zu 41 1 [45,33,9] (by decide)),bk109.2.2.2.2.2.2⟩,⟨⟨(R u16 Z794 16),(zp true [21,22,28] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1547,(zp false [6,20,29] [] 0 0 (by decide)),Z1547,Z1547⟩,bk49.1.1.2.1.2.2,(zb 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 23 3 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z934,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z934,Z934⟩,⟨Z1593,(zp false [9,18,24] [] 0 0 (by decide)),Z1593,Z1593⟩,bk49.1.2.1.2.2.2⟩,⟨⟨(R u84 Z177 84),(zb 54 1 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1139,(R (R (R (zp true [31,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1139,Z1139⟩,⟨Z1841,(zp false [17,53,57] [] 0 0 (by decide)),Z1841,Z1841⟩,(zl 53 0 [52,55,49,61,37] (by decide))⟩,⟨⟨Z350,(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u112 112),Z350,Z350⟩,⟨Z1304,(zp false [3,5,6] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨Z2026,(zp false [24,30,53] [] 0 0 (by decide)),Z2026,Z2026⟩,(R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1468,(zp false [5,17,51] [] 0 0 (by decide)),Z1468,Z1468⟩,bk107.1.2.1.2.2.1,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 28 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u92 (R u84 Z1029 84) 92),(zp true [25,28,55] [] 0 0 (by decide)),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1614,(zp false [9,24,53] [] 0 0 (by decide)),Z1614,Z1614⟩,bk113.1.2.2.1.2.2⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 7 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1156,(R (R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1156,Z1156⟩,⟨Z1886,(zp false [18,29,57] [] 0 0 (by decide)),Z1886,Z1886⟩,(m.sepC 54 (by decide))⟩,⟨⟨(R u16 Z367 16),(R (R (zp true [7,25,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1333 u28 28),(zp false [3,17,39] [] 0 0 (by decide)),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2076,(zp false [29,53,57] [] 0 0 (by decide)),Z2076,Z2076⟩,(zu 57 0 [56,41,25] (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1501,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),Z1501,Z1501⟩,bk45.2.1.1.2.2.2,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 38 3 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1090,(R (zp true [25,55,61] [] 0 0 (by decide)) u126 126),Z1090,Z1090⟩,⟨(R u92 Z1652 92),(zp false [17,18,57] [] 0 0 (by decide)),(R u92 Z1652 92),(R u92 Z1652 92)⟩,bk113.2.1.1.1.2.1⟩,⟨⟨Z276,(zp true [21,37] [16] 1 0 (by decide)),Z276,Z276⟩,⟨Z1191,(zp false [5,29] [40] 1 0 (by decide)),Z1191,Z1191⟩,⟨Z1956,(zp false [20,29,51] [] 0 0 (by decide)),Z1956,Z1956⟩,(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨Z406,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z406,Z406⟩,⟨Z1350,(zp false [3,24,29] [] 0 0 (by decide)),Z1350,Z1350⟩,(R u109 bk107.1.2.1.1.2.1 109),bk43.2.2.2.1.2.1⟩,⟨⟨(R Z774 u80 80),(zp true [14,25,26] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1527,(zp false [5,51,53] [] 0 0 (by decide)),Z1527,Z1527⟩,(R (R (R (zl 45 1 [47,41,37,61,13] (by decide)) u78 78) u112 112) u126 126),(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 10 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1107,(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),Z1107,Z1107⟩,⟨Z1774,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z1774,Z1774⟩,bk113.2.2.1.2.1⟩,⟨⟨Z326,(zp true [28,31] [16] 1 0 (by decide)),Z326,Z326⟩,⟨(R Z1224 u20 20),(zp false [18,29] [40] 1 0 (by decide)),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1987,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z1987,Z1987⟩,(R u64 (zu 55 0 [54,63,39] (by decide)) 64)⟩,⟨⟨Z485,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z485,Z485⟩,⟨(R u92 Z1395 92),(zp false [5,6,9] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,(zl 41 1 [40,43,45,33,9] (by decide)),bk109.2.2.1.2.1⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [21,25,31] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R Z1568 u78 78) u126 126),(zp false [6,29,39] [] 0 0 (by decide)),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,bk113.1.1.1.2.1,(zb 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 24 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z959 u20 20),(R (R (zp true [22,28,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1601,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),Z1601,Z1601⟩,bk49.1.2.2.2.1⟩,⟨⟨(R u84 Z184 84),(m.conC 9 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1143 u88 88),(R (R (zp true [31,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1852,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z1852,Z1852⟩,(zl 53 0 [55,49,61,37,21] (by decide))⟩,⟨⟨Z354,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z354,Z354⟩,⟨Z1312,(zp false [3,5,39] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2041,(zp false [29,30,39] [] 0 0 (by decide)),Z2041,Z2041⟩,(m.sepC 56 (by decide))⟩,⟨⟨(R u16 Z576 16),(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1477,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),Z1477,Z1477⟩,bk43.2.1.2.1.1,(R u64 (zu 63 0 [62,61,31] (by decide)) 64)⟩⟩,⟨⟨⟨Z35,(zb 30 3 (by decide)),Z35,Z35⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R (zp true [25,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1619,(zp false [9,29,53] [] 0 0 (by decide)),Z1619,Z1619⟩,(zl 49 1 [51,53,57,33,17] (by decide))⟩,⟨⟨bk65.2.2.1.1.1,(zb 62 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1160,(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1160,Z1160⟩,⟨Z1890,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),Z1890,Z1890⟩,(zl 54 0 [55,52,50,62,38] (by decide))⟩,⟨⟨Z372,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z372,Z372⟩,⟨(R u92 Z1337 92),(zp false [3,18,29] [] 0 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2082,(zp false [53,54,57] [] 0 0 (by decide)),Z2082,Z2082⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨(R u16 Z682 16),(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1509,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),Z1509,Z1509⟩,bk109.1.2.2.1.2,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 41 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1095,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z1095,Z1095⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [17,20,30] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,(R (zl 51 0 [50,49,55,35,19] (by decide)) u20 20)⟩,⟨⟨Z289,(zp true [21,55] [32] 0 0 (by decide)),Z289,Z289⟩,⟨(R Z1195 u88 88),(zp false [6,29] [46] 0 1 (by decide)),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1970,(zp false [20,30,39] [] 0 0 (by decide)),Z1970,Z1970⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [11,14,47] [] 0 0 (by decide)) u48 48) u112 112),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1371,(zp false [3,29,33] [] 0 0 (by decide)),Z1371,Z1371⟩,(m.sepC 41 (by decide)),bk107.2.2.2.2.2.2⟩,⟨⟨(R u16 Z779 16),(R (R (zp true [14,28,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1536,(zp false [6,9,57] [] 0 0 (by decide)),Z1536,Z1536⟩,(R u109 bk107.2.2.1.1.2.2 109),(zb 11 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 48 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1111,(R (R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1111,Z1111⟩,⟨Z1781,(zp false [17,24,57] [] 0 0 (by decide)),Z1781,Z1781⟩,bk113.2.2.2.1.1⟩,⟨⟨Z331,(R (R (zp true [31,47] [32] 0 1 (by decide)) u48 48) u112 112),Z331,Z331⟩,⟨Z1255,(R (zp false [23,29] [40] 0 0 (by decide)) u88 88),Z1255,Z1255⟩,⟨Z1991,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z1991,Z1991⟩,(zu 55 0 [53,51,23] (by decide))⟩,⟨⟨(R Z507 u78 78),(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 (R u84 Z1441 84) 92),(zp false [5,6,29] [] 0 0 (by decide)),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,bk43.1.2.2.2.2.2,(R u64 (zu 61 0 [63,53,29] (by decide)) 64)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [21,25,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1572,(zp false [6,29,57] [] 0 0 (by decide)),Z1572,Z1572⟩,bk113.1.1.1.1.2.1,(zb 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 25 4 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u84 Z968 84),(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1606,(zp false [9,20,57] [] 0 0 (by decide)),Z1606,Z1606⟩,bk49.1.2.2.2.2.1⟩,⟨⟨Z194,(m.conC 2 (by decide)),Z194,Z194⟩,⟨Z1148,(R (R (R (zp true [35,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1148,Z1148⟩,⟨Z1866,(zp false [18,24,30] [] 0 0 (by decide)),Z1866,Z1866⟩,(zu 53 1 [55,49,21] (by decide))⟩,⟨⟨(R u16 Z358 16),(zp true [7,14,31] [] 0 0 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1316,(zp false [3,6,39] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2047,(zp false [29,33,53] [] 0 0 (by decide)),Z2047,Z2047⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R u92 Z607 92),(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1493,(zp false [5,20,24] [] 0 0 (by decide)),Z1493,Z1493⟩,bk107.2.1.2.1.2.1,(R u64 (zu 63 0 [61,59,55] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 33 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1064,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1064,Z1064⟩,⟨Z1624,(zp false [9,30,57] [] 0 0 (by decide)),Z1624,Z1624⟩,bk49.2.1.1.2.2.2⟩,⟨⟨Z262,(R (R (zp true [7,47] [32] 0 1 (by decide)) u48 48) u112 112),Z262,Z262⟩,⟨Z1166,(R (R (R (zp true [47,61,62] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1166,Z1166⟩,⟨bk109.1.1.2.2.1,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(zl 54 0 [55,50,62,38,22] (by decide))⟩,⟨⟨Z386,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z386,Z386⟩,⟨Z1341,(zp false [3,20,29] [] 0 0 (by decide)),Z1341,Z1341⟩,(zu 39 1 [37,55,7] (by decide)),(R (R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124) u126 126)⟩,⟨⟨Z724,(R (R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u48 48) u78 78) u112 112) u124 124),Z724,Z724⟩,⟨Z1518,(zp false [5,29,33] [] 0 0 (by decide)),Z1518,Z1518⟩,bk109.2.1.2.1.1,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 42 0 (by decide)),Z87,Z87⟩,⟨Z1099,(R (R (zp true [26,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1099,Z1099⟩,⟨Z1742,(zp false [17,20,57] [] 0 0 (by decide)),Z1742,Z1742⟩,(R u84 (zu 51 1 [49,55,19] (by decide)) 84)⟩,⟨⟨Z296,(R (R (zp true [22,47] [16] 1 0 (by decide)) u48 48) u112 112),Z296,Z296⟩,⟨(R Z1199 u88 88),(zp false [9,57] [40] 0 0 (by decide)),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1976,(zp false [20,53,57] [] 0 0 (by decide)),Z1976,Z1976⟩,(m.sepC 55 (by decide))⟩,⟨⟨Z455,(zp true [11,21,62] [] 0 0 (by decide)),Z455,Z455⟩,⟨(R Z1383 u28 28),(zp false [3,29,54] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(zl 41 0 [40,43,33,57,9] (by decide)),(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨(R u16 Z785 16),(R (R (R (zp true [14,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1540,(zp false [6,17,53] [] 0 0 (by decide)),Z1540,Z1540⟩,bk49.1.1.1.2.1,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 51 2 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1115,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1115,Z1115⟩,⟨bk107.1.1.2.1.2.2,(zp false [17,29,51] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,bk113.2.1.2.2.2.1⟩,⟨⟨Z335,(R (R (zp true [41,47] [32] 0 1 (by decide)) u48 48) u112 112),Z335,Z335⟩,⟨Z1275,(zp false [29,39] [40] 0 0 (by decide)),Z1275,Z1275⟩,⟨Z1995,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),Z1995,Z1995⟩,(R u64 (zu 55 0 [51,63,39] (by decide)) 64)⟩,⟨⟨Z512,(R (R (R (zp true [11,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z512,Z512⟩,⟨(R u92 (R u84 Z1447 84) 92),(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,bk107.1.2.2.2.1.2,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨(R Z905 u20 20),(R (R (zp true [21,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1577,(zp false [9,17,20] [] 0 0 (by decide)),Z1577,Z1577⟩,bk113.1.2.1.1.1,(zb 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 23 0 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u84 Z922 84),(R (R (zp true [21,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1586,(zp false [9,17,53] [] 0 0 (by decide)),Z1586,Z1586⟩,bk113.1.1.1.1.1⟩,⟨⟨Z172,(zb 53 2 (by decide)),Z172,Z172⟩,⟨Z1130,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z1130,Z1130⟩,⟨Z1833,(zp false [17,30,57] [] 0 0 (by decide)),Z1833,Z1833⟩,(zu 53 0 [55,37,21] (by decide))⟩,⟨⟨Z347,(R (R (R (zp true [47,61] [32] 0 0 (by decide)) u48 48) u112 112) u126 126),Z347,Z347⟩,⟨Z1299,(zp false [29,53] [46] 0 1 (by decide)),Z1299,Z1299⟩,⟨Z2018,(zp false [24,29,54] [] 0 0 (by decide)),Z2018,Z2018⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R (R u92 Z1462 92) u124 124),(zp false [5,17,24] [] 0 0 (by decide)),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,bk107.1.2.2.1.1,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 26 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u92 (R u84 Z1023 84) 92),(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1611,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),Z1611,Z1611⟩,bk113.1.2.1.2.2.1⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 59 5 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1153,(R (R (R (zp true [38,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1153,Z1153⟩,⟨Z1877,(zp false [18,29,51] [] 0 0 (by decide)),Z1877,Z1877⟩,(R (zl 53 1 [52,55,61,37,21] (by decide)) u126 126)⟩,⟨⟨(R u16 Z364 16),(zp true [7,22,25] [] 0 0 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1327,(zp false [3,9,57] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨Z2053,(zp false [29,51,53] [] 0 0 (by decide)),Z2053,Z2053⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u124 124),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1498,(zp false [5,20,53] [] 0 0 (by decide)),Z1498,Z1498⟩,bk45.1.2.1.2.2.2,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 37 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1077,(R (R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1077,Z1077⟩,⟨(R u64 (R u16 Z1635 16) 64),(zp false [17,18,24] [] 0 0 (by decide)),(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,bk113.2.1.1.2.1⟩,⟨⟨Z269,(R (R (zp true [14,47] [16] 1 0 (by decide)) u48 48) u112 112),Z269,Z269⟩,⟨Z1188,(zp false [3,39] [40] 1 0 (by decide)),Z1188,Z1188⟩,⟨Z1943,(zp false [20,29,30] [] 0 0 (by decide)),Z1943,Z1943⟩,(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u92 Z1347 92),(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R (zl 39 1 [38,35,47,55,7] (by decide)) u112 112),(R (R (zl 57 1 [59,61,49,41,25] (by decide)) u124 124) u126 126)⟩,⟨⟨Z767,(R (R (zp true [14,21,47] [] 0 0 (by decide)) u48 48) u112 112),Z767,Z767⟩,⟨Z1524,(zp false [5,29,57] [] 0 0 (by decide)),Z1524,Z1524⟩,bk45.2.1.2.1.1,(zb 8 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 44 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1104,(R (zp true [26,55,59] [] 0 0 (by decide)) u124 124),Z1104,Z1104⟩,⟨Z1756,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),Z1756,Z1756⟩,bk49.2.1.2.2.2.2⟩,⟨⟨Z310,(zp true [25,55] [32] 0 0 (by decide)),Z310,Z310⟩,⟨Z1217,(zp false [17,29] [40] 1 0 (by decide)),Z1217,Z1217⟩,⟨Z1984,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),Z1984,Z1984⟩,(R u64 (zu 55 0 [54,51,63] (by decide)) 64)⟩,⟨⟨Z478,(zp true [11,26,41] [] 0 0 (by decide)),Z478,Z478⟩,⟨(R u92 Z1390 92),(zp false [3,39,53] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,(zu 41 1 [45,57,9] (by decide)),bk109.2.2.2.2.2.1⟩,⟨⟨(R (R u16 Z802 16) u48 48),(zp true [21,22,37] [] 0 0 (by decide)),(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨Z1550,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z1550,Z1550⟩,bk49.1.1.2.2.2.2,(zb 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 23 5 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z936,(zp true [22,25,55] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1594,(zp false [9,18,29] [] 0 0 (by decide)),Z1594,Z1594⟩,bk49.1.2.2.1.1⟩,⟨⟨Z178,(zb 54 2 (by decide)),Z178,Z178⟩,⟨Z1140,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1140,Z1140⟩,⟨Z1847,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z1847,Z1847⟩,(zl 53 0 [52,55,49,61,21] (by decide))⟩,⟨⟨Z351,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u48 48) u112 112),Z351,Z351⟩,⟨Z1305,(zp false [3,5,20] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨Z2029,(zp false [24,30,57] [] 0 0 (by decide)),Z2029,Z2029⟩,(R (R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88) u128 128)⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1471,(zp false [5,17,53] [] 0 0 (by decide)),Z1471,Z1471⟩,bk107.2.1.1.2.1.2,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 29 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u92 (R u84 Z1030 84) 92),(R (zp true [25,28,59] [] 0 0 (by decide)) u124 124),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1616,(zp false [9,24,57] [] 0 0 (by decide)),Z1616,Z1616⟩,bk113.2.1.1.1.1⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 61 2 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1157,(R (R (R (zp true [41,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1157,Z1157⟩,⟨Z1887,(zp false [18,53,54] [] 0 0 (by decide)),Z1887,Z1887⟩,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨Z369,(zp true [7,25,55] [] 0 0 (by decide)),Z369,Z369⟩,⟨(R u92 Z1334 92),(zp false [3,17,57] [] 0 0 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2078,(zp false [29,54,57] [] 0 0 (by decide)),Z2078,Z2078⟩,(zu 57 0 [59,61,49] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1503,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),Z1503,Z1503⟩,(R u45 (zl 44 0 [45,46,40,36,60,12] (by decide)) 45),(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 38 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1091,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u48 48) u112 112),Z1091,Z1091⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,(zl 50 1 [51,54,58,34,18] (by decide))⟩,⟨⟨Z277,(zp true [21,37] [32] 0 0 (by decide)),Z277,Z277⟩,⟨Z1192,(zp false [5,53] [46] 0 1 (by decide)),Z1192,Z1192⟩,⟨Z1962,(zp false [20,29,53] [] 0 0 (by decide)),Z1962,Z1962⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1351,(zp false [3,24,39] [] 0 0 (by decide)),Z1351,Z1351⟩,(R u109 bk107.1.2.1.1.2.2 109),bk43.2.2.2.2.2.1⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [14,25,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1529,(zp false [5,53,57] [] 0 0 (by decide)),Z1529,Z1529⟩,(R u45 bk43.2.2.1.1.2.2 45),(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 48 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1108,(R (R (zp true [28,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1108,Z1108⟩,⟨Z1775,(zp false [17,24,29] [] 0 0 (by decide)),Z1775,Z1775⟩,bk113.2.2.1.1.2.2⟩,⟨⟨Z328,(R (R (zp true [28,47] [16] 1 0 (by decide)) u48 48) u112 112),Z328,Z328⟩,⟨(R Z1226 u20 20),(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1988,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z1988,Z1988⟩,(R u64 (zu 55 0 [54,63,23] (by decide)) 64)⟩,⟨⟨Z489,(R (R (zp true [11,28,47] [] 0 0 (by decide)) u48 48) u112 112),Z489,Z489⟩,⟨Z1397,(zp false [5,6,17] [] 0 0 (by decide)),Z1397,Z1397⟩,(zl 41 1 [40,43,45,57,9] (by decide)),(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [21,25,37] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R Z1569 u78 78) u126 126),(zp false [6,29,51] [] 0 0 (by decide)),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,bk113.1.1.1.2.2.1,(zb 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 24 3 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z960 u20 20),(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1602,(zp false [9,20,29] [] 0 0 (by decide)),Z1602,Z1602⟩,bk49.1.2.2.1.2.2⟩,⟨⟨(R u84 Z186 84),(zb 56 1 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1144 u88 88),(R (R (zp true [35,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1853,(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),Z1853,Z1853⟩,(zu 53 1 [52,55,37] (by decide))⟩,⟨⟨(R u16 Z355 16),(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1313,(zp false [3,5,53] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z2043,(zp false [29,30,53] [] 0 0 (by decide)),Z2043,Z2043⟩,bk49.2.2.2.1.1⟩,⟨⟨(R Z589 u28 28),(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1489,(zp false [5,18,29] [] 0 0 (by decide)),Z1489,Z1489⟩,bk43.2.1.1.2.2.2,(R u64 (zu 63 0 [62,59,55] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 5 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1042,(zp true [25,31,55] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1620,(zp false [9,29,54] [] 0 0 (by decide)),Z1620,Z1620⟩,(m.sepC 50 (by decide))⟩,⟨⟨Z247,(zb 62 2 (by decide)),Z247,Z247⟩,⟨Z1161,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u48 48) u112 112),Z1161,Z1161⟩,⟨bk45.1.1.2.2.1,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(zl 54 0 [55,52,50,62,22] (by decide))⟩,⟨⟨(R u16 Z373 16),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1338,(zp false [3,18,30] [] 0 0 (by decide)),Z1338,Z1338⟩,(zu 39 1 [38,55,7] (by decide)),(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨(R u16 Z683 16),(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1515,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),Z1515,Z1515⟩,bk109.1.2.2.1.1,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 41 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1096,(R (R (zp true [26,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1096,Z1096⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [17,20,39] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,(R (zl 51 0 [50,55,59,35,19] (by decide)) u20 20)⟩,⟨⟨Z292,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),Z292,Z292⟩,⟨(R Z1196 u88 88),(zp false [9,17] [40] 0 0 (by decide)),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1972,(zp false [20,30,53] [] 0 0 (by decide)),Z1972,Z1972⟩,(zl 54 1 [55,52,50,62,22] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1378,(zp false [3,29,39] [] 0 0 (by decide)),Z1378,Z1378⟩,(zu 41 0 [45,57,9] (by decide)),bk107.2.2.2.2.2.1⟩,⟨⟨(R u16 Z780 16),(R (R (zp true [14,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1537,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),Z1537,Z1537⟩,(R u109 bk107.2.2.1.2.1.1 109),(zb 13 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 48 5 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1112,(R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1112,Z1112⟩,⟨Z1782,(zp false [17,29,30] [] 0 0 (by decide)),Z1782,Z1782⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z332,(R (R (zp true [35,47] [32] 0 1 (by decide)) u48 48) u112 112),Z332,Z332⟩,⟨Z1258,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z1258,Z1258⟩,⟨Z1992,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Z1992,Z1992⟩,(R u64 (zu 55 0 [53,63,39] (by decide)) 64)⟩,⟨⟨(R Z508 u78 78),(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1442 92),(zp false [5,6,57] [] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,bk43.2.1.1.2.1.2,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [21,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1573,(zp false [6,30,57] [] 0 0 (by decide)),Z1573,Z1573⟩,bk113.1.1.2.1.2.2,(zb 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 25 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z988,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z988,Z988⟩,⟨Z1607,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),Z1607,Z1607⟩,bk49.1.2.1.1.2.2⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 59 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1149,(R (R (R (zp true [37,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1149,Z1149⟩,⟨Z1870,(zp false [18,24,57] [] 0 0 (by decide)),Z1870,Z1870⟩,(zu 53 1 [55,37,21] (by decide))⟩,⟨⟨Z359,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u48 48) u112 112),Z359,Z359⟩,⟨Z1317,(zp false [3,9,17] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨Z2048,(zp false [29,33,54] [] 0 0 (by decide)),Z2048,Z2048⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R Z613 u80 80),(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1494,(zp false [5,20,29] [] 0 0 (by decide)),Z1494,Z1494⟩,bk107.2.1.2.1.1,(R u64 (zu 63 0 [61,59,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 33 2 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1065,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1065,Z1065⟩,⟨Z1625,(zp false [9,53,57] [] 0 0 (by decide)),Z1625,Z1625⟩,bk49.2.1.1.1.2.1⟩,⟨⟨Z263,(R (R (zp true [11,47] [16] 1 0 (by decide)) u48 48) u112 112),Z263,Z263⟩,⟨Z1167,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1167,Z1167⟩,⟨bk109.1.1.2.1.2,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(zu 54 1 [55,52,62] (by decide))⟩,⟨⟨Z392,(zp true [7,31,55] [] 0 0 (by decide)),Z392,Z392⟩,⟨Z1342,(zp false [3,20,30] [] 0 0 (by decide)),Z1342,Z1342⟩,(zu 39 1 [35,55,7] (by decide)),(R (R (zl 57 1 [56,59,61,49,25] (by decide)) u124 124) u126 126)⟩,⟨⟨(R u16 Z732 16),(R (R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u48 48) u78 78) u112 112) u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1519,(zp false [5,29,39] [] 0 0 (by decide)),Z1519,Z1519⟩,(R u109 (zl 44 1 [45,46,40,36,60,12] (by decide)) 109),(zb 5 0 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 42 2 (by decide)),Z88,Z88⟩,⟨Z1100,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1100,Z1100⟩,⟨Z1743,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),Z1743,Z1743⟩,(R u84 (zu 51 1 [55,35,19] (by decide)) 84)⟩,⟨⟨(R Z297 u78 78),(R (R (zp true [22,47] [32] 0 1 (by decide)) u48 48) u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1204,(zp false [9,57] [40] 1 0 (by decide)),Z1204,Z1204⟩,⟨Z1979,(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),Z1979,Z1979⟩,(zu 55 0 [54,53,51] (by decide))⟩,⟨⟨Z459,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u48 48) u112 112),Z459,Z459⟩,⟨(R Z1385 u28 28),(zp false [3,29,57] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(zu 41 1 [43,45,57] (by decide)),(m.sepC 60 (by decide))⟩,⟨⟨(R u16 Z788 16),(R (R (R (zp true [14,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1541,(zp false [6,17,57] [] 0 0 (by decide)),Z1541,Z1541⟩,bk49.1.1.1.2.2.1,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 51 4 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1126,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1126,Z1126⟩,⟨bk107.1.1.2.2.1.2,(zp false [17,29,53] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨Z336,(R (R (zp true [47,55] [32] 0 1 (by decide)) u48 48) u112 112),Z336,Z336⟩,⟨Z1276,(zp false [29,51] [40] 1 0 (by decide)),Z1276,Z1276⟩,⟨Z1996,(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),Z1996,Z1996⟩,(R u64 (zu 55 0 [51,63,23] (by decide)) 64)⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u112 112),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u92 (R u84 Z1450 84) 92),(zp false [5,9,53] [] 0 0 (by decide)),(R u92 (R u84 Z1450 84) 92),(R u92 (R u84 Z1450 84) 92)⟩,bk107.2.1.1.1.1,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R Z906 u20 20),(zp true [21,37,55] [] 0 0 (by decide)),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1579,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),Z1579,Z1579⟩,bk113.1.1.2.2.2.2,(zb 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 23 1 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨(R u84 Z924 84),(zp true [22,25,28] [] 0 0 (by decide)),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1589,(zp false [9,17,57] [] 0 0 (by decide)),Z1589,Z1589⟩,(R u113 (zl 48 1 [49,50,52,56,32,16] (by decide)) 113)⟩,⟨⟨(R u84 Z173 84),(zb 53 5 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1131,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),Z1131,Z1131⟩,⟨Z1837,(zp false [17,51,53] [] 0 0 (by decide)),Z1837,Z1837⟩,(zu 53 0 [49,61,37] (by decide))⟩,⟨⟨Z348,(R (R (R (zp true [47,61] [32] 0 1 (by decide)) u48 48) u112 112) u126 126),Z348,Z348⟩,⟨Z1301,(zp false [29,57] [40] 0 0 (by decide)),Z1301,Z1301⟩,⟨Z2020,(zp false [24,29,57] [] 0 0 (by decide)),Z2020,Z2020⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1466,(zp false [5,17,29] [] 0 0 (by decide)),Z1466,Z1466⟩,bk107.2.1.1.2.1.1,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 26 5 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u92 (R u84 Z1024 84) 92),(R (R (zp true [25,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1612,(zp false [9,24,29] [] 0 0 (by decide)),Z1612,Z1612⟩,bk113.1.2.2.2.2.1⟩,⟨⟨bk65.2.2.1.1.2.2,(m.conC 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1154,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1154,Z1154⟩,⟨Z1884,(zp false [18,29,53] [] 0 0 (by decide)),Z1884,Z1884⟩,(R (zl 53 1 [52,49,61,37,21] (by decide)) u126 126)⟩,⟨⟨Z365,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u48 48) u112 112),Z365,Z365⟩,⟨(R Z1330 u28 28),(zp false [3,17,24] [] 0 0 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2056,(zp false [29,51,54] [] 0 0 (by decide)),Z2056,Z2056⟩,(m.sepC 57 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [13,28,61] [] 0 0 (by decide)) u78 78) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1499,(zp false [5,20,57] [] 0 0 (by decide)),Z1499,Z1499⟩,bk45.1.2.1.2.2.1,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 37 4 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1083,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1083,Z1083⟩,⟨(R u16 Z1639 16),(zp false [17,18,29] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,bk113.2.1.1.1.2.2⟩,⟨⟨Z270,(R (R (zp true [14,47] [32] 0 1 (by decide)) u48 48) u112 112),Z270,Z270⟩,⟨Z1189,(zp false [3,39] [46] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1953,(zp false [20,29,33] [] 0 0 (by decide)),Z1953,Z1953⟩,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R (zp true [7,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u92 Z1348 92),(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R (zl 39 1 [37,35,47,55,7] (by decide)) u112 112),(m.sepC 58 (by decide))⟩,⟨⟨(R Z772 u80 80),(zp true [14,22,25] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1525,(zp false [5,30,53] [] 0 0 (by decide)),Z1525,Z1525⟩,bk45.2.2.1.2.1,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 44 2 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1105,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),Z1105,Z1105⟩,⟨Z1768,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z1768,Z1768⟩,bk49.2.2.1.2.1⟩,⟨⟨Z314,(R (R (zp true [26,47] [16] 1 0 (by decide)) u48 48) u112 112),Z314,Z314⟩,⟨(R Z1222 u20 20),(zp false [17,29] [46] 0 1 (by decide)),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1985,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z1985,Z1985⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨Z480,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z480,Z480⟩,⟨(R u92 Z1391 92),(zp false [3,39,54] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,(zu 41 1 [33,57,9] (by decide)),bk109.2.2.2.2.1⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [21,22,47] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1566 u78 78),(zp false [6,24,29] [] 0 0 (by decide)),(R Z1566 u78 78),(R Z1566 u78 78)⟩,bk49.1.1.2.2.2.1,(zb 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 24 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R Z957 u20 20),(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1596,(zp false [9,18,53] [] 0 0 (by decide)),Z1596,Z1596⟩,bk49.1.2.1.2.2.1⟩,⟨⟨(R u84 Z179 84),(m.conC 3 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1141,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1141,Z1141⟩,⟨Z1849,(zp false [18,20,29] [] 0 0 (by decide)),Z1849,Z1849⟩,(zl 53 0 [52,55,49,37,21] (by decide))⟩,⟨⟨Z352,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z352,Z352⟩,⟨Z1306,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),Z1306,Z1306⟩,⟨Z2032,(zp false [24,53,57] [] 0 0 (by decide)),Z2032,Z2032⟩,(R (R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88) u128 128)⟩,⟨⟨Z559,(R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z559,Z559⟩,⟨Z1474,(zp false [5,17,57] [] 0 0 (by decide)),Z1474,Z1474⟩,(R u107 (zl 42 1 [43,40,46,34,58,10] (by decide)) 107),(R u64 (zu 63 0 [62,61,59] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 29 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u84 Z1031 84),(zp true [25,31,37] [] 0 0 (by decide)),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1617,(zp false [9,29,33] [] 0 0 (by decide)),Z1617,Z1617⟩,bk113.1.2.2.2.2.2⟩,⟨⟨bk65.2.2.2.1.1,(zb 61 4 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1158,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1158,Z1158⟩,⟨Z1888,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z1888,Z1888⟩,(zu 54 0 [52,62,38] (by decide))⟩,⟨⟨(R u16 Z370 16),(R (zp true [7,25,59] [] 0 0 (by decide)) u124 124),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u92 Z1335 92),(zp false [3,18,20] [] 0 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2079,(zp false [51,53,57] [] 0 0 (by decide)),Z2079,Z2079⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1506,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),Z1506,Z1506⟩,bk109.1.2.2.2.1,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 38 5 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1093,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1093,Z1093⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [17,20,24] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,(m.sepC 51 (by decide))⟩,⟨⟨Z285,(R (R (zp true [21,47] [16] 1 0 (by decide)) u48 48) u112 112),Z285,Z285⟩,⟨Z1193,(zp false [6,29] [40] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z1964,(zp false [20,29,54] [] 0 0 (by decide)),Z1964,Z1964⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z429,(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z429,Z429⟩,⟨Z1353,(zp false [3,24,57] [] 0 0 (by decide)),Z1353,Z1353⟩,(R u109 bk107.1.2.1.2.1.1 109),bk107.2.2.2.1.1⟩,⟨⟨Z776,(zp true [14,25,62] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1531,(zp false [6,9,17] [] 0 0 (by decide)),Z1531,Z1531⟩,(R u45 bk43.2.2.1.2.1.1 45),(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 48 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1109,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1109,Z1109⟩,⟨Z1777,(zp false [17,24,30] [] 0 0 (by decide)),Z1777,Z1777⟩,bk113.2.2.1.1.2.1⟩,⟨⟨Z329,(R (R (zp true [28,47] [32] 0 1 (by decide)) u48 48) u112 112),Z329,Z329⟩,⟨(R Z1227 u20 20),(zp false [20,29] [46] 0 1 (by decide)),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1989,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z1989,Z1989⟩,(R u64 (zu 55 0 [53,51,63] (by decide)) 64)⟩,⟨⟨Z500,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z500,Z500⟩,⟨Z1412,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),Z1412,Z1412⟩,(zl 41 1 [40,43,33,57,9] (by decide)),(R u64 (zu 61 0 [63,57,53] (by decide)) 64)⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R Z1570 u78 78) u126 126),(zp false [6,29,53] [] 0 0 (by decide)),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,bk113.1.1.1.2.2.2,(zb 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 25 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z962,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z962,Z962⟩,⟨Z1604,(zp false [9,20,30] [] 0 0 (by decide)),Z1604,Z1604⟩,bk49.1.2.2.1.2.1⟩,⟨⟨(R u84 Z187 84),(zb 57 0 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1145 u88 88),(R (R (zp true [35,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1856,(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),Z1856,Z1856⟩,(zu 53 1 [52,55,21] (by decide))⟩,⟨⟨Z356,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),Z356,Z356⟩,⟨Z1314,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),Z1314,Z1314⟩,⟨Z2044,(zp false [29,30,54] [] 0 0 (by decide)),Z2044,Z2044⟩,(zl 56 0 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u92 Z594 92),(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1490,(zp false [5,18,53] [] 0 0 (by decide)),Z1490,Z1490⟩,bk43.2.1.1.2.2.1,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 11 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1044,(R (zp true [25,31,59] [] 0 0 (by decide)) u124 124),Z1044,Z1044⟩,⟨Z1621,(zp false [9,29,57] [] 0 0 (by decide)),Z1621,Z1621⟩,bk49.2.1.2.1.2.1⟩,⟨⟨Z251,(zb 62 3 (by decide)),Z251,Z251⟩,⟨Z1163,(R (R (R (R (zp true [47,59,61] [] 0 0 (by decide)) u48 48) u112 112) u124 124) u126 126),Z1163,Z1163⟩,⟨bk45.1.2.1.1.2.1,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,(zl 54 0 [55,52,50,38,22] (by decide))⟩,⟨⟨Z380,(zp true [7,31,35] [] 0 0 (by decide)),Z380,Z380⟩,⟨Z1339,(zp false [3,18,39] [] 0 0 (by decide)),Z1339,Z1339⟩,(zu 39 1 [37,35,55] (by decide)),(zl 57 0 [56,59,61,49,25] (by decide))⟩,⟨⟨Z688,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u78 78) u124 124),Z688,Z688⟩,⟨Z1516,(zp false [5,24,53] [] 0 0 (by decide)),Z1516,Z1516⟩,bk109.1.2.1.2.1,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 41 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1097,(R (R (zp true [26,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1097,Z1097⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [17,20,51] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,(R (zl 51 0 [49,55,59,35,19] (by decide)) u20 20)⟩,⟨⟨(R Z294 u78 78),(zp true [22,25] [32] 0 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1197 u88 88),(R (zp false [9,23] [40] 0 0 (by decide)) u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1973,(zp false [20,33,53] [] 0 0 (by decide)),Z1973,Z1973⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u48 48) u112 112),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1381 u28 28),(zp false [3,29,51] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(zu 41 0 [33,57,9] (by decide)),(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [14,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1538,(zp false [6,17,24] [] 0 0 (by decide)),Z1538,Z1538⟩,(R u109 bk107.2.2.1.1.2.1 109),(zb 13 5 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 51 0 (by decide)),Z139,Z139⟩,⟨Z1113,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1113,Z1113⟩,⟨Z1784,(zp false [17,29,33] [] 0 0 (by decide)),Z1784,Z1784⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z333,(R (R (zp true [37,47] [32] 0 1 (by decide)) u48 48) u112 112),Z333,Z333⟩,⟨Z1260,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z1260,Z1260⟩,⟨Z1993,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),Z1993,Z1993⟩,(R u64 (zu 55 0 [53,63,23] (by decide)) 64)⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 (R u84 Z1444 84) 92),(zp false [5,9,17] [] 0 0 (by decide)),(R u92 (R u84 Z1444 84) 92),(R u92 (R u84 Z1444 84) 92)⟩,(R u43 (zl 42 0 [43,40,46,34,58,10] (by decide)) 43),(zl 61 0 [60,57,53,45,29] (by decide))⟩,⟨⟨Z883,(R (R (zp true [21,28,47] [] 0 0 (by decide)) u48 48) u112 112),Z883,Z883⟩,⟨Z1574,(zp false [6,53,54] [] 0 0 (by decide)),Z1574,Z1574⟩,bk113.1.1.2.2.1,(zb 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 26 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u92 (R u84 Z1017 84) 92),(R (R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1608,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),Z1608,Z1608⟩,bk113.1.2.2.1.1⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 59 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1150,(R (R (R (zp true [37,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1150,Z1150⟩,⟨Z1874,(zp false [18,29,30] [] 0 0 (by decide)),Z1874,Z1874⟩,(R (zl 53 1 [52,55,49,61,37] (by decide)) u126 126)⟩,⟨⟨Z360,(zp true [7,21,22] [] 0 0 (by decide)),Z360,Z360⟩,⟨Z1324,(zp false [3,9,24] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨Z2049,(zp false [29,39,51] [] 0 0 (by decide)),Z2049,Z2049⟩,bk113.2.2.2.2.2.1⟩,⟨⟨Z618,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u124 124),Z618,Z618⟩,⟨Z1495,(zp false [5,20,30] [] 0 0 (by decide)),Z1495,Z1495⟩,bk107.2.1.1.2.2.1,(R u64 (zu 63 0 [61,55,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 33 4 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1070,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1070,Z1070⟩,⟨Z1627,(zp false [9,54,57] [] 0 0 (by decide)),Z1627,Z1627⟩,bk113.2.1.2.1.2.2⟩,⟨⟨Z265,(R (R (zp true [11,47] [32] 0 1 (by decide)) u48 48) u112 112),Z265,Z265⟩,⟨Z1185,(zp false [3,17] [40] 0 0 (by decide)),Z1185,Z1185⟩,⟨bk109.1.1.2.2.2.2,(zp false [20,24,29] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(zu 54 1 [55,52,38] (by decide))⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (zp true [7,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u92 Z1344 92),(zp false [3,20,39] [] 0 0 (by decide)),(R u92 Z1344 92),(R u92 Z1344 92)⟩,(R (zl 39 1 [38,37,35,47,55] (by decide)) u112 112),(R (R (zl 57 1 [56,59,61,41,25] (by decide)) u124 124) u126 126)⟩,⟨⟨Z750,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z750,Z750⟩,⟨Z1520,(zp false [5,29,51] [] 0 0 (by decide)),Z1520,Z1520⟩,bk45.2.1.2.2.2.1,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 42 3 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1101,(R (R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1101,Z1101⟩,⟨Z1753,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z1753,Z1753⟩,(R (zl 51 1 [50,49,55,59,35] (by decide)) u124 124)⟩,⟨⟨(R Z298 u78 78),(zp true [22,62] [16] 1 0 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1205,(zp false [9,57] [46] 0 0 (by decide)),Z1205,Z1205⟩,⟨Z1981,(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),Z1981,Z1981⟩,(R u64 (zu 55 0 [54,53,63] (by decide)) 64)⟩,⟨⟨Z471,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),Z471,Z471⟩,⟨(R u92 Z1387 92),(zp false [3,30,39] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,(zu 41 1 [43,57,9] (by decide)),bk45.2.2.2.1.1⟩,⟨⟨(R u16 Z789 16),(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1544,(zp false [6,18,29] [] 0 0 (by decide)),Z1544,Z1544⟩,bk49.1.1.1.1.2.1,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 51 5 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1127,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z1127,Z1127⟩,⟨bk107.1.1.2.2.1.1,(zp false [17,29,54] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(m.sepC 53 (by decide))⟩,⟨⟨Z340,(R (R (R (zp true [47,59] [16] 1 0 (by decide)) u48 48) u112 112) u124 124),Z340,Z340⟩,⟨Z1279,(zp false [29,53] [40] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z2006,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z2006,Z2006⟩,(R u64 (zu 55 0 [63,39,23] (by decide)) 64)⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u92 Z1451 92),(zp false [5,17,18] [] 0 0 (by decide)),(R u92 Z1451 92),(R u92 Z1451 92)⟩,bk107.1.2.2.2.1.1,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨(R Z907 u20 20),(R (R (zp true [21,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1583,(zp false [9,17,24] [] 0 0 (by decide)),Z1583,Z1583⟩,bk113.1.1.2.2.2.1,(zb 20 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
