import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s10163 : Store4 := (node (node (node (node (node (lf 1204357) (lf 113643749955258445950812216) (lf 918839882200645678) (lf 1204357)) (node (lf 6509813789) (lf 3408249) (lf 855765297222058004) (lf 6509813789)) (node (lf 140200551833759) (lf 107215269396544) (lf 140200551833759) (lf 140200551833759)) (node (lf 1007691) (lf 711652310450946072) (lf 1007691) (lf 1007691))) (node (node (lf 110511187435657) (lf 115457138711704186097745982) (lf 7379562420672666271798) (lf 110511187435657)) (node (lf 1466531) (lf 107212047613968) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 1335392) (lf 1663051) (lf 1663051)) (node (lf 778319) (lf 11274616860) (lf 778319) (lf 778319))) (node (node (lf 117108257235091) (lf 141304359002361) (lf 9150512907644345892928) (lf 117108257235091)) (node (lf 1107986125593821334) (lf 13086605340) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1744981) (lf 83572547584016) (lf 1744981) (lf 1744981)) (node (lf 16040927463) (lf 16643981340) (lf 16040927463) (lf 16040927463))) (node (node (lf 118757524684936) (lf 3457359) (lf 954876377143345230) (lf 118757524684936)) (node (lf 68723839311901) (lf 13087522846) (lf 68723839311901) (lf 68723839311901)) (node (lf 9076798002143725928598) (lf 864770299735310352) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867093) (lf 864783491727212584) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1597587) (lf 8523849851) (lf 1135012667535654958) (lf 1597587)) (node (lf 1946361873) (lf 3391869) (lf 1153012772662345766) (lf 1946361873)) (node (lf 140750441922748) (lf 1116999922857476160) (lf 140750441922748) (lf 140750441922748)) (node (lf 6510321749) (lf 810731502253277208) (lf 6510321749) (lf 6510321749))) (node (node (lf 87420906365067) (lf 9408965512754617893054) (lf 9150449851752004452406) (lf 87420906365067)) (node (lf 1035927981128999074) (lf 107212048171024) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 100949364644900102929465358) (lf 138549404860512) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1826975) (lf 1144014369366392860) (lf 1826975) (lf 1826975))) (node (node (lf 954862087250813074) (lf 141304291852480) (lf 12885688384) (lf 954862087250813074)) (node (lf 35737953558569) (lf 116559171977244) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406036) (lf 79171279880208) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66527500509225) (lf 756691605259616286) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1302683) (lf 3391829) (lf 14227865684) (lf 1302683)) (node (lf 16980091061) (lf 10939531310) (lf 16980091061) (lf 16980091061)) (node (lf 8120901717) (lf 9371810759746200797200) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028053) (lf 7379562412976084877352) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 13221666949) (lf 114852675792889672658288700) (lf 819754094670823476) (lf 13221666949)) (node (lf 6509797393) (lf 3359103) (lf 8781505954281794551846) (lf 6509797393)) (node (lf 46734412161093) (lf 1144021520621748288) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820749) (lf 105563317338136) (lf 6241820749) (lf 6241820749))) (node (node (lf 9731956873) (lf 70927023841345) (lf 7527172407557188288576) (lf 9731956873)) (node (lf 1384593) (lf 878307490654584856) (lf 1384593) (lf 1384593)) (node (lf 44535523156041) (lf 16913031292) (lf 44535523156041) (lf 44535523156041)) (node (lf 1876163) (lf 1116998268757737500) (lf 1876163) (lf 1876163))) (node (node (lf 10671562903) (lf 3457327) (lf 136352327729216) (lf 10671562903)) (node (lf 66524816023605) (lf 1597468) (lf 66524816023605) (lf 66524816023605)) (node (lf 974919) (lf 864770297587679248) (lf 974919) (lf 974919)) (node (lf 69826438094895) (lf 864777996316704798) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 999886538786652302) (lf 3375457) (lf 16912449632) (lf 999886538786652302)) (node (lf 69823350956087) (lf 98966986031156) (lf 69823350956087) (lf 69823350956087)) (node (lf 8120901705) (lf 1134986279256850448) (lf 8120901705) (lf 8120901705)) (node (lf 8523817079) (lf 105564391079976) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13356032135) (lf 9445872510601273245884) (lf 927840485727911988) (lf 13356032135)) (node (lf 6510092313) (lf 3473791) (lf 1153024867290284088) (lf 6510092313)) (node (lf 5302198343) (lf 112163273048140) (lf 5302198343) (lf 5302198343)) (node (lf 14832804045) (lf 1134990677303361560) (lf 14832804045) (lf 14832804045))) (node (node (lf 7748434236364146507923) (lf 70926889590881) (lf 9298059838636526469184) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 1116999920173121560) (lf 12148170899) (lf 12148170899)) (node (lf 696403) (lf 684626310076760080) (lf 696403) (lf 696403)) (node (lf 1990851) (lf 14227767324) (lf 1990851) (lf 1990851))) (node (node (lf 12282224791) (lf 3375425) (lf 9372062987713613070400) (lf 12282224791)) (node (lf 1126004373065121946) (lf 107212987285534) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 2023641) (lf 7084369458605781860368) (lf 2023641) (lf 2023641)) (node (lf 139654017630414) (lf 10603986974) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 8191210140077751713934) (lf 3490145) (lf 1144052852273938528) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 900827140743299136) (lf 17114341567) (lf 17114341567)) (node (lf 14564270233) (lf 864774695634042904) (lf 14564270233) (lf 14564270233)) (node (lf 16712130743) (lf 98962489376814) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 1597573) (lf 113643749955258445145505848) (lf 927847081589604398) (lf 1597573)) (node (lf 6509813785) (lf 3424633) (lf 7010609506107596963860) (lf 6509813785)) (node (lf 1144019871287656606) (lf 12886237248) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2056413) (lf 86871619387416) (lf 2056413) (lf 2056413))) (node (node (lf 9731940491) (lf 115457138711701987074490430) (lf 7527136373262611120182) (lf 9731940491)) (node (lf 12148056197) (lf 878288798419763216) (lf 12148056197) (lf 12148056197)) (node (lf 5302231115) (lf 1597536) (lf 5302231115) (lf 5302231115)) (node (lf 1040479) (lf 376860) (lf 1040479) (lf 1040479))) (node (node (lf 99516071190661) (lf 141304358969537) (lf 9298086860234290741312) (lf 99516071190661)) (node (lf 35737953558581) (lf 107215269134364) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762089264516544363790356) (lf 79167924437008) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040911015) (lf 17046683676) (lf 16040911015) (lf 16040911015))) (node (node (lf 118757524668552) (lf 3490127) (lf 13825212494) (lf 118757524668552)) (node (lf 68723570810909) (lf 1116999920575774750) (lf 68723570810909) (lf 68723570810909)) (node (lf 1777753) (lf 105562780467216) (lf 1777753) (lf 1777753)) (node (lf 68727597867061) (lf 7084360464600666636328) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 7158066364012550996100) (lf 17114833147) (lf 116554675683374) (lf 7158066364012550996100)) (node (lf 4362313753) (lf 3416479) (lf 7010609516003201613862) (lf 4362313753)) (node (lf 1614019) (lf 1135012670153392192) (lf 1614019) (lf 1614019)) (node (lf 6510321741) (lf 819738701508034584) (lf 6510321741) (lf 6510321741))) (node (node (lf 87420906365063) (lf 2105473) (lf 9371810780636921724982) (lf 87420906365063)) (node (lf 1035927981061849222) (lf 107212584484888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100949364644900102929432590) (lf 138551552344160) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 6510288977) (lf 954868679756480540) (lf 6510288977) (lf 6510288977))) (node (node (lf 954862087049461892) (lf 141304157634752) (lf 1116998268757999680) (lf 954862087049461892)) (node (lf 66524816023607) (lf 116561319460892) (lf 66524816023607) (lf 66524816023607)) (node (lf 9002984002601856041108) (lf 9663905808) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16040943787) (lf 98966650126366) (lf 16040943787) (lf 16040943787))) (node (node (lf 1269907) (lf 3424597) (lf 1117009263874277460) (lf 1269907)) (node (lf 2072765) (lf 13087014958) (lf 2072765) (lf 2072765)) (node (lf 6510288969) (lf 954842292282884112) (lf 6510288969) (lf 6510288969)) (node (lf 136905641074869) (lf 7527136365566029725736) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 7231862348606289805445) (lf 9445872513900345131196) (lf 7379562419573154644020) (lf 7231862348606289805445)) (node (lf 6510092317) (lf 3383707) (lf 9445588740936546369574) (lf 6510092317)) (node (lf 8412670172896167502018) (lf 954873085252239432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8389369941) (lf 116558433779736) (lf 8389369941) (lf 8389369941))) (node (node (lf 114908697059465) (lf 70927023808609) (lf 7600959383852160712768) (lf 114908697059465)) (node (lf 1581201) (lf 927848735823216664) (lf 1581201) (lf 1581201)) (node (lf 53331750412365) (lf 17047249022) (lf 53331750412365) (lf 53331750412365)) (node (lf 1925351) (lf 1144019866924613660) (lf 1925351) (lf 1925351))) (node (node (lf 10268893319) (lf 3506479) (lf 138551351017536) (lf 10268893319)) (node (lf 12819341491) (lf 136352529055772) (lf 12819341491) (lf 12819341491)) (node (lf 581655) (lf 79171280027664) (lf 581655) (lf 581655)) (node (lf 139654017663206) (lf 105563719991326) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 999903581552459926) (lf 3408225) (lf 17046683744) (lf 999903581552459926)) (node (lf 69823350956079) (lf 107214464090164) (lf 69823350956079) (lf 69823350956079)) (node (lf 16711885013) (lf 1143993478645809168) (lf 16711885013) (lf 16711885013)) (node (lf 8121147447) (lf 9298023796645367906344) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 84122371432583) (lf 2089087) (lf 954862083492184116) (lf 84122371432583)) (node (lf 6510092305) (lf 3506559) (lf 1153025966801928248) (lf 6510092305)) (node (lf 8486430125394151096454) (lf 13691805772) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980353237) (lf 864777994168942620) (lf 16980353237) (lf 16980353237))) (node (node (lf 1220629) (lf 70926889590849) (lf 7600977398250670227520) (lf 1220629)) (node (lf 8929043885775664726162) (lf 1135014318682636312) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1745107) (lf 7084234350616960499728) (lf 1745107) (lf 1745107)) (node (lf 15638241477) (lf 786460) (lf 15638241477) (lf 15638241477))) (node (node (lf 84122707067016) (lf 3522881) (lf 9372081002112122585152) (lf 84122707067016)) (node (lf 1126003272882405530) (lf 878307491057238046) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1777815) (lf 7379562399781945344016) (lf 1777815) (lf 1777815)) (node (lf 1144045712696983758) (lf 1116979577060327454) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 2080612377) (lf 3514795) (lf 139654889193596) (lf 2080612377)) (node (lf 106115691372703) (lf 918841539252813888) (lf 106115691372703) (lf 106115691372703)) (node (lf 16711884953) (lf 83569326391320) (lf 16711884953) (lf 16711884953)) (node (lf 17114783975) (lf 864791188308672558) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1597575) (lf 1153058410315284696) (lf 12885426222) (lf 1597575)) (node (lf 6509813777) (lf 3449251) (lf 882796790993584166) (lf 6509813777)) (node (lf 1581121) (lf 13087801408) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 756688306724732952) (lf 1728667) (lf 1728667))) (node (node (lf 9731940485) (lf 115457101795695841518534718) (lf 7600923349557583544374) (lf 9731940485)) (node (lf 30239724216359) (lf 107212047761424) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465414) (lf 136350381572192) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1827023) (lf 12080021532) (lf 1827023) (lf 1827023))) (node (node (lf 117108257235077) (lf 1157564759124410560) (lf 116561118134336) (lf 117108257235077)) (node (lf 31339772813353) (lf 112163272884252) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726248130400632852) (lf 900799095143366672) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781927) (lf 1135043453861691420) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671579283) (lf 3539279) (lf 1135020364117311566) (lf 10671579283)) (node (lf 16980123837) (lf 107213658783784) (lf 16980123837) (lf 16980123837)) (node (lf 6510288981) (lf 9150449830861283524624) (lf 6510288981) (lf 6510288981)) (node (lf 66528305913909) (lf 810740298346299432) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 10000343173) (lf 2072827) (lf 786478) (lf 10000343173)) (node (lf 6509797401) (lf 3441021) (lf 8781496947082539794470) (lf 6509797401)) (node (lf 1630403) (lf 1135014321366990912) (lf 1630403) (lf 1630403)) (node (lf 8389402717) (lf 100065759117336) (lf 8389402717) (lf 8389402717))) (node (node (lf 113810124972175) (lf 70927023841401) (lf 12214599734) (lf 113810124972175)) (node (lf 61026049810471) (lf 107212584632344) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644899552838074382) (lf 139648916504672) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8657838161) (lf 105559559241756) (lf 8657838161) (lf 8657838161))) (node (node (lf 954862087250813060) (lf 3514795) (lf 1135012667535917120) (lf 954862087250813060)) (node (lf 66524279136297) (lf 13087014940) (lf 66524279136297) (lf 66524279136297)) (node (lf 729159) (lf 7822131135164449013776) (lf 729159) (lf 729159)) (node (lf 16980484301) (lf 819742000042917918) (lf 16980484301) (lf 16980484301))) (node (node (lf 4093878293) (lf 3473749) (lf 1135023662652194900) (lf 4093878293)) (node (lf 1564735) (lf 1597486) (lf 1564735) (lf 1564735)) (node (lf 8120967257) (lf 9664462864) (lf 8120967257) (lf 8120967257)) (node (lf 139104664330421) (lf 7600923341861002149928) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 11208351879) (lf 9445872513900345000124) (lf 7600923348458071916596) (lf 11208351879)) (node (lf 4362280977) (lf 3408255) (lf 9445804913718660546598) (lf 4362280977)) (node (lf 7822338331541218279556) (lf 109964249792584) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6241820701) (lf 10201333784) (lf 6241820701) (lf 6241820701))) (node (node (lf 10403094675) (lf 70927023808577) (lf 109964048269376) (lf 10403094675)) (node (lf 12953395345) (lf 107212585041944) (lf 12953395345) (lf 12953395345)) (node (lf 53331750412361) (lf 1144050657881211000) (lf 53331750412361) (lf 53331750412361)) (node (lf 1892547) (lf 13422362652) (lf 1892547) (lf 1892547))) (node (node (lf 12282175639) (lf 3522863) (lf 139650862661696) (lf 12282175639)) (node (lf 12819341483) (lf 138551552344092) (lf 12819341483) (lf 12819341483)) (node (lf 1777875) (lf 7084360451406527102992) (lf 1777875) (lf 1777875)) (node (lf 131407344877774) (lf 900806793335734302) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 999903581552459918) (lf 3440993) (lf 1135043453861691488) (lf 999903581552459918)) (node (lf 69823216672815) (lf 878307492667850806) (lf 69823216672815) (lf 69823216672815)) (node (lf 14564368537) (lf 139647641436176) (lf 14564368537) (lf 14564368537)) (node (lf 8523800631) (lf 11275075624) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 84122371432581) (lf 115457138711704186634747998) (lf 12080382004) (lf 84122371432581)) (node (lf 1368227) (lf 3539327) (lf 9445804936808404729936) (lf 1368227)) (node (lf 128106595131529) (lf 113262784675918) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980353229) (lf 86867861291036) (lf 16980353229) (lf 16980353229))) (node (node (lf 46732801187861) (lf 70926889394241) (lf 7822347334334842257472) (lf 46732801187861)) (node (lf 134702322573461) (lf 1144021517937393688) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728707) (lf 7822104113566684741648) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 136347495694364) (lf 15906676933) (lf 15906676933))) (node (node (lf 972861642219094152) (lf 3547567) (lf 918844281589432392) (lf 972861642219094152)) (node (lf 35738221977629) (lf 927848736225869854) (lf 35738221977629) (lf 35738221977629)) (node (lf 2023647) (lf 7600923328666862616592) (lf 2023647) (lf 2023647)) (node (lf 16443662515) (lf 1134993975838244894) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080612369) (lf 3482023) (lf 9372081032898448162936) (lf 2080612369)) (node (lf 12819292319) (lf 927848738507571264) (lf 12819292319) (lf 12819292319)) (node (lf 761931) (lf 10200776728) (lf 761931) (lf 761931)) (node (lf 9372063017957968363702) (lf 100062001020974) (lf 9372063017957968363702) (lf 9372063017957968363702))))) (node (node (node (node (lf 1597579) (lf 1121531563521933528) (lf 1116998268757737518) (lf 1597579)) (node (lf 6510092319) (lf 3375485) (lf 1071947978161717286) (lf 6510092319)) (node (lf 11806492703664705601592) (lf 1116998271643877440) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9224371956932425629850) (lf 83569326538776) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1171471) (lf 9445881521099733975230) (lf 105565330604086) (lf 1171471)) (node (lf 819747502366670982) (lf 878307490117713936) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100948774286038799349235726) (lf 136352529055840) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2089183) (lf 12214255644) (lf 2089183) (lf 2089183))) (node (node (lf 117110136316053) (lf 141304291885248) (lf 9371900858127027437632) (lf 117110136316053)) (node (lf 66524279136309) (lf 113262784528412) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002018649834406084) (lf 954842291477118992) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 15503777959) (lf 1144050653250650140) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671579275) (lf 3375445) (lf 139651802185806) (lf 10671579275)) (node (lf 1548469) (lf 107215269134382) (lf 1548469) (lf 1548469)) (node (lf 5973385289) (lf 9298023783451228373008) (lf 5973385289) (lf 5973385289)) (node (lf 68727329169461) (lf 819747497601056808) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13221568645) (lf 2089211) (lf 138546787385390) (lf 13221568645)) (node (lf 4362313745) (lf 3506557) (lf 9445579733737291612198) (lf 4362313745)) (node (lf 1663171) (lf 1144019869408149568) (lf 1663171) (lf 1663171)) (node (lf 6510321693) (lf 864774697781821464) (lf 6510321693) (lf 6510321693))) (node (node (lf 927820697673220230) (lf 70927023841377) (lf 1135007169977778230) (lf 927820697673220230)) (node (lf 11142328850567594819598) (lf 878301993096364056) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781650092016033906830) (lf 139651063988320) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 106390194929471084095537232) (lf 12885426204) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 10268893331) (lf 3440943) (lf 1144019866924875840) (lf 10268893331)) (node (lf 35737953542185) (lf 1335324) (lf 35737953542185) (lf 35737953542185)) (node (lf 974937) (lf 86871082516496) (lf 974937) (lf 974937)) (node (lf 1957999) (lf 100066161770526) (lf 1957999) (lf 1957999))) (node (node (lf 4093878285) (lf 3490133) (lf 16643981408) (lf 4093878285)) (node (lf 35738356211759) (lf 878307492533633076) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510288921) (lf 1116971880478933008) (lf 6510288921) (lf 6510288921)) (node (lf 9298276040563618513108) (lf 7822284270745919422504) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 11208417415) (lf 9445872513899808129212) (lf 9371810779537410097204) (lf 11208417415)) (node (lf 6509764625) (lf 3441023) (lf 1153014971685601322) (lf 6509764625)) (node (lf 8412634141899923931268) (lf 1135017070347386952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389369885) (lf 1116976278525444120) (lf 8389369885) (lf 8389369885))) (node (node (lf 12013707411) (lf 70927023611969) (lf 9150485886046581620800) (lf 12013707411)) (node (lf 12282405043) (lf 13087473688) (lf 12282405043) (lf 12282405043)) (node (lf 114912724066449) (lf 1144052856904466556) (lf 114912724066449) (lf 114912724066449)) (node (lf 1925315) (lf 13825064988) (lf 1925315) (lf 1925315))) (node (node (lf 10671546503) (lf 3424567) (lf 9298276011418640646208) (lf 10671546503)) (node (lf 1126004373065187482) (lf 139651063988252) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1827033) (lf 810727104206766096) (lf 1827033) (lf 1827033)) (node (lf 139654017663182) (lf 116558836432926) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 999903581552427150) (lf 3473761) (lf 1144050653250650208) (lf 999903581552427150)) (node (lf 12953575583) (lf 107214598307894) (lf 12953575583) (lf 12953575583)) (node (lf 16711885001) (lf 711652306021744664) (lf 16711885001) (lf 16711885001)) (node (lf 17114800375) (lf 1134999473396383784) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 92919001391241) (lf 115457138711704186634616894) (lf 1135006070466150452) (lf 92919001391241)) (node (lf 1400995) (lf 878285499884830736) (lf 9445831974898843418734) (lf 1400995)) (node (lf 7969930299079227113608) (lf 116561319559252) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 794719) (lf 10603446300) (lf 794719) (lf 794719))) (node (node (lf 99516071190675) (lf 70926620958785) (lf 113262583201856) (lf 99516071190675)) (node (lf 93696104730989123407757334) (lf 107212987154460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728659) (lf 684626314640162832) (lf 1728659) (lf 1728659)) (node (lf 16443547845) (lf 139646433230876) (lf 16443547845) (lf 16443547845))) (node (node (lf 118757524684948) (lf 3359055) (lf 9371864833728054919240) (lf 118757524684948)) (node (lf 68723839311925) (lf 107212987695134) (lf 68723839311925) (lf 68723839311925)) (node (lf 2023575) (lf 7822284257551779889168) (lf 2023575) (lf 2023575)) (node (lf 2007157) (lf 1144001175227203614) (lf 2007157) (lf 2007157))) (node (node (lf 4362330141) (lf 3375481) (lf 9445480640251838119948) (lf 4362330141)) (node (lf 17114325151) (lf 954870336271843392) (lf 17114325151) (lf 17114325151)) (node (lf 1007709) (lf 7084261376612771282968) (lf 1007709) (lf 1007709)) (node (lf 2039929) (lf 900825483422728238) (lf 2039929) (lf 2039929))))))
set_option maxRecDepth 524288 in
private def p10163 : Prog := (q (q (ReplayFast.packedGroup 6 0xd1e1d48346869b0544096433f86d6024c1a3433b869a0dac0408346842f04a41384127841a03ac10b4113887e118c11b84668207079c08140538286044c093403380660194038402b80a600ac03840bd817a0cfc047838e817b0244049833a817702f405d41a7814a124a08bc0a507c901e60a980be80af069c08b805700f10d2626582e08253097c2568128838b0294057411b838a046a165c05103cd04a6095812902a209ea164c223096e04b2135c0f5014a1242014c02900ca04da04ec05503f202720ccc199047a09aa148c08b0691050e0b38142850b0d8c11b837484d7115c11b847c848711541178452833311641178456809f013c21a417382e60662100c027037505660f281588393062c135404f826a10fa01fc03f009d01ee03d821106fe0de205cc0b90015020e040844880f7020c03d82110759061e0b58243030d05c60b4820080d705c40e4404f80d6013a136c04300b507b609881ec830f064c0c34211810e01fc1dd40cd884203341f441fd8036016a097c1e10421044e130826c821b06d40dc81fd004904260da810d036e043c09740a982d20a12053c1090225005e05380a9002e07120c3c1690979055e0ab818684d7048c09981d1008a088a0eac13303a90586052838482b307cc25c40df81be078c1084025821a04f40b040238046009400540b982ea0104148404f817200e6027803881430564135409d81420274060419185920b2c00541438322050a1a4c09501320d221bfc07f06fd057607f815c88f7062425540fd841211ea05bc0fd016d068e0f881a2824b04d408c812483a701a40d4820d033a061a09bc05100c2019c00d411f826e047a097c1d3025d132e19184c981020b42263c0810541131604482a889870224166411f821604340108179023d0cd6261823f046e0cd2261c30904660c42260c08105a512fe0bd813d021a07e402a816085630ac404682c2895705940cf447b846212aa06dc091073d027e050809f01b511e613182228703022c049838087a311ec11b8470844308841e842db85b6020416143b3875a0ec411983b286ff01ec040838e844302341bf4015802a029a10fc1d1076d06fe11f823b08f106f60e882208377046409a8126828f05cc0cd81e9028d05ae116821e823b05ac09a819e822f00540d3404585320a6c13080fb024a05340cf401d82ea0074022805c801f003c0dd811d022d060e040837c821306f40df818281cb039408441fb81020e9a0eac18b033d070e0da81b703a9069e05581fb0386069a113c06900e90576107815d044d12be0918128875302341b5427f83e607c41d4426f844612bc0cf40498092067a109c02d00e1050e0888142840709bc109404d841209fc0d14049840609c2000c04d00020122100c1e10401038e10480e2816f01a405b40d7841e035a08dc11b02c112e606382008943019c0d041ed823206ba0e4c1c903d90a4e00f805a843307d410c427784c209da145c05100c10a161458138850703fc107822684f7060410e4035806a01c210fc1f1043308240d141e780d201c20d7c123024906860ba81e6828b065c10c41278342049a09cc1390289067e0cf81ae8347068c10f42218346088210ec1a3043908960d18224825b0684096412b834204aa092c1a1024904a60d0812884530a1414142238346088a0d2c17904f5044e0858112807304fc01c40ab813a02aa054c09d0151029e04e80a6829704ec0a541158216045208bc10b022d046e086811a825f069409741a7834e08a205dc0a10175090602a806280ef06a403b4071835201c2113c1a7044d082e10582408523013c02e4079835201e2147c067001501d60d4807484ff09fc100426b82be017a0f3c05f00c2010400d40678352019a071c1e701c5093601080510499038e09c819701c609aa137c26f051d09ae108803d04d509ee028802100b9080e14981a30522087a0f6c0cd03e6080a0a4c1750291050e09c8142829307b40a4426f84f609ba12fc29304bd02de10680e9016d0a2609c8169007a07940ca8144840b056c0af82048483069c12081f7044d071e07f81a7038d09f60d481c684bb06a425041498276066c0a4402980a206a4038806100be00a401f801a84ab097412a425184fa0942140c28105110a2e25c820085030a2c14044bd827207840a244bb8042093225cc1d90501006e00e801b001512a60d484a884ff12b413f425b84ba096a25bc29904c309f413044b582d2065c09c81e1042201b40a244a380a2128a259c1a901fe12820a4c047029112c60fc8204894706a4251415d82ba057c251c0f70941095e142825684c7098c1484279834e083c07f8228833304ec0cc8148828f04ec0a340fb84f609e205bc0b701ad01ce0d480fb00b201ca134c17b0945019e033802900e1090e1218268895f09c4256c2930521086607082188957068c0fa80f1043d129e0fa80f1094d0a36145828884d70a340a2828504d512a607e80590941129e0d182090462086410f84a58512090e145829481f3083c0fb81a7048603e411344a380aa017a131c29304b108661188213841208420e3c051094107160e381c502c1060e10981830431006600c81608397072c0ea424d82f201820ecc28b04d1075e1268262836707640d981d680c705ec030405b80c6056c02d44a180d201ca05dc0370175) (ReplayFast.packedGroup 6 0xdb2038c0c901860f92000c0930002071c02cc07f07b1015e0c28070800b045c20840018002041403b400181260014045805907160e1c07780ff041e01a402b81e507320384000803d02020e22000c08b01fe01a403a802d04ba056c02c838b070e03bc0f2839901c201cc0a080010712030c240407383ee09e407f80e700e6036424181cb01760704103410181ce122c058816080b3040402c825c821b0374070841e82130ee408484a307ae0204234410982120ee2085c1f5029504261c9808d08d103e60d4809d097e017a053c3b9014e024c22240f7844a054c0c0812c814f029c251808107ad029e1c9808d0771004e0538012818305ec25840198032030205ec39701160ef203bc0bd011a01da039c0ff00e5037e218845d046e117a06bc05100560a3a05ac07f01260f6a044c01b00b90016082800480f7022403d8199089502ae0aa8156811307fc0df807b046608b4226407b837e08dc11a823108e901de03b838f06c202241d64077852202f41bd809b067101ce03480d6809b0bac026810b05cd013602682d905d60204160404d809a0bac001802d01ee01dc1608051028d013617582a501220b02017c1090005009611d80de801305a40ac4007800e0db41ca80890775001e003834101220df2003c09706da02341a5400580f600141cd837701320e72002c3810441000e2658003059a001415a800701160c02003c003000a0ad416680b30989001600282e10946014400181a9004a07fc10b810f027a0c0419781f1046a12a413e82f7021a0bac07680cb02c605d40bc813303a20c7c18a8299009a098419581ed00e500160e382e080070b8400180f7044e02cc0038005005d000e1708025035207fc05a80030156002415840ab800602d40d4802503fe0acc004c05102ea12a40864003816a02ac01281ff042e000c0db81b90012001c0da81b1000a047c12281ef01f204a404982d50322078416081d103b6127a099c1d101e6088a094c217004a02ac05a811f01f206e40ff81b103de09140db81b505fe0c340f081db05ce074424f411f816a02ac012816d042e043c09e81d3023e0bec16182ff062207540f8827303b20a2417780b705ea052c173411f821e04f40e980b5058e09ec01281f1042e082c085c093058103e61638310816b00940ff80b50966057c1258282816b043c09e81d3016a09ec17d40b581fe089c0558217004a05b40ea827104be04cc01384af039e02d413c40ab804a07fc11580ab066a039614180b582be12ca055c025046608e411580ab01ca0cda055c22b02b902560f0823b03e205c40a2404581c2129a012c02504ce02ac02280b505be023c04a40b585be0a7c04582a0815700941808045004a128c15a84c3055101ce0e98318808b009415c8217036e06d40028045060201a407b80f900e60cbc17b82eb03b602ac0e8826b016a0b92022c21705720094022821b036e06d400284a905ee0bac0ed80ab03a20b3404582b502e6042c1724045808a070c15c4045865e009615c818d004a0112085c0c9014a121a022c1c30665009615c811f031a0c6c10b8025045e08dc115830501ca0cc2012c2ed0266062c0e880450412053c0e4812501da03d411380270252068c138810b03aa05dc0b7802504fa0aba0a7c1330316053c0a8819f04ee06ba0c6c4c905c101160c58123008a090410e8271029e067a08fc2b90502047c0c684c70545063608f8007000a0b140c64281810a025c048809b05560afc25182c2823f0d2410b810f027a074c0e1811f05a6128c140808d057608bc15e428185aa08bc16b411f89520b8c168811f05ea128c04682ae823f0b8c168811f0622128c140411f823e0b9c2518147811a0ab208fc1f5028e049404682b7023e128c17c42e381260b420e1c1f7038609e2169c2d3046e08f419b42d3861a08bc18842b985fa0b8c16983270126023418484a305710bf6260832685bf001c00282c5805e0b2a140c08d057905c61408170856702641594095812a0aaa13dc0930589099e26582de831b0a7c04682a0828f06341668197032a09ea085c10b0626051c18b418d831a099a16ec0c9020d099e0c7818904cd0b1e04982d68567024c1554095812a0a8213dc10b0656051c18f42678216000c0048007000a06440a382d4842f085c18e411b83d6046a10bc21705fa024c1634217858e0c74040808d05ba128c159411b82ea046a012c1f90352016401241bf837e066423b41bf837e116c11c844e83bb0684205417380a2018a072c0f701c9052e07a81c88237011c0a54115808e05ca00cc019023502ee0ee80ba8023004408a41bb83a2050a031c01f00c5050e13381428347085c23d417f83020d320bec1f502490126119816d026a01240dd825f04c209c414c819f02fe068a024c16d03e206040be8048839b07c4092404d83c207c402640538246014a092c11d03a209c412f84ad04f60492093c19d039a049a0fdc1fb071a0cec1d3426784ce097c0f6433b811a10b20b9c1eb02e5017e0bd8028806b014401a805e83f707ec19d84a3084d0cee1d38093085900ce02880670066006a0fdc42d03f60f3a105c23701e6072206cc069041e03fc06c41e581fe082a054c1e5015100d60288061026e00c401a424184be12b40d781510439012e19f835f068e0cf4251833a801b09a4120800d0095)) (q (ReplayFast.packedGroup 6 0x47420082710596048c12f82008067000c019403987fe10cc218810b084100be000818f00ae02dc01581f1041a016c0ce802f0072049408e804507f609d4114829300d60f8201cc003007e00ce028835d00ce07f2017c1f1000600fc034835b07fe10cc21082cb008e03d40e88293004e02ac11180cd07d2048414b80a50592095c03c402b8852110421b817d080d002e048800a8037015c017400b8002015c039805b0016004e01b83628017015c009807b00b601440008073006611641b4844700d2019c254802b0856003c20b803f0036002a019c03900ae016c00080a7006609341b3403380ae016c0008063052a0764146820900ae016c00080328073015c02d8001009e030c1b380570002016c06183650096015c02d8001007209f403680ed030d013e02b818f0002013c032840908720734221404f8002015c02d820900c6013c053406384fa12a40768062809f000414a829b03b20a3407d847b096a01c2019c4b500ed0086095801d84ca09540e240138122015c000807306c601a403f80570002016c0bd805102e60034165827d018600ac00b802701da07ec22a81b300b601440338057048e0004121801303ea088c24a829904c200840a68165035612740958033003a10f2010c1f500ae0004009805b00a2019c121818f04de013c010801d008202941f783e301c60fca03fc0910053000402d805706c600160bd8005005101de126836480eb012c0008355001e0d6202ac001082a003c212400d80a2019c0d48055097e003202bc4a300b5005e0d4801500ae005a012c025061d01ce00282a680b70234000839101220234059834080ab015405d400d813a003202cc2cd00020c02005c26d001500e6104822f04fa12a4076805b00c6024414a83b100b200e2038c437026a110202dc05b06c900b6016839080df02641be400f83e6003a032c3c50002115a031c16b043210a2030c35b00020d1202cc28d00b1016e1b3804b041205ac2528059832604ba012c22f0615007e0128001003d013604083d2808b0d44000834280830e8c0008404807b0d2c017c00106c500b6000837c804b0d941b4823306c1008e22480010775007e1d9801f047e08dc1e3401f877a08d41df4019810e0e7a009c43f03a21012007c0c700790006049807f07b2024c02d808b09520002002c003005a00ba000c40d00e602c403982cb002a030c0018069005601440338005007e086c007810501ce00640008149041a027c124800b0036010c0d2801280030384061800300d200ac00082350436003c0828245085e0ca41fb8023014a01bc23f4019800a039c1658015000208d410d800f020a01dc124848e800b12a4047800103e208d40288059000a013417483f906a600f403381dc800b023c00c800500020164032801f01ba02c41ab401f80a2079c013820d00d203ac04f800103e208d4083825904be12b4030836d00ce007c061802b0006106400e803d08c10016047805103ce009c00c80eb00020164032800f004a03741ab80c3000900960828059046a086c12484988033000400c83fd07f2103c0f1804480330434000805900ca01a40f8823500a2003c00c81e7004e018c143802506e2107c194832b00ce007c015803d003a11b2012c0510002065c1048041004a106c1ab82f105e6019c00f802b0039018e11a825f095a01840b5846501860dc200cc21b020a091402c806503e208d4028849b0932035424b81e7002a1224056801880b7024c04581c708e5007600e80b8802703a409380230146004a02cc0d10196104201ec195007a02a2020c095000100e608483aa801f07fc00740018126023c007836f001e02d40208001001e00e4235404780a2019c0444041801e01d201cc327064a00de02884a0801f0004049808b08d201642548047012600dc007805100c601c4033801d035204ec0bd806904fa030c165802b002e0194013800501ba086c0d98003081a01dc190846300160744020803901a61232023c0510126023c0e3832f065a12841b9400f82f607ac02381150236016c050800e808b065c022400f801e081a05ec1e90336083407582148177027425f81a080ef07ec20680a507e90006049800108dd01c603883e7019e1042032c0f301e20ff2029c1190262014a002c41108320fe403281f503a20014129824f04a2075c12b829901ee02fa032c41907f2074400280ae80c303cc0e8813302fe06f2000c09300ca0004030808b00b20c84191814100ee0034039407783f6014405d841d01ba01dc08280c1011e079c1b68173005a0fd400a81b3022602940e880bc818700b416540c1818607d402880dd01e6023c0f3836d005a118c0838263026502ee05d805880cb024c206400d80a206a40bd8137001a019410940bd81d6123205dc08f06da0c8c190805e80b3024c02c4077812611ca030c061006f023c049836c803311e4083400d80a205ec0fc80f904d20034126813f006e0062030c001012601fc04580610952015413484bb00760654082824700ee0f741ef83d5018203840b381df01750186045807f01260414123807708e205ec2398061059600c4145406181c205ec0ca83cd01fa0114078829d03be096c102806105ba007c1e4408b8126022c1ca40bb840604e203bc3d1047a08c42394001800202d40e3800100eb024c05e4073811e) (q (ReplayFast.packedGroup 5 0x8c0048087073e00cc01e823701320df406183a3049a0082004c033005600f400680090046000400a809906fa009400c400f8002006c011400d800203cc1d140098046000404c837d004600040068087073e12a4000802b0046021c1cf83c1001e00cc11b803d002a07ec1d1802f052e08a40048030801b00ac0118033046e00f40008099010e0df41cf817b003e01440b9800d074207ec1d18017005e02940088299020609440618027043e02ba019c45500020f0a011c0070045007e00380230052007c0408029805200cc01a800707a500d600284a3004500ce01483af09460e7a014c00100520f0c0e3839e8063002c1dc40298436000408282cf073e00ac1a5824902f600a2017c1f5000204cc06183b68057000404d83ba8017002c01b4029801600d2012c00b00bd00861da83bb07820f0c1db818904fe049200fc087075d003e00783a480170084005801e80430164005c2d100160c8a00fc01f00020b4200fc2c3000a0b6a00ec08307a5006e2548018802b0c0c00082ce800f02cc0034013872a015c1be4007800e128c00a801307b1005600a801b00ae025c251837c8037005400980da802b0db4009834f00ae0d2a009c01500fa004a00ac34b01020db2009c0850775004607a81a680170244005400f800a02041e5400b816602041a780058006071c02d400380ae000c00084548007000402d80570436000c119800b000a024411580bd003e0cd41838036800b0244002400b8006086c02b8001004a002a002c05b00ae086c001800500a212ec1424005800608cc10d805700020a1422883030009000e048805700b60004019805700020c0c007805b00ae00040018012801f086c02b80010606003a002c05b000a002c00780310076006c00880a700b609f40768173001a0b2c00a80270186015c0008029005600bc0e8801d028604d408c802107d5007601580df07d206b400e84ae805f1054219843b07da044406280a5090900ae20183ff00a61002014c42508420fec0dd8422803708ac093400f80b600a400d802b0186003a015c05700020d942548074801f016c126805700b6063c00082cb04fa12a401380ed014e00ac02a80490826003c210401b805e006c02d805700020b2c13e802701da10fc02d8173001a015c000803903a207ec0fa8223053209440e283f08073015c020403182f60144165803100b900a602b805b000200a4019c0c306c500be02d80c3003500a602d800b0052015c000802f049a0d8a017c00300b600fc05b806900ae063c000802b005e07c402180d706ba01840928350805f016c01f80b700ae063c000802b03e200bc01c8033024a) (ReplayFast.packedGroup 2 0xa008c0008211073e000c00480e4800b001c0024009810e02640148008800b008c00580050099002e00383ae801300241c18013005900260c180228007001c00483af003a00241d7800300450026015803d0046000400a8087073e00241dc800b00dd0026000802b001e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10163 : (runProg 5 (evenMask 217) (s10163,get4 s10163 0) p10163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h56 h78 h86 h87 h88 h92 h93 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u113 := Z2489
  have good : Claims4 f s10163 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z3075,(R Z5543 u87 87),(R u65 Z21 65)⟩,⟨(R u16 Z781 16),Z3859,(R Z7249 u92 92),(R u16 Z781 16)⟩,⟨Z1617,(R Z4572 u112 112),Z1617,Z1617⟩,⟨(R u45 Z2309 45),(R Z4932 u112 112),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z185,Z3235,Z5663,Z185⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z3980 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1890,(R (R (R Z4694 u56 56) u112 112) u120 120),Z1890,Z1890⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z489,Z3291,Z5771,Z489⟩,⟨(R Z1410 u92 92),(R (R Z4136 u78 78) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2155,(R (R Z4747 u56 56) u120 120),Z2155,Z2155⟩,⟨(R u113 Z2602 113),(R (R (R Z5187 u56 56) u78 78) u120 120),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3684,(R Z5838 u112 112),(R (R Z616 u80 80) u92 92)⟩,⟨Z1535,(R (R Z4240 u56 56) u120 120),Z1535,Z1535⟩,⟨(R u107 Z2241 107),(R Z4863 u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2958,(R Z5330 u87 87),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u45 Z3108 45),(R Z5549 u87 87),(R u65 Z32 65)⟩,⟨(R u16 Z788 16),Z3874,(R Z7530 u92 92),(R u16 Z788 16)⟩,⟨(R (R Z1674 u80 80) u92 92),Z4580,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u45 Z2330 45),(R Z4986 u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z328,Z3263,Z5669,Z328⟩,⟨(R Z984 u87 87),(R Z4032 u112 112),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2020,(R Z4702 u112 112),Z2020,Z2020⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5137 u78 78),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z3315 u112 112) u120 120),(R (R (R Z5779 u56 56) u112 112) u120 120),(R Z508 u78 78)⟩,⟨Z1418,(R Z4166 u78 78),Z1418,Z1418⟩,⟨Z2204,(R (R Z4763 u78 78) u112 112),Z2204,Z2204⟩,⟨Z2648,(R Z5203 u112 112),Z2648,Z2648⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3708,(R (R (R Z5853 u56 56) u112 112) u120 120),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1552 93),(R (R Z4402 u87 87) u112 112),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u43 Z2245 43),Z4867,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2984,Z5373,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3181,(R Z5593 u112 112),(R u65 Z70 65)⟩,⟨(R u16 Z792 16),Z3880,Z7543,(R u16 Z792 16)⟩,⟨Z1742,Z4588,Z1742,Z1742⟩,⟨(R u45 Z2334 45),(R (R Z5017 u56 56) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u88 Z385 88),Z3268,Z5753,(R u88 Z385 88)⟩,⟨(R u88 (R u86 Z1239 86) 88),Z4084,(R u88 (R u86 Z1239 86) 88),(R u88 (R u86 Z1239 86) 88)⟩,⟨Z2050,(R (R Z4716 u56 56) u120 120),Z2050,Z2050⟩,⟨(R u113 Z2509 113),(R Z5154 u78 78),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3540,(R (R Z5783 u56 56) u120 120),(R u107 Z545 107)⟩,⟨Z1426,(R (R (R Z4176 u56 56) u78 78) u120 120),Z1426,Z1426⟩,⟨(R u43 Z2222 43),(R Z4816 u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2807,(R Z5272 u112 112),Z2807,Z2807⟩⟩,⟨⟨(R Z772 u80 80),Z3758,(R (R (R Z5864 u56 56) u112 112) u120 120),(R Z772 u80 80)⟩,⟨Z1579,(R Z4450 u112 112),Z1579,Z1579⟩,⟨(R u43 Z2250 43),(R Z4896 u112 112),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3005 43),(R (R Z5378 u56 56) u120 120),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3210,(R Z5633 u112 112),(R u65 Z130 65)⟩,⟨(R u16 Z796 16),Z3884,(R Z7740 u92 92),(R u16 Z796 16)⟩,⟨(R u43 Z1789 43),(R Z4632 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u109 Z2360 109),(R Z5049 u112 112),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z455,Z3276,Z5759,Z455⟩,⟨(R u93 Z1286 93),Z4112,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z4733 u78 78),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2518 113),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3614,Z5787,(R u107 Z557 107)⟩,⟨(R u93 Z1516 93),(R Z4200 u87 87),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u107 Z2229 107),Z4839,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R (R Z5303 u56 56) u112 112) u120 120),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z776,Z3762,(R Z5868 u112 112),Z776⟩,⟨(R u93 Z1602 93),Z4556,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u107 Z2277 107),(R Z4911 u78 78),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3035 107),(R (R Z5516 u87 87) u112 112),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3077,(R Z5544 u87 87),(R u65 Z23 65)⟩,⟨(R u16 Z784 16),Z3860,Z7257,(R u16 Z784 16)⟩,⟨(R Z1623 u87 87),(R (R Z4574 u56 56) u120 120),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2316 109),(R (R Z4933 u56 56) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u86 Z276 86),Z3236,Z5664,(R u86 Z276 86)⟩,⟨(R u86 Z926 86),Z3984,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u45 Z1892 45),(R (R (R Z4696 u56 56) u112 112) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R (R Z5111 u56 56) u78 78) u87 87) u120 120),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z499,Z3297,Z5772,Z499⟩,⟨Z1414,(R Z4152 u78 78),Z1414,Z1414⟩,⟨Z2177,(R (R Z4754 u78 78) u87 87),Z2177,Z2177⟩,⟨(R u113 Z2614 113),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3686,(R (R (R Z5843 u56 56) u112 112) u120 120),(R (R Z617 u80 80) u92 92)⟩,⟨Z1538,Z4244,Z1538,Z1538⟩,⟨Z2242,(R (R Z4864 u56 56) u120 120),Z2242,Z2242⟩,⟨Z2959,Z5342,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z3134 109),(R (R Z5572 u87 87) u112 112),(R u65 Z34 65)⟩,⟨(R u16 Z789 16),Z3875,Z7531,(R u16 Z789 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z4582,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2331 45),(R Z4997 u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z331,Z3264,Z5671,Z331⟩,⟨(R Z988 u87 87),(R Z4052 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2021,(R Z4704 u112 112),Z2021,Z2021⟩,⟨(R u16 Z2453 16),(R Z5151 u78 78),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z3316 u112 112) u120 120),(R Z5780 u112 112),(R Z510 u78 78)⟩,⟨Z1420,(R Z4168 u78 78),Z1420,Z1420⟩,⟨Z2205,(R (R (R Z4764 u56 56) u78 78) u120 120),Z2205,Z2205⟩,⟨(R u113 Z2720 113),(R (R Z5243 u56 56) u120 120),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3710,(R Z5854 u112 112),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 (R u86 Z1554 86) 93),(R (R Z4404 u87 87) u112 112),(R u93 (R u86 Z1554 86) 93),(R u93 (R u86 Z1554 86) 93)⟩,⟨(R u43 Z2247 43),(R Z4889 u112 112),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2988,Z5374,Z2988,Z2988⟩⟩⟩,⟨⟨⟨Z87,Z3206,Z5608,Z87⟩,⟨(R u16 Z793 16),Z3881,Z7545,(R u16 Z793 16)⟩,⟨Z1778,Z4600,Z1778,Z1778⟩,⟨(R u45 Z2335 45),(R (R Z5043 u56 56) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z386,Z3270,Z5754,Z386⟩,⟨(R u88 (R u86 Z1241 86) 88),Z4096,(R u88 (R u86 Z1241 86) 88),(R u88 (R u86 Z1241 86) 88)⟩,⟨Z2051,(R (R Z4720 u56 56) u120 120),Z2051,Z2051⟩,⟨(R u113 Z2511 113),(R Z5156 u78 78),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3542,(R (R Z5784 u56 56) u120 120),(R u107 Z547 107)⟩,⟨(R u93 Z1493 93),(R Z4180 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u43 Z2223 43),(R (R Z4821 u87 87) u112 112),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z5273 u56 56) u120 120),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R Z773 u80 80),Z3759,(R (R (R Z5865 u56 56) u112 112) u120 120),(R Z773 u80 80)⟩,⟨Z1581,(R Z4452 u112 112),Z1581,Z1581⟩,⟨(R u107 Z2271 107),(R Z4897 u112 112),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3009 43),Z5380,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z172,Z3211,(R Z5638 u112 112),Z172⟩,⟨(R u16 Z797 16),Z3885,(R Z7747 u92 92),(R u16 Z797 16)⟩,⟨Z1833,(R (R Z4636 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u109 Z2361 109),(R Z5063 u78 78),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z459,Z3277,Z5761,Z459⟩,⟨Z1304,Z4116,Z1304,Z1304⟩,⟨(R u109 (R u107 Z2129 107) 109),Z4741,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2551 113),(R (R (R (R Z5183 u56 56) u78 78) u112 112) u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3619,Z5788,(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1517 93),Z4216,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u107 Z2230 107),Z4859,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2839 u87 87),(R Z5304 u112 112),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u16 Z778 16),Z3763,(R (R Z5871 u56 56) u120 120),(R u16 Z778 16)⟩,⟨Z1604,Z4560,Z1604,Z1604⟩,⟨(R u107 Z2278 107),(R (R Z4916 u78 78) u112 112),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3042 107),(R Z5522 u87 87),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3101 u92 92),(R (R (R Z5547 u56 56) u87 87) u120 120),(R u65 Z27 65)⟩,⟨(R u16 Z786 16),Z3861,(R Z7524 u92 92),(R u16 Z786 16)⟩,⟨Z1625,(R (R Z4576 u56 56) u120 120),Z1625,Z1625⟩,⟨(R u109 Z2324 109),(R Z4947 u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u86 Z285 86),Z3237,Z5665,(R u86 Z285 86)⟩,⟨Z941,(R Z3996 u87 87),Z941,Z941⟩,⟨Z2017,(R Z4698 u112 112),Z2017,Z2017⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z5123 u56 56) u78 78) u120 120),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z500,(R Z3313 u112 112),(R (R Z5775 u56 56) u120 120),Z500⟩,⟨Z1415,(R Z4160 u78 78),Z1415,Z1415⟩,⟨Z2178,(R Z4759 u78 78),Z2178,Z2178⟩,⟨(R u113 Z2616 113),(R Z5190 u78 78),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u109 Z657 109),Z3688,(R Z5845 u112 112),(R u109 Z657 109)⟩,⟨(R u93 Z1549 93),(R Z4296 u112 112),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u43 Z2243 43),Z4865,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2962,(R Z5347 u112 112),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 (R u93 Z3141 93) 109),(R (R (R (R Z5577 u56 56) u87 87) u112 112) u120 120),(R u65 Z63 65)⟩,⟨(R u16 Z790 16),Z3876,Z7536,(R u16 Z790 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z4584,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2332 45),(R (R Z4998 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z335,Z3265,(R (R (R Z5698 u56 56) u112 112) u120 120),Z335⟩,⟨Z1161,(R Z4068 u87 87),Z1161,Z1161⟩,⟨Z2022,(R Z4706 u112 112),Z2022,Z2022⟩,⟨(R u16 Z2455 16),(R (R Z5152 u78 78) u112 112),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z511 u78 78),Z3337,(R Z5781 u112 112),(R Z511 u78 78)⟩,⟨Z1422,(R (R Z4172 u78 78) u112 112),Z1422,Z1422⟩,⟨(R u43 Z2212 43),Z4778,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u86 Z2780 86),(R Z5253 u112 112),(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨(R u16 Z683 16),Z3712,(R Z5855 u112 112),(R u16 Z683 16)⟩,⟨Z1572,(R (R (R Z4408 u56 56) u87 87) u120 120),Z1572,Z1572⟩,⟨(R u43 Z2248 43),(R (R (R Z4894 u56 56) u112 112) u120 120),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2991,Z5375,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3207,Z5610,(R u65 Z126 65)⟩,⟨(R u16 Z794 16),Z3882,Z7565,(R u16 Z794 16)⟩,⟨Z1779,(R Z4604 u112 112),Z1779,Z1779⟩,⟨(R u45 Z2336 45),(R (R (R Z5047 u56 56) u112 112) u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z437 65),Z3271,(R (R Z5757 u56 56) u120 120),(R u65 Z437 65)⟩,⟨(R u88 Z1244 88),(R Z4104 u112 112),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2054,Z4728,Z2054,Z2054⟩,⟨(R u113 Z2513 113),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3543,(R (R Z5785 u56 56) u120 120),(R u107 Z548 107)⟩,⟨(R u93 Z1494 93),(R Z4184 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2226 107),Z4828,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z5280 u112 112),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z774 u80 80),Z3760,(R Z5866 u112 112),(R Z774 u80 80)⟩,⟨Z1590,Z4476,Z1590,Z1590⟩,⟨(R u107 Z2272 107),(R (R Z4900 u56 56) u120 120),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3018 43),(R (R (R Z5408 u56 56) u112 112) u120 120),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z178,Z3232,(R (R (R Z5643 u56 56) u112 112) u120 120),Z178⟩,⟨(R u113 (R u65 Z872 65) 113),Z3886,Z7841,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1879,(R Z4656 u112 112),Z1879,Z1879⟩,⟨(R u109 Z2363 109),(R (R Z5068 u78 78) u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z478,Z3280,Z5768,Z478⟩,⟨Z1343,Z4120,Z1343,Z1343⟩,⟨(R u109 (R u107 Z2139 107) 109),Z4745,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2554 113),(R (R Z5184 u78 78) u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z613 u80 80),Z3620,(R Z5791 u112 112),(R Z613 u80 80)⟩,⟨Z1531,Z4228,Z1531,Z1531⟩,⟨(R u107 Z2236 107),Z4861,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2928 113),(R Z5305 u112 112),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z779 16),Z3830,Z5872,(R u16 Z779 16)⟩,⟨(R u93 Z1610 93),Z4564,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 Z2299 45),(R (R (R Z4917 u56 56) u78 78) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3047,(R (R Z5527 u87 87) u112 112),Z3047,Z3047⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3102 u92 92),(R Z5548 u87 87),(R u65 Z30 65)⟩,⟨(R u16 Z787 16),Z3873,(R Z7528 u92 92),(R u16 Z787 16)⟩,⟨(R Z1647 u24 24),Z4578,(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u109 Z2328 109),(R (R Z4974 u87 87) u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z300,Z3260,(R (R Z5668 u56 56) u120 120),Z300⟩,⟨(R Z983 u87 87),Z4012,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2018,(R Z4700 u112 112),Z2018,Z2018⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z5134 u56 56) u78 78) u120 120),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z501,(R (R Z3314 u112 112) u120 120),Z5778,Z501⟩,⟨Z1417,(R Z4164 u78 78),Z1417,Z1417⟩,⟨Z2202,(R Z4762 u78 78),Z2202,Z2202⟩,⟨(R u113 Z2617 113),(R Z5191 u78 78),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u109 Z659 109),Z3707,(R (R Z5849 u56 56) u120 120),(R u109 Z659 109)⟩,⟨(R u93 (R u86 Z1550 86) 93),(R Z4384 u87 87),(R u93 (R u86 Z1550 86) 93),(R u93 (R u86 Z1550 86) 93)⟩,⟨(R u43 Z2244 43),Z4866,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2965,(R Z5358 u112 112),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u109 (R u93 Z3147 93) 109),(R (R Z5579 u87 87) u112 112),(R u65 Z65 65)⟩,⟨(R u16 Z791 16),Z3878,Z7538,(R u16 Z791 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z4586,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2333 45),(R Z5016 u112 112),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z349 u87 87),Z3267,(R Z5700 u112 112),(R Z349 u87 87)⟩,⟨(R Z1173 u24 24),Z4076,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2048,(R Z4708 u112 112),Z2048,Z2048⟩,⟨Z2456,(R (R (R Z5153 u56 56) u78 78) u120 120),Z2456,Z2456⟩⟩,⟨⟨(R u107 Z542 107),Z3539,(R Z5782 u112 112),(R u107 Z542 107)⟩,⟨Z1424,(R (R (R Z4174 u56 56) u78 78) u120 120),Z1424,Z1424⟩,⟨(R u43 Z2213 43),(R (R Z4780 u56 56) u120 120),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2787,(R (R Z5254 u56 56) u120 120),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z685 16),Z3713,(R (R (R Z5863 u56 56) u112 112) u120 120),(R u16 Z685 16)⟩,⟨Z1577,Z4432,Z1577,Z1577⟩,⟨(R u43 Z2249 43),(R Z4895 u112 112),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2993,Z5376,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3208,Z5616,(R u65 Z128 65)⟩,⟨(R u16 Z795 16),Z3883,(R Z7596 u92 92),(R u16 Z795 16)⟩,⟨Z1780,Z4616,Z1780,Z1780⟩,⟨(R u45 Z2339 45),(R Z5048 u112 112),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3274,Z5758,(R u65 Z440 65)⟩,⟨(R u93 Z1281 93),(R (R Z4108 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2088,Z4732,Z2088,Z2088⟩,⟨(R u113 Z2516 113),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3575,Z5786,(R u107 Z556 107)⟩,⟨(R u93 Z1515 93),(R Z4188 u78 78),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u107 Z2227 107),(R Z4833 u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R Z5299 u56 56) u120 120),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R Z775 u80 80),Z3761,(R Z5867 u112 112),(R Z775 u80 80)⟩,⟨(R u93 Z1601 93),(R Z4496 u112 112),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u107 Z2276 107),(R Z4904 u78 78),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3031 107),(R Z5410 u112 112),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨Z184,Z3234,(R Z5645 u112 112),Z184⟩,⟨(R u113 (R u65 Z875 65) 113),Z3976,Z7852,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1885,(R Z4676 u112 112),Z1885,Z1885⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z488,Z3283,(R (R Z5770 u56 56) u120 120),Z488⟩,⟨Z1385,(R Z4124 u78 78),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z4746 u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2556 113),(R (R Z5186 u78 78) u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3680,Z5795,(R (R Z614 u80 80) u92 92)⟩,⟨Z1532,(R Z4236 u112 112),Z1532,Z1532⟩,⟨(R u107 Z2240 107),Z4862,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2946,(R Z5306 u112 112),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z780 16),Z3858,Z6958,(R u16 Z780 16)⟩,⟨(R u93 Z1614 93),Z4568,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 Z2300 45),Z4927,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3052,(R Z5542 u87 87),Z3052,Z3052⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10163 ok10163)
