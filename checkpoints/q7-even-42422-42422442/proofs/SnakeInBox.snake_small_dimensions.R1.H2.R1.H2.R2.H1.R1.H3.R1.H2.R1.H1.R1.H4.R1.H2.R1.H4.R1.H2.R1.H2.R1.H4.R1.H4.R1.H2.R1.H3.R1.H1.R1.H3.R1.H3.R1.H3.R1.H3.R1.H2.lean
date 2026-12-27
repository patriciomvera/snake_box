import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s29538 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 13825409102) (lf 1368227) (lf 1368227)) (node (lf 7181279307) (lf 7674728314962298044424) (lf 7181279307) (lf 7181279307)) (node (lf 15906676901) (lf 1153052359242137662) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731907717) (lf 3187075) (lf 9731907717) (lf 9731907717)) (node (lf 16040419471) (lf 116560715776084) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192781) (lf 7674674273965792755724) (lf 62128917192781) (lf 62128917192781)) (lf 62129856897103)) (node (node (lf 44533509398541) (lf 83572547584016) (lf 44533509398541) (lf 44533509398541)) (node (lf 171527639580696) (lf 950352989795991572) (lf 171527639580696) (lf 171527639580696)) (node (lf 1777875) (lf 828755800662409258) (lf 1777875) (lf 1777875)) (lf 134705544077493)) (node (node (lf 10330573028832560988180) (lf 1008889887468552216) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 581699) (lf 129756532932656) (lf 581699) (lf 581699)) (node (lf 761933) (lf 140748628820006) (lf 761933) (lf 761933)) (lf 3260675))) (node (node (node (lf 1597587) (lf 3539279) (lf 1597587) (lf 1597587)) (node (lf 12282290311) (lf 105565599809566) (lf 12282290311) (lf 12282290311)) (node (lf 100344827939109294114897932) (lf 6272559594774731063308) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040911015)) (node (node (lf 11476787339) (lf 918841536031588368) (lf 11476787339) (lf 11476787339)) (node (lf 100617462112403) (lf 1144037463540351072) (lf 100617462112403) (lf 100617462112403)) (node (lf 132506252353743) (lf 6272559595874242691086) (lf 132506252353743) (lf 132506252353743)) (lf 140203773485263)) (node (node (lf 936836693155233932) (lf 102266662158352) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 138001528610995) (lf 122608701145156) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510288981) (lf 1044932980823097394) (lf 6510288981) (lf 6510288981)) (lf 66528440295481)) (node (node (lf 7969822190145161576584) (lf 13825900622) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 125908377215173) (lf 1071986467847127148) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348696) (lf 8560172049193664806954) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293455))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 127555698213028) (lf 1144014372990861366) (lf 127555698213028) (lf 127555698213028)) (node (lf 130306960629901) (lf 7231862344203410636812) (lf 130306960629901) (lf 130306960629901)) (lf 15638241481)) (node (node (lf 1171471) (lf 1597626) (lf 1171471) (lf 1171471)) (node (lf 134702591025331) (lf 639585919447449608) (lf 134702591025331) (lf 134702591025331)) (node (lf 8855446076609772716176) (lf 936826793187737614) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 62129722499121)) (node (node (lf 1243039678253408260) (lf 100065759117336) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12953575611) (lf 1004417077119418404) (lf 12953575611) (lf 12953575611)) (node (lf 1008925627771322520) (lf 140753058922600) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 958573)) (node (node (lf 10551960982613777367054) (lf 1573050) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13490512007) (lf 7674485120582419595272) (lf 13490512007) (lf 13490512007)) (node (lf 942183) (lf 140750239547440) (lf 942183) (lf 942183)) (lf 3440927))) (node (node (node (lf 11208351879) (lf 3211631) (lf 11208351879) (lf 11208351879)) (node (lf 7315218445) (lf 1144037462735044704) (lf 7315218445) (lf 7315218445)) (node (lf 8781650092566125265038) (lf 7674611223571009454092) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7315742797)) (node (node (lf 13892722831) (lf 107215269904414) (lf 13892722831) (lf 13892722831)) (node (lf 34638307680295) (lf 116007872364556) (lf 34638307680295) (lf 34638307680295)) (node (lf 134705007206549) (lf 1153035863748902932) (lf 134705007206549) (lf 134705007206549)) (lf 1085498367919587536)) (node (node (lf 3691241495) (lf 918833290231250968) (lf 3691241495) (lf 3691241495)) (node (lf 17114325175) (lf 950373881993625642) (lf 17114325175) (lf 17114325175)) (node (lf 1827019) (lf 1062939679261065252) (lf 1827019) (lf 1827019)) (lf 9408965512754617893054)) (node (node (lf 123708011454623) (lf 17047224446) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135754527523827993837576) (lf 7674593206973476683784) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990851) (lf 140753461166128) (lf 1990851) (lf 1990851)) (lf 3227955)))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 14228062292) (lf 12148056197) (lf 12148056197)) (node (lf 13758980235) (lf 8781587002582412951560) (lf 13758980235) (lf 13758980235)) (node (lf 9003074085041038983332) (lf 8707908152260916215888) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10268844169) (lf 3416479) (lf 10268844169) (lf 10268844169)) (node (lf 104465014505614) (lf 954873085050912840) (lf 104465014505614) (lf 104465014505614)) (node (lf 53331750363153) (lf 7674728317161321299980) (lf 53331750363153) (lf 53331750363153)) (lf 13503521126143666995278)) (node (node (lf 10035389090457605750792) (lf 100065222246416) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12416639157) (lf 116009483894820) (lf 12416639157) (lf 12416639157)) (node (lf 1777815) (lf 1062942981286101034) (lf 1777815) (lf 1777815)) (lf 1103514964915290292)) (node (node (lf 88520954929301) (lf 12886196254) (lf 88520954929301) (lf 88520954929301)) (node (lf 1663171) (lf 17181597744) (lf 1663171) (lf 1663171)) (node (lf 123160135106764) (lf 855777391849898026) (lf 123160135106764) (lf 123160135106764)) (lf 3326211))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (node (lf 15503646887) (lf 927847086958428190) (lf 15503646887) (lf 15503646887)) (node (lf 130305886871749) (lf 765699906978791436) (lf 130305886871749) (lf 130305886871749)) (lf 1908841)) (node (node (lf 7453250302387237781643) (lf 107215269855256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602810945683) (lf 8265069196502723313736) (lf 133602810945683) (lf 133602810945683)) (node (lf 132505178579145) (lf 882793497424855054) (lf 132505178579145) (lf 132505178579145)) (lf 16040911055)) (node (node (lf 3422724115) (lf 8264961079325340647440) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109995) (lf 129756533358700) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288969) (lf 140749837697080) (lf 6510288969) (lf 6510288969)) (lf 13872496543862660726840)) (node (node (lf 2080595979) (lf 1474680) (lf 2080595979) (lf 2080595979)) (node (lf 125907840311429) (lf 140753327874156) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345474209) (lf 1153035865225297962) (lf 141302345474209) (lf 141302345474209)) (lf 3522833))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12550758539) (lf 113262584037454) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 8781388846397831544844) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449976939)) (node (node (lf 43432789794827) (lf 1597632) (lf 43432789794827) (lf 43432789794827)) (node (lf 101716973625493) (lf 950373879711924232) (lf 101716973625493) (lf 101716973625493)) (node (lf 1745107) (lf 7674674275065304383502) (lf 1745107) (lf 1745107)) (lf 13577312605488242360368)) (node (node (lf 99516071190661) (lf 112160387203096) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115691372703) (lf 140752454975524) (lf 106115691372703) (lf 106115691372703)) (node (lf 680011) (lf 140753864228980) (lf 680011) (lf 680011)) (lf 14093884496544902398014)) (node (node (lf 105014032031895) (lf 14228602964) (lf 105014032031895) (lf 105014032031895)) (node (lf 8486430125394151096454) (lf 765699906710355976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892581) (lf 140750642249776) (lf 1892581) (lf 1892581)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (node (lf 401421) (lf 1008908583326974006) (lf 401421) (lf 401421)) (node (lf 53331750412365) (lf 1153014972490792972) (lf 53331750412365) (lf 53331750412365)) (lf 7584194637)) (node (node (lf 13892706439) (lf 116561320345684) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730988573316399126) (lf 1004407179904008204) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834406036) (lf 882795697656070180) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7852679219)) (node (node (lf 12282175639) (lf 1080962876816883736) (lf 12282175639) (lf 12282175639)) (node (lf 106115691389089) (lf 1098994318964588586) (lf 106115691389089) (lf 106115691389089)) (node (lf 2056403) (lf 8707691955289546227748) (lf 2056403) (lf 2056403)) (lf 141303419248833)) (node (node (lf 123708011454609) (lf 131954818023496) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107132035269) (lf 8560054936911655288840) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315726437) (lf 8707718987882426777656) (lf 7315726437) (lf 7315726437)) (lf 3506487)))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 139653010145376) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 1153051256106614792) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986864231) (lf 1153051260938453072) (lf 7986864231) (lf 7986864231))) (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130854635749518) (lf 112163071918156) (lf 130854635749518) (lf 130854635749518)) (node (lf 101553901350691461298487312) (lf 8707800028486463782924) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 132507192090831)) (node (node (lf 114908697059469) (lf 112159850332176) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639129) (lf 122606956314666) (lf 12416639129) (lf 12416639129)) (node (lf 1827015) (lf 101165807632432) (lf 1827015) (lf 1827015)) (lf 8121147447)) (node (node (lf 88520954912905) (lf 123155906297886) (lf 88520954912905) (lf 88520954912905)) (node (lf 42336097181701) (lf 1062965522885083192) (lf 42336097181701) (lf 42336097181701)) (node (lf 778271) (lf 1062942977795948586) (lf 778271) (lf 778271)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 12416508041) (lf 918821193455861790) (lf 12416508041) (lf 12416508041)) (node (lf 130306155323589) (lf 1044923083876270092) (lf 130306155323589) (lf 130306155323589)) (lf 66528037642313)) (node (node (lf 112709673787531) (lf 1474627) (lf 112709673787531) (lf 112709673787531)) (node (lf 133603213598867) (lf 8265069198701746569292) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178579089) (lf 738668407435853838) (lf 132505178579089) (lf 132505178579089)) (lf 62129856946281)) (node (node (lf 12013707411) (lf 7527172381168909221904) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998013082) (lf 134155385176180) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973286937) (lf 140750643003460) (lf 5973286937) (lf 5973286937)) (lf 1007731)) (node (node (lf 12550627475) (lf 109963377180726) (lf 12550627475) (lf 12550627475)) (node (lf 8412670170696942895236) (lf 6272523563778688778248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345375905) (lf 855781789896425520) (lf 141302345375905) (lf 141302345375905)) (lf 3326229))) (node (node (node (lf 1543626759) (lf 3260771) (lf 1543626759) (lf 1543626759)) (node (lf 3288686629) (lf 918844287226576968) (lf 3288686629) (lf 3288686629)) (node (lf 61028197556295) (lf 6567788564747913576460) (lf 61028197556295) (lf 61028197556295)) (lf 15906726059)) (node (node (lf 87420906365067) (lf 14228414548) (lf 87420906365067) (lf 87420906365067)) (node (lf 828761849185206420) (lf 950340894631034892) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1744981) (lf 87970862727188) (lf 1744981) (lf 1744981)) (lf 132507192107217)) (node (node (lf 810731505810817156) (lf 131951596797976) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 140200686117023) (lf 1062965521677123622) (lf 140200686117023) (lf 140200686117023)) (node (lf 614427) (lf 8560054952304818077732) (lf 614427) (lf 614427)) (lf 141304358985919)) (node (node (lf 8191210140627843104910) (lf 17047175294) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874311) (lf 1062937482117349384) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876131) (lf 1098992666072973360) (lf 1876131) (lf 1876131)) (lf 3227943))) (node (node (node (lf 9740205138888510980100) (lf 3252619) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 892965) (lf 1008911881861857334) (lf 892965) (lf 892965)) (node (lf 62127843434569) (lf 882782497342357516) (lf 62127843434569) (lf 62127843434569)) (lf 1080994218402152652)) (node (node (lf 9346855575561) (lf 918844288233209928) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 1098994316951322636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974937) (lf 1098968479770247204) (lf 974937) (lf 974937)) (lf 16577880243)) (node (node (lf 12282224791) (lf 900825488791502872) (lf 12282224791) (lf 12282224791)) (node (lf 106115624272032) (lf 116011227922480) (lf 106115624272032) (lf 106115624272032)) (node (lf 2056347) (lf 8560226089090658467876) (lf 2056347) (lf 2056347)) (lf 1157564758318907584)) (node (node (lf 1008911880453079184) (lf 116561923440716) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8560262142083443769540) (lf 1044909887320358920) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852564549) (lf 1153035866164822072) (lf 7852564549) (lf 7852564549)) (lf 3244351)))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 10847144912192639614982) (lf 819754098831573022) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928551661581) (lf 6789041407241773760524) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 1153052362060709992) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403029131) (lf 3506559) (lf 10403029131) (lf 10403029131)) (node (lf 1378131176212152338) (lf 1144027567935701070) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 114912858316945) (lf 8781713105571002810380) (lf 114912858316945) (lf 114912858316945)) (lf 16175194343)) (node (node (lf 114909770817677) (lf 131951059927056) (lf 114909770817677) (lf 114909770817677)) (node (lf 12953526425) (lf 122607493185586) (lf 12953526425) (lf 12953526425)) (node (lf 1630359) (lf 129753110380592) (lf 1630359) (lf 1630359)) (lf 17114783975)) (node (node (lf 6789122479188201341064) (lf 1523892) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97926681115943859833552900) (lf 1044949469739245648) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826975) (lf 7674674290458467172394) (lf 1826975) (lf 1826975)) (lf 3326217))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (node (lf 15637880997) (lf 927841590876684342) (lf 15637880997) (lf 15637880997)) (node (lf 130306155323533) (lf 6272631652368769122316) (lf 130306155323533) (lf 130306155323533)) (lf 16175145191)) (node (node (lf 918813498284261508) (lf 12214362166) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929061900174174208146) (lf 1144026463994839116) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 132506252353681) (lf 9002776797980024717326) (lf 132506252353681) (lf 132506252353681)) (lf 62129856913457)) (node (node (lf 46730922074131) (lf 8855355968876922372112) (lf 46730922074131) (lf 46730922074131)) (node (lf 69823216672799) (lf 90165523906596) (lf 69823216672799) (lf 69823216672799)) (node (lf 14564368537) (lf 1098992669026058320) (lf 14564368537) (lf 14564368537)) (lf 17114816699)) (node (node (lf 34636696870935) (lf 123157516910646) (lf 34636696870935) (lf 34636696870935)) (node (lf 5302181895) (lf 1152998479547695112) (lf 5302181895) (lf 5302181895)) (node (lf 9445746397716005126304) (lf 1044936275599491120) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3490073))) (node (node (node (lf 10134560903) (lf 3211625) (lf 10134560903) (lf 10134560903)) (node (lf 352293) (lf 1144024268595511368) (lf 352293) (lf 352293)) (node (lf 100949364644900102929432590) (lf 6567806579146423091212) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846250155)) (node (node (lf 9731956871) (lf 16107724912) (lf 9731956871) (lf 9731956871)) (node (lf 1098979476296204436) (lf 1004392886252634124) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 102762974726248130400632852) (lf 1062930883168043028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507057856721)) (node (node (lf 954862087250813060) (lf 819754098428919832) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819325087) (lf 950357389318963242) (lf 12819325087) (lf 12819325087)) (node (lf 1810643) (lf 828752495148138532) (lf 1810643) (lf 1810643)) (lf 9445881521099734106334)) (node (node (lf 106113677910169) (lf 14228652116) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729259970569) (lf 7231862342004387381256) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 140753058463792) (lf 1892515) (lf 1892515)) (lf 3178801))) (node (node (node (lf 10268778631) (lf 3449251) (lf 10268778631) (lf 10268778631)) (node (lf 11476983951) (lf 113262584086606) (lf 11476983951) (lf 11476983951)) (node (lf 62127843434513) (lf 1071933684510490636) (lf 62127843434513) (lf 62127843434513)) (lf 130307833233612)) (node (node (lf 44531361898505) (lf 927853686511222860) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651826838) (lf 950352989393338382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974919) (lf 1044926383753330726) (lf 974919) (lf 974919)) (lf 8121131123)) (node (node (lf 31337759301641) (lf 105563317796888) (lf 31337759301641) (lf 31337759301641)) (node (lf 1153027620231119008) (lf 116012436029488) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6510321741) (lf 9003074047650059616292) (lf 6510321741) (lf 6510321741)) (lf 3187075)) (node (node (lf 319523) (lf 139651667968076) (lf 319523) (lf 319523)) (node (lf 8560262142083443769480) (lf 7674674271766769500168) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241477) (lf 7674728344649111994430) (lf 15638241477) (lf 15638241477)) (lf 3195205))))) (node (node (node (node (node (lf 155653) (lf 3408201) (lf 155653) (lf 155653)) (node (lf 1400995) (lf 139651802185806) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 1153029265873731592) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443547845) (lf 1153049061109858372) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268778629) (lf 3219847) (lf 10268778629) (lf 10268778629)) (node (lf 12819161231) (lf 1144037463137697888) (lf 12819161231) (lf 12819161231)) (node (lf 53331750395921) (lf 8707691942095406694412) (lf 53331750395921) (lf 53331750395921)) (lf 69826572574799)) (node (node (lf 44533509398537) (lf 810731505474273296) (lf 44533509398537) (lf 44533509398537)) (node (lf 171531867463734) (lf 116008409235476) (lf 171531867463734) (lf 171531867463734)) (node (lf 1827033) (lf 882798996190953514) (lf 1827033) (lf 1827033)) (lf 134706416615636)) (node (node (lf 84628054252196339615170568) (lf 12080889886) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 614467) (lf 129757338239024) (lf 614467) (lf 614467)) (node (lf 15101305045) (lf 8707691956389057855526) (lf 15101305045) (lf 15101305045)) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 1008908581716361246) (lf 15503646887) (lf 15503646887)) (node (lf 114912724082885) (lf 666609713886167052) (lf 114912724082885) (lf 114912724082885)) (lf 16577781927)) (node (node (lf 13624270987) (lf 1080971122617221136) (lf 13624270987) (lf 13624270987)) (node (lf 133602945179827) (lf 7600977402648716738632) (lf 133602945179827) (lf 133602945179827)) (node (lf 123709085573265) (lf 666610813397794830) (lf 123709085573265) (lf 123709085573265)) (lf 17114718443)) (node (node (lf 936836693155233928) (lf 1080962876280012816) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 105015911211163) (lf 116012436684880) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 855785095008075832) (lf 5973385289) (lf 5973385289)) (lf 66528306077753)) (node (node (lf 7969822190145161560200) (lf 14228553812) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 117111478853765) (lf 1099008065611399276) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348688) (lf 8707746001783609655338) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326223))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 127554490237064) (lf 109963646500936) (lf 127554490237064) (lf 127554490237064)) (node (lf 8707854109071898132676) (lf 7674584201973245181964) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16175145161)) (node (node (lf 17043571204107) (lf 1572899) (lf 17043571204107) (lf 17043571204107)) (node (lf 99517816152213) (lf 950352988990685192) (lf 99517816152213) (lf 99517816152213)) (node (lf 696403) (lf 1062927584633159694) (lf 696403) (lf 696403)) (lf 62129454063665)) (node (node (lf 99516071190675) (lf 12483493912) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115691405471) (lf 1062965521542905892) (lf 106115691405471) (lf 106115691405471)) (node (lf 761931) (lf 1071986464424575084) (lf 761931) (lf 761931)) (lf 1711434936395595868)) (node (node (lf 88521357615247) (lf 13423296584) (lf 88521357615247) (lf 88521357615247)) (node (lf 15503843527) (lf 1152999579059339272) (lf 15503843527) (lf 15503843527)) (node (lf 843843) (lf 936856480001851440) (lf 843843) (lf 843843)) (lf 3473695))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 401445) (lf 1144046258828066928) (lf 401445) (lf 401445)) (node (lf 8781650092016033906830) (lf 8560054939110678544396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129722662989)) (node (node (lf 10671480971) (lf 116561320247380) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407855638) (lf 122604942131212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 1153052356423565332) (lf 134704470204565) (lf 134704470204565)) (lf 1153054011731837136)) (node (node (lf 10268893331) (lf 927840489486008344) (lf 10268893331) (lf 10268893331)) (node (lf 140200551833759) (lf 1044951123436044330) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056415) (lf 1071946878650023972) (lf 2056415) (lf 2056415)) (lf 141304358904033)) (node (node (lf 106113677861009) (lf 112163608428616) (lf 106113677861009) (lf 106113677861009)) (node (lf 99135754527527676485877768) (lf 765686706665242632) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990819) (lf 140753863868464) (lf 1990819) (lf 1990819)) (lf 3277107)))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 1138821) (lf 1138821)) (node (lf 15369412773) (lf 139652204838996) (lf 15369412773) (lf 15369412773)) (node (lf 15772278987) (lf 9002947931467330224136) (lf 15772278987) (lf 15772278987)) (node (lf 7449944167) (lf 8781695128555888640080) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187435657) (lf 3441021) (lf 110511187435657) (lf 110511187435657)) (node (lf 130854635782310) (lf 1008916280579457096) (lf 130854635782310) (lf 130854635782310)) (node (lf 62127843385361) (lf 8707745985290935238668) (lf 62127843385361) (lf 62127843385361)) (lf 13503584177088541573198)) (node (node (lf 10035389090457605734408) (lf 12483428368) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 101717107974297) (lf 122606553661476) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728711) (lf 1071950180540858410) (lf 1728711) (lf 1728711)) (lf 1103514964915290292)) (node (node (lf 84122774184073) (lf 109961766567966) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 17181696048) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 882798990016774186) (lf 794719) (lf 794719)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3473749) (lf 4630585349) (lf 4630585349)) (node (lf 12416508069) (lf 954868684722700318) (lf 12416508069) (lf 12416508069)) (node (lf 112713566560397) (lf 87970325856268) (lf 112713566560397) (lf 112713566560397)) (lf 66528037642343)) (node (node (lf 1155085) (lf 13087522846) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 8855365006862502707272) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912724066449) (lf 936836692953399310) (lf 114912724066449) (lf 114912724066449)) (lf 17114718415)) (node (node (lf 1812127763) (lf 819734305072136208) (lf 1812127763) (lf 1812127763)) (node (lf 855786745484361882) (lf 129757338665068) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120967257) (lf 936853186835775550) (lf 8120967257) (lf 8120967257)) (lf 13872496542763149099064)) (node (node (lf 10671579283) (lf 17047126142) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172896167502018) (lf 140753864646772) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345441489) (lf 8707908131370195288106) (lf 141302345441489) (lf 141302345441489)) (lf 3178773))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 15772115115) (lf 116561118920788) (lf 15772115115) (lf 15772115115)) (node (lf 8707854107422429315212) (lf 9002749775282748817420) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040960235)) (node (node (lf 43432789794823) (lf 13423370312) (lf 43432789794823) (lf 43432789794823)) (node (lf 134702591025317) (lf 1004417075240370184) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728707) (lf 8707800029585975410702) (lf 1728707) (lf 1728707)) (lf 13577312604388730732592)) (node (node (lf 117108257235077) (lf 113259898847256) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200686117047) (lf 950352991003951142) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007699) (lf 765702099828031524) (lf 1007699) (lf 1007699)) (lf 14093884494345342271550)) (node (node (lf 105014032031887) (lf 15033909344) (lf 105014032031887) (lf 105014032031887)) (node (lf 1646665) (lf 87970057420808) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 1044949469739221040) (lf 1925349) (lf 1925349)) (lf 3326245))) (node (node (node (lf 13745036271623) (lf 3457393) (lf 13745036271623) (lf 13745036271623)) (node (lf 892977) (lf 918839889314283574) (lf 892977) (lf 892977)) (node (lf 62127843434573) (lf 801717702841729036) (lf 62127843434573) (lf 62127843434573)) (lf 893005)) (node (node (lf 13892837519) (lf 123158390112352) (lf 13892837519) (lf 13892837519)) (node (lf 105015777091763) (lf 950367282910494732) (lf 105015777091763) (lf 105015777091763)) (node (lf 9002984002601856041108) (lf 936838893184614436) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577896691)) (node (node (lf 10671546515) (lf 98966248030232) (lf 10671546515) (lf 10671546515)) (node (lf 141300197744825) (lf 140751649718314) (lf 141300197744825) (lf 141300197744825)) (node (lf 1728667) (lf 7674728330355460833316) (lf 1728667) (lf 1728667)) (lf 141304291786976)) (node (node (lf 864779649745617040) (lf 13422755912) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 114912455598217) (lf 8707628889501600137224) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852597349) (lf 1153029269094957112) (lf 7852597349) (lf 7852597349)) (lf 3277113)))) (node (node (node (node (lf 1138823) (lf 3490125) (lf 1138823) (lf 1138823)) (node (lf 1324087979878400006) (lf 16107110512) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1679437) (lf 1153055654153191432) (lf 1679437) (lf 1679437)) (node (lf 7449927751) (lf 1153052360450097232) (lf 7449927751) (lf 7449927751))) (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 7583703057) (lf 1144026468424073292) (lf 7583703057) (lf 7583703057)) (node (lf 114912858317001) (lf 1153035863212032012) (lf 114912858317001) (lf 114912858317001)) (lf 16175194347)) (node (node (lf 88520417992841) (lf 113259361976336) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953526453) (lf 10738098224) (lf 12953526453) (lf 12953526453)) (node (lf 2023647) (lf 107762877497392) (lf 2023647) (lf 2023647)) (lf 8523800631)) (node (node (lf 101715631349909) (lf 131951999451166) (lf 101715631349909) (lf 101715631349909)) (node (lf 97926090784102505085681668) (lf 1062972120357503038) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843423) (lf 1071950177184907306) (lf 1843423) (lf 1843423)) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 15637880999) (lf 105565331554358) (lf 15637880999) (lf 15637880999)) (node (lf 114912724033677) (lf 1062937482385784844) (lf 114912724033677) (lf 114912724033677)) (lf 13282196226605860044900)) (node (node (lf 112709673787525) (lf 1597620) (lf 112709673787525) (lf 112709673787525)) (node (lf 6863008549520194945170) (lf 8855365009061525962828) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132506252353737) (lf 7674584203072756809742) (lf 132506252353737) (lf 132506252353737)) (lf 62129856946257)) (node (node (lf 12013756563) (lf 8265042144118633463824) (lf 12013756563) (lf 12013756563)) (node (lf 1126002723126591642) (lf 17181179987) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8120901657) (lf 1044949473497514064) (lf 8120901657) (lf 8120901657)) (lf 1007723)) (node (node (lf 12550627467) (lf 112162400469046) (lf 12550627467) (lf 12550627467)) (node (lf 8412670172895966150788) (lf 630578717843881992) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397716005191888) (lf 1062947375842476080) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3408153))) (node (node (node (lf 2617368583) (lf 3309923) (lf 2617368583) (lf 2617368583)) (node (lf 401451) (lf 927851486481334344) (lf 401451) (lf 401451)) (node (lf 100949364644900102929465414) (lf 8707610877302113878028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16846282987)) (node (node (lf 9731956875) (lf 14228676692) (lf 9731956875) (lf 9731956875)) (node (lf 1098979476296319140) (lf 116009215295500) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 64327135043605) (lf 738671705970737172) (lf 64327135043605) (lf 64327135043605)) (lf 141303419363561)) (node (node (lf 954846693886673028) (lf 10201530392) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819325111) (lf 93464058789930) (lf 12819325111) (lf 12819325111)) (node (lf 1007643) (lf 8707628904894762926116) (lf 1007643) (lf 1007643)) (lf 141304358953199)) (node (node (lf 8191210140627843072142) (lf 13423345736) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259986953) (lf 140748226887688) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 140751447654448) (lf 1925351) (lf 1925351)) (lf 3260711))) (node (node (node (lf 84122371432583) (lf 3375481) (lf 84122371432583) (lf 84122371432583)) (node (lf 7315169293) (lf 1080969475899916342) (lf 7315169293) (lf 7315169293)) (node (lf 44535523123217) (lf 936825693676109836) (lf 44535523123217) (lf 44535523123217)) (lf 131957302051044)) (node (node (lf 26939175854093) (lf 927851487487967304) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651925158) (lf 140751649472524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729111) (lf 140748495519780) (lf 729111) (lf 729111)) (lf 16846315699)) (node (node (lf 12282159239) (lf 918839887301017624) (lf 12282159239) (lf 12282159239)) (node (lf 140750441922744) (lf 122608297689136) (lf 140750441922744) (lf 140750441922744)) (node (lf 9224371956932425629850) (lf 8707800041680603316260) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1157564758318907584)) (node (node (lf 8265006124671624741008) (lf 123158993305676) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7969930299079227113608) (lf 1062924286098276360) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6778560549) (lf 8707908139066776682552) (lf 6778560549) (lf 6778560549)) (lf 3350935)))) (node (node (node (node (lf 1335435) (lf 3440975) (lf 1335435) (lf 1335435)) (node (lf 1499303) (lf 1008905283181477918) (lf 1499303) (lf 1499303)) (node (lf 100344827939109294114947140) (lf 7674485122781442850828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257863) (lf 1153055660595642472) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 1597475) (lf 11476770955) (lf 11476770955)) (node (lf 1378164161762451490) (lf 1008922877649223764) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 123709085573321) (lf 9003074034455920082956) (lf 123709085573321) (lf 123709085573321)) (lf 140203907735759)) (node (node (lf 114909770817673) (lf 9664659472) (lf 114909770817673) (lf 114909770817673)) (node (lf 864792845495992472) (lf 122607895838776) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2023575) (lf 130852622024752) (lf 2023575) (lf 2023575)) (lf 17114783927)) (node (node (lf 7969714099905612644488) (lf 1573044) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 117111747322053) (lf 1062965524495695952) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 8707691958588081111082) (lf 1843297) (lf 1843297)) (lf 3195149))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (node (lf 15637717129) (lf 1008906384169500726) (lf 15637717129) (lf 15637717129)) (node (lf 130306960629957) (lf 738667307924226060) (lf 130306960629957) (lf 130306960629957)) (lf 15638257865)) (node (node (lf 112159850864778) (lf 13087719478) (lf 112159850864778) (lf 112159850864778)) (node (lf 8929061901273685835922) (lf 8855446074954330406990) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8855446076609906966728) (lf 1153014972625010702) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 62129856716849)) (node (node (lf 46730922074117) (lf 8855446040869469945872) (lf 46730922074117) (lf 46730922074117)) (node (lf 174826577117214) (lf 116009482977316) (lf 174826577117214) (lf 174826577117214)) (node (lf 15101272265) (lf 140751448309840) (lf 15101272265) (lf 15101272265)) (lf 16846315707)) (node (node (lf 10551960965571011592206) (lf 131953610063926) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 98531217785703672605851654) (lf 720654014831771656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9445746397715736690848) (lf 1062950674377408560) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3522841))) (node (node (node (lf 11208302727) (lf 3260777) (lf 11208302727) (lf 11208302727)) (node (lf 7315218469) (lf 1008919578309034062) (lf 7315218469) (lf 7315218469)) (node (lf 8781650092566125297862) (lf 6789167508031340363788) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 15772246187)) (node (node (lf 113809185431687) (lf 1335416) (lf 113809185431687) (lf 113809185431687)) (node (lf 34638441930803) (lf 950350790235832332) (lf 34638441930803) (lf 34638441930803)) (node (lf 134705007239381) (lf 140747420860436) (lf 134705007239381) (lf 134705007239381)) (lf 141303419347153)) (node (node (lf 1237015) (lf 102266662223896) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 950360687853895722) (lf 17114325179) (lf 17114325179)) (node (lf 1810635) (lf 882795691481890852) (lf 1810635) (lf 1810635)) (lf 9445881521099733975230)) (node (node (lf 123705863954585) (lf 15033958496) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729796874249) (lf 7674584199774221926408) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 1071986461069115440) (lf 1990891) (lf 1990891)) (lf 3244337))) (node (node (node (lf 110511187370119) (lf 3473785) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040419495) (lf 116561118969940) (lf 16040419495) (lf 16040419495)) (node (lf 53331750395977) (lf 1098955282677366796) (lf 53331750395977) (lf 53331750395977)) (lf 131957302001868)) (node (node (lf 44533509398543) (lf 112163273244748) (lf 44533509398543) (lf 44533509398543)) (node (lf 9076653868811560468630) (lf 116008006582286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 581655) (lf 1062940782262845478) (lf 581655) (lf 581655)) (lf 8121131109)) (node (node (lf 31337759285257) (lf 918817894920978456) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441873568) (lf 122609505796144) (lf 140750441873568) (lf 140750441873568)) (node (lf 794717) (lf 1153051257985663012) (lf 794717) (lf 794717)) (lf 3219847)) (node (node (lf 352291) (lf 116562057658446) (lf 352291) (lf 352291)) (node (lf 8560262142083443753096) (lf 7231979435594699227144) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241445) (lf 8560172060188781084734) (lf 15638241445) (lf 15638241445)) (lf 3260741))))) (node (node (node (node (node (lf 286725) (lf 3424585) (lf 286725) (lf 286725)) (node (lf 1466531) (lf 123159530176596) (lf 1466531) (lf 1466531)) (node (lf 13893214411) (lf 8560226073697495678984) (lf 13893214411) (lf 13893214411)) (node (lf 16443547813) (lf 9003074065242245660740) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187370117) (lf 3375485) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040583335) (lf 139650460008568) (lf 16040583335) (lf 16040583335)) (node (lf 62127843418129) (lf 1153022669072302092) (lf 62127843418129) (lf 62127843418129)) (lf 69826438324303)) (node (node (lf 10035244958226898321416) (lf 86871082516496) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 171531867463704) (lf 1062965520469164052) (lf 171531867463704) (lf 171531867463704)) (node (lf 1777863) (lf 936842191719497770) (lf 1777863) (lf 1777863)) (lf 134706416615604)) (node (node (lf 10330573028832560988168) (lf 100066161770526) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1614019) (lf 130856044576816) (lf 1614019) (lf 1614019)) (node (lf 15101305037) (lf 801734195516145706) (lf 15101305037) (lf 15101305037)) (lf 3293443))) (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (node (lf 15503515783) (lf 900825489194156062) (lf 15503515783) (lf 15503515783)) (node (lf 130306155323595) (lf 8707529812508821061644) (lf 130306155323595) (lf 130306155323595)) (lf 15503777959)) (node (node (lf 11476885643) (lf 107212048367632) (lf 11476885643) (lf 11476885643)) (node (lf 102816485367955) (lf 8265060189303468556360) (lf 102816485367955) (lf 102816485367955)) (node (lf 132505178595473) (lf 765699907113009166) (lf 132505178595473) (lf 132505178595473)) (lf 140203773452495)) (node (node (lf 936836693155217544) (lf 98965711159312) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 138001528610987) (lf 122609506451536) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901717) (lf 1044936279357980728) (lf 8120901717) (lf 8120901717)) (lf 13872496543863466164312)) (node (node (lf 1269787) (lf 15033860192) (lf 1269787) (lf 1269787)) (node (lf 125908377247941) (lf 1099008059235991647) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457315920) (lf 8560226092389193351210) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375377))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 127555698213000) (lf 113262181384270) (lf 127555698213000) (lf 127555698213000)) (node (lf 8117504253868195217548) (lf 8560027917512914272268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1080992019110461640)) (node (node (lf 17043571204103) (lf 1573027) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702322573477) (lf 74772361117704) (lf 134702322573477) (lf 134702322573477)) (node (lf 942163) (lf 1098956382188994574) (lf 942163) (lf 942163)) (lf 13577312605488510992464)) (node (node (lf 117108257235091) (lf 12886147096) (lf 117108257235091) (lf 117108257235091)) (node (lf 140200686117051) (lf 1062972118612672548) (lf 140200686117051) (lf 140200686117051)) (node (lf 1007709) (lf 1099008062188847212) (lf 1007709) (lf 1007709)) (lf 2089087)) (node (node (lf 88521357582479) (lf 13691732044) (lf 88521357582479) (lf 88521357582479)) (node (lf 13893165191) (lf 7674512142180183867400) (lf 13893165191) (lf 13893165191)) (node (lf 843811) (lf 1044942872669356080) (lf 843811) (lf 843811)) (lf 3490079))) (node (node (node (lf 13356032135) (lf 3342703) (lf 13356032135) (lf 13356032135)) (node (lf 3288637453) (lf 105565600006198) (lf 3288637453) (lf 3288637453)) (node (lf 1712209) (lf 8707628891700623392780) (lf 1712209) (lf 1712209)) (lf 7584194637)) (node (node (lf 13892706443) (lf 107215270101046) (lf 13892706443) (lf 13892706443)) (node (lf 93696104703966975552176150) (lf 950357387305697292) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406084) (lf 765702107344224292) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153054011731804368)) (node (node (lf 10671562903) (lf 954862087250280472) (lf 10671562903) (lf 10671562903)) (node (lf 17114325151) (lf 1062965521945559082) (lf 17114325151) (lf 17114325151)) (node (lf 1826971) (lf 1098968476816900132) (lf 1826971) (lf 1826971)) (lf 141304358904001)) (node (node (lf 123705863905425) (lf 113263120072776) (lf 123705863905425) (lf 123705863905425)) (node (lf 99135754527527676485861384) (lf 7231889363602151653384) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1597603) (lf 8707691962986127622194) (lf 1597603) (lf 1597603)) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 131956428636256) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893197963) (lf 1153035862943596552) (lf 13893197963) (lf 13893197963)) (node (lf 7047274567) (lf 1153049061915164752) (lf 7047274567) (lf 7047274567))) (node (node (lf 13490069641) (lf 3506557) (lf 13490069641) (lf 13490069641)) (node (lf 130853293572238) (lf 1080973874617516104) (lf 130853293572238) (lf 130853293572238)) (node (lf 62128917192721) (lf 1153029266142167052) (lf 62128917192721) (lf 62128917192721)) (lf 13503584177088541540430)) (node (node (lf 79724190736521) (lf 12886081552) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526455) (lf 122606687879206) (lf 12953526455) (lf 12953526455)) (node (lf 2023635) (lf 140748898172970) (lf 2023635) (lf 2023635)) (lf 134705476960436)) (node (node (lf 88520954929289) (lf 112160789856286) (lf 88520954929289) (lf 88520954929289)) (node (lf 46734412161093) (lf 1062965522482430002) (lf 46734412161093) (lf 46734412161093)) (node (lf 778319) (lf 936842186350526506) (lf 778319) (lf 778319)) (lf 3482023))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 11208532105) (lf 1008911880251244574) (lf 11208532105) (lf 11208532105)) (node (lf 130305886871693) (lf 828750301762093068) (lf 130305886871693) (lf 130305886871693)) (lf 66527500755017)) (node (node (lf 5167521805) (lf 1474595) (lf 5167521805) (lf 5167521805)) (node (lf 133603213631667) (lf 8855446071655795523656) (lf 133603213631667) (lf 133603213631667)) (node (lf 132506252353741) (lf 1062937482520002574) (lf 132506252353741) (lf 132506252353741)) (lf 9372026984762366017742)) (node (node (lf 10134659219) (lf 105565599694864) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078634) (lf 130856850292846) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288921) (lf 1062957274937262148) (lf 6510288921) (lf 6510288921)) (lf 2056315)) (node (node (lf 10671579275) (lf 12483739702) (lf 10671579275) (lf 10671579275)) (node (lf 7822338331541218279556) (lf 5239505895649074839560) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709622460577) (lf 1153051258388316202) (lf 123709622460577) (lf 123709622460577)) (lf 3277077))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (node (lf 15771984011) (lf 131954281709680) (lf 15771984011) (lf 15771984011)) (node (lf 8707854109071898083468) (lf 1153011673955860492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16846266603)) (node (node (lf 9961593089371192508422) (lf 13691805772) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702591025301) (lf 1062965519663857672) (lf 134702591025301) (lf 134702591025301)) (node (lf 1990867) (lf 1153051256509267982) (lf 1990867) (lf 1990867)) (lf 132507192107241)) (node (node (lf 117110136316053) (lf 116558433779736) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953575583) (lf 91265035534374) (lf 12953575583) (lf 12953575583)) (node (lf 679963) (lf 6789167521225479897124) (lf 679963) (lf 679963)) (lf 141304358985975)) (node (node (lf 8191075032088930599054) (lf 16107651184) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 44535120453701) (lf 936836692550746120) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990885) (lf 1062963868517138480) (lf 1990885) (lf 1990885)) (lf 3162407))) (node (node (node (lf 13745036271621) (lf 3482023) (lf 13745036271621) (lf 13745036271621)) (node (lf 7315267597) (lf 927847088569040950) (lf 7315267597) (lf 7315267597)) (node (lf 44535523155985) (lf 828739301008605196) (lf 44535523155985) (lf 44535523155985)) (lf 132507057873101)) (node (node (lf 7600770206283894702214) (lf 13087801464) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 135802102669491) (lf 1044951121422778380) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002017000365523092) (lf 1044925284241702948) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16846332147)) (node (node (lf 12282159251) (lf 105565599760408) (lf 12282159251) (lf 12282159251)) (node (lf 141300197744801) (lf 116010422517808) (lf 141300197744801) (lf 141300197744801)) (node (lf 2056395) (lf 8560172045895129923620) (lf 2056395) (lf 2056395)) (lf 141304291786944)) (node (node (lf 1008894837821472912) (lf 139651399532616) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 119310502109321) (lf 882780298319101960) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047258181) (lf 8560226100085774745656) (lf 7047258181) (lf 7047258181)) (lf 3309881)))) (node (node (node (node (lf 1204359) (lf 3539277) (lf 1204359) (lf 1204359)) (node (lf 1324114369164140578) (lf 139654083887216) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 59928820162629) (lf 720654015100207116) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927719) (lf 8781713156148537688168) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 167133284016144) (lf 1008919579114340430) (lf 167133284016144) (lf 167133284016144)) (node (lf 123709085573325) (lf 8707908114877520871436) (lf 123709085573325) (lf 123709085573325)) (lf 140203907735783)) (node (node (lf 88520417976457) (lf 116557896908816) (lf 88520417976457) (lf 88520417976457)) (node (lf 106115288703129) (lf 14161281072) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826967) (lf 114359947362352) (lf 1826967) (lf 1826967)) (lf 17114783987)) (node (node (lf 101715631349897) (lf 10604183582) (lf 101715631349897) (lf 101715631349897)) (node (lf 97926681079912863791333380) (lf 936856480203276356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827023) (lf 1098971775351783466) (lf 1827023) (lf 1827023)) (lf 3211529))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (node (lf 15637733513) (lf 900819993112412214) (lf 15637733513) (lf 15637733513)) (node (lf 130306960662733) (lf 1098966279404814348) (lf 130306960662733) (lf 130306960662733)) (lf 13282160193960349040712)) (node (node (lf 79174300680324) (lf 12214255651) (lf 79174300680324) (lf 79174300680324)) (node (lf 8929061901273753084066) (lf 8855446073854818779212) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123709085524113) (lf 765690005200125966) (lf 123709085524113) (lf 123709085524113)) (lf 62129856946225)) (node (node (lf 7748434236364146507923) (lf 8855337954478412857360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 950352990869733412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272277) (lf 1062963872007028816) (lf 15101272277) (lf 15101272277)) (lf 17114816755)) (node (node (lf 837756402512576650) (lf 113261912113206) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1630279) (lf 7674476113383164837896) (lf 1630279) (lf 1630279)) (node (lf 8302034753247350751392) (lf 855785088431358000) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3424537))) (node (node (node (lf 4764852231) (lf 3342691) (lf 4764852231) (lf 4764852231)) (node (lf 3288686605) (lf 1008916279774150728) (lf 3288686605) (lf 3288686605)) (node (lf 100948774286038799349235726) (lf 1153012773467504652) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16040943819)) (node (node (lf 113809185431691) (lf 15033983072) (lf 113809185431691) (lf 113809185431691)) (node (lf 1098979476296319124) (lf 122606285062156) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 102762974726248130400632900) (lf 765693303735009300) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303419363537)) (node (node (lf 954862087250813074) (lf 139648178307096) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015911309471) (lf 116009885630506) (lf 105015911309471) (lf 105015911309471)) (node (lf 104576584825608356753915930) (lf 8781415881189735350308) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304358887615)) (node (node (lf 8191210140077751713934) (lf 13691781196) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874309) (lf 6272631650169745866760) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 1062977062656868400) (lf 1990887) (lf 1990887)) (lf 3309863))) (node (node (node (lf 9731907719) (lf 3408249) (lf 9731907719) (lf 9731907719)) (node (lf 892941) (lf 1144019870683217974) (lf 892941) (lf 892941)) (node (lf 62128917192783) (lf 1044912086343614476) (lf 62128917192783) (lf 62128917192783)) (lf 1080994218402152652)) (node (node (lf 44531361898509) (lf 954873085252239432) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925142) (lf 140752454778892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680007) (lf 765703206855852070) (lf 680007) (lf 680007)) (lf 9224480056519836713138)) (node (node (lf 6715326495144419672198) (lf 954868684320047128) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1153027620231119008) (lf 116011630624816) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1810525) (lf 8707908128071660404772) (lf 1810525) (lf 1810525)) (lf 141303352131776)) (node (node (lf 1008911880453030032) (lf 131955086458956) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8560226109437932765320) (lf 140746615554056) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906709733) (lf 1153051259327840312) (lf 15906709733) (lf 15906709733)) (lf 3547567)))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 1368199) (lf 837769596852682782) (lf 1368199) (lf 1368199)) (node (lf 100344237589254090412032012) (lf 8707502790911056789516) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257831) (lf 1153055660864077932) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 13087408144) (lf 13624254603) (lf 13624254603)) (node (lf 1378164161560985618) (lf 116561118429268) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 132505178595529) (lf 1153051256375050252) (lf 132505178595529) (lf 132505178595529)) (lf 17114734831)) (node (node (lf 720655664502898824) (lf 139647641436176) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 105015911276715) (lf 122608298491966) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076798002143725928598) (lf 134151156957232) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16577781943)) (node (node (lf 7969822190145161576596) (lf 13423247432) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 125907840344261) (lf 1071972723750453328) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 8707718980185845383210) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211535))) (node (node (node (lf 10000375941) (lf 3440987) (lf 10000375941) (lf 10000375941)) (node (lf 15637880969) (lf 1080963978207559734) (lf 15637880969) (lf 15637880969)) (node (lf 121509793800333) (lf 6789140486433576091660) (lf 121509793800333) (lf 121509793800333)) (lf 132506789388489)) (node (node (lf 112159649513604) (lf 1523747) (lf 112159649513604) (lf 112159649513604)) (node (lf 101716973740197) (lf 1008922872817385556) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855446076609906966672) (lf 828740400520232974) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 62129722695761)) (node (node (lf 1243006692703223812) (lf 86871619387416) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 174830805049398) (lf 122606552743972) (lf 174830805049398) (lf 174830805049398)) (node (lf 15101272217) (lf 1062977066146562152) (lf 15101272217) (lf 15101272217)) (lf 16846250171)) (node (node (lf 10551960982613777399830) (lf 12214796342) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893181639) (lf 6051171642093026263048) (lf 13893181639) (lf 13893181639)) (node (lf 843877) (lf 140749836845104) (lf 843877) (lf 843877)) (lf 3359007))) (node (node (node (lf 13355786375) (lf 3309929) (lf 13355786375) (lf 13355786375)) (node (lf 352269) (lf 1080977172347093070) (lf 352269) (lf 352269)) (node (lf 8191291231262545068174) (lf 7010528436916257636364) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9224444023324234301610)) (node (node (lf 10671497359) (lf 1597560) (lf 10671497359) (lf 10671497359)) (node (lf 31339772796967) (lf 950352989259120652) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771093) (lf 1153022669609173012) (lf 134704738771093) (lf 134704738771093)) (lf 141303419314385)) (node (node (lf 2080579607) (lf 105565197107224) (lf 2080579607) (lf 2080579607)) (node (lf 140200551866527) (lf 1004407181917274154) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056413) (lf 936838887815643172) (lf 2056413) (lf 2056413)) (lf 9445881521099197104318)) (node (node (lf 106113677910161) (lf 16107700336) (lf 106113677910161) (lf 106113677910161)) (node (lf 99135754527527676485877828) (lf 8560027915313891016712) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925315) (lf 1099008059235991600) (lf 1925315) (lf 1925315)) (lf 3162419))) (node (node (node (lf 13490004103) (lf 3506553) (lf 13490004103) (lf 13490004103)) (node (lf 12819193999) (lf 12886425720) (lf 12819193999) (lf 12819193999)) (node (lf 62127843418185) (lf 140746883989516) (lf 62127843418185) (lf 62127843418185)) (lf 1957999)) (node (node (lf 26939175837705) (lf 116561319755860) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515577) (lf 116009215361044) (lf 1515577) (lf 1515577)) (node (lf 974871) (lf 93469226172458) (lf 974871) (lf 974871)) (lf 8121131093)) (node (node (lf 10330428896601853558792) (lf 8265096191712208519192) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1597507) (lf 127557509644336) (lf 1597507) (lf 1597507)) (node (lf 6241820749) (lf 1153014974235623462) (lf 6241820749) (lf 6241820749)) (lf 3227907)) (node (node (lf 417827) (lf 123159127523406) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 7674701293364533772296) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 8560226103384309628990) (lf 16443613413) (lf 16443613413)) (lf 3293509))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 131955623329876) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15772262603) (lf 8707800026287440527368) (lf 15772262603) (lf 15772262603)) (node (lf 15369543845) (lf 1153051260133146692) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004101) (lf 3391869) (lf 13490004101) (lf 13490004101)) (node (lf 16040386703) (lf 927851487286640712) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192777) (lf 8707718963693170966540) (lf 62128917192777) (lf 62128917192777)) (lf 69826438291535)) (node (node (lf 10035389090457605750796) (lf 12080775184) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106115288719541) (lf 140751649538068) (lf 106115288719541) (lf 106115288719541)) (node (lf 2023641) (lf 1044928582776586282) (lf 2023641) (lf 2023641)) (lf 134706416484532)) (node (node (lf 10330573028832560971784) (lf 12483543070) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1630403) (lf 134154579509296) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 828755793683021866) (lf 14832804045) (lf 14832804045)) (lf 3318163))) (node (node (node (lf 872488965) (lf 3375445) (lf 872488965) (lf 872488965)) (node (lf 12282290311) (lf 918839887703670814) (lf 12282290311) (lf 12282290311)) (node (lf 114912724082829) (lf 738678309214519308) (lf 114912724082829) (lf 114912724082829)) (lf 9076870068535266164902)) (node (node (lf 13624500363) (lf 13087473688) (lf 13624500363) (lf 13624500363)) (node (lf 133603213615283) (lf 8855355999663247949896) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085556937) (lf 87970460073998) (lf 123709085556937) (lf 123709085556937)) (lf 17114718439)) (node (node (lf 1812111379) (lf 1144013271063314448) (lf 1812111379) (lf 1812111379)) (node (lf 102816351084699) (lf 127557510103144) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385241) (lf 1062950677867495480) (lf 5973385241) (lf 5973385241)) (lf 13872496543863466033208)) (node (node (lf 2080595987) (lf 16107602032) (lf 2080595987) (lf 2080595987)) (node (lf 117111747289221) (lf 140753327775852) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890896033) (lf 8707800044979138199594) (lf 123709890896033) (lf 123709890896033)) (lf 3457297))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (node (lf 127555698196616) (lf 131953879056496) (lf 127555698196616) (lf 127555698196616)) (node (lf 8707800064226900869260) (lf 8707601870102859120652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1925227)) (node (node (lf 43432789811215) (lf 1572931) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702322573461) (lf 116007603929096) (lf 134702322573461) (lf 134702322573461)) (node (lf 679955) (lf 140747018207246) (lf 679955) (lf 679955)) (lf 13577312605488510795824)) (node (node (lf 117110136283283) (lf 109961363914776) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953575607) (lf 140751649669156) (lf 12953575607) (lf 12953575607)) (node (lf 761883) (lf 140753327358060) (lf 761883) (lf 761883)) (lf 14093884496544902529118)) (node (node (lf 105014166282383) (lf 13825949774) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503777927) (lf 1153002877594271752) (lf 15503777927) (lf 15503777927)) (node (lf 106994141370981130044981282) (lf 1062957271447273520) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522847))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315267621) (lf 900822192269885494) (lf 7315267621) (lf 7315267621)) (node (lf 44535523156041) (lf 9002776796880513089548) (lf 44535523156041) (lf 44535523156041)) (lf 925805)) (node (node (lf 10671480967) (lf 1144021519950659638) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407757334) (lf 950360685840629772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8117540287063797563540) (lf 90170691289124) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1153054011597586640)) (node (node (lf 10268893319) (lf 1008905282778824728) (lf 10268893319) (lf 10268893319)) (node (lf 9371810785588751548574) (lf 1071972721200316458) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1728715) (lf 140748494602276) (lf 1728715) (lf 1728715)) (lf 141304358772929)) (node (node (lf 123708011454617) (lf 116561655005256) (lf 123708011454617) (lf 123708011454617)) (node (lf 110514274869385) (lf 7674611221371986198536) (lf 110514274869385) (lf 110514274869385)) (node (lf 8929278100447367282850) (lf 7674701319752812838968) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3440973) (lf 1335429) (lf 1335429)) (node (lf 1026919682161262724) (lf 15033368672) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15772246155) (lf 1153049057083326472) (lf 15772246155) (lf 15772246155)) (node (lf 7047274535) (lf 8781713142954398154832) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490135177) (lf 3359103) (lf 13490135177) (lf 13490135177)) (node (lf 130854635782286) (lf 109964048662600) (lf 130854635782286) (lf 130854635782286)) (node (lf 101553901283135817486237712) (lf 8560226075896518934540) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140203907735787)) (node (node (lf 88520417992845) (lf 109960827043856) (lf 88520417992845) (lf 88520417992845)) (node (lf 106115288719513) (lf 116009886548010) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728663) (lf 97867272699952) (lf 1728663) (lf 1728663)) (lf 8523817079)) (node (node (lf 101715631349911) (lf 116558836432926) (lf 101715631349911) (lf 101715631349911)) (node (lf 55530505183301) (lf 936849883133509688) (lf 55530505183301) (lf 55530505183301)) (node (lf 1040479) (lf 1044928579018031146) (lf 1040479) (lf 1040479)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (node (lf 15637733541) (lf 105563720450078) (lf 15637733541) (lf 15637733541)) (node (lf 121510062301381) (lf 936836692819181580) (lf 121510062301381) (lf 121510062301381)) (lf 66528037642341)) (node (node (lf 9887797105876965343236) (lf 1474723) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133602945163411) (lf 1144024264971583560) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085556881) (lf 140748226936846) (lf 123709085556881) (lf 123709085556881)) (lf 1974385)) (node (node (lf 10403094675) (lf 105562780925968) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998078618) (lf 134154579869812) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120901705) (lf 1098986071956291652) (lf 8120901705) (lf 8120901705)) (lf 1040507)) (node (node (lf 12550660251) (lf 12886392886) (lf 12550660251) (lf 12550660251)) (node (lf 8412634141899923931268) (lf 720652915320127496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345441441) (lf 1153052357899960362) (lf 141302345441441) (lf 141302345441441)) (lf 3293461))) (node (node (node (lf 4764803079) (lf 3162467) (lf 4764803079) (lf 4764803079)) (node (lf 1053944578863022218) (lf 12886376568) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 61028331806735) (lf 747674507178983436) (lf 61028331806735) (lf 61028331806735)) (lf 15906726091)) (node (node (lf 9961593097067841052682) (lf 13826023502) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 134702322458773) (lf 950337596096102412) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728659) (lf 738678309751390228) (lf 1728659) (lf 1728659)) (lf 141303419363565)) (node (node (lf 117110136283269) (lf 123155503644696) (lf 117110136283269) (lf 117110136283269)) (node (lf 17114341567) (lf 116009617195046) (lf 17114341567) (lf 17114341567)) (node (lf 1007691) (lf 7674611236765148987428) (lf 1007691) (lf 1007691)) (lf 141304358985967)) (node (node (lf 8191210140627843104918) (lf 1523832) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259987013) (lf 1044923083607834632) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876163) (lf 1071971067906097200) (lf 1876163) (lf 1876163)) (lf 3211559))) (node (node (node (lf 40133852274697) (lf 3506545) (lf 40133852274697) (lf 40133852274697)) (node (lf 303117) (lf 954868686333313078) (lf 303117) (lf 303117)) (node (lf 53331750412361) (lf 855760899175481356) (lf 53331750412361) (lf 53331750412361)) (lf 132507057823949)) (node (node (lf 1187857) (lf 139651064529022) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 1062965519932293132) (lf 105015642841255) (lf 105015642841255)) (node (lf 729159) (lf 1062939682751217700) (lf 729159) (lf 729159)) (lf 16443662515)) (node (node (lf 10671546503) (lf 1008908581313708056) (lf 10671546503) (lf 10671546503)) (node (lf 141300197695649) (lf 116010825220144) (lf 141300197695649) (lf 141300197695649)) (node (lf 1663131) (lf 8707745998485074772004) (lf 1663131) (lf 1663131)) (lf 141304291655872)) (node (node (lf 1008911880453079192) (lf 113263388508236) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128106595131529) (lf 936823494652854280) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693637) (lf 8707800052675719594040) (lf 7315693637) (lf 7315693637)) (lf 3211583)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 1324114368157466630) (lf 17046683768) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 59928820162573) (lf 639588116121894924) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 1153051262549065832) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 1080977173152399438) (lf 1466419) (lf 1466419)) (node (lf 132505178595533) (lf 1153049057351761932) (lf 132505178595533) (lf 132505178595533)) (lf 132507192058063)) (node (node (lf 114908697043081) (lf 123154966773776) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416622745) (lf 14966587440) (lf 12416622745) (lf 12416622745)) (node (lf 2023623) (lf 127554087092272) (lf 2023623) (lf 2023623)) (lf 16577880247)) (node (node (lf 119307817394313) (lf 12215287862) (lf 119307817394313) (lf 119307817394313)) (node (lf 97926681115941660810297348) (lf 140751649931332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2089183) (lf 140748897255466) (lf 2089183) (lf 2089183)) (lf 3293449))) (node (node (node (lf 10000343173) (lf 3539287) (lf 10000343173) (lf 10000343173)) (node (lf 12416491657) (lf 918834391621926966) (lf 12416491657) (lf 12416491657)) (node (lf 121510062301325) (lf 140748226920460) (lf 121510062301325) (lf 121510062301325)) (lf 132506789404873)) (node (node (lf 918813498284261508) (lf 12215148598) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929043885775664726162) (lf 1008918474770874444) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132505178546321) (lf 7231889366900686536718) (lf 132505178546321) (lf 132505178546321)) (lf 62129856913489)) (node (node (lf 1220629) (lf 8265060158517142978576) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1004396186398179364) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 1071971071261786192) (lf 14564368585) (lf 14564368585)) (lf 17114816747)) (node (node (lf 1302559) (lf 116560447045686) (lf 1302559) (lf 1302559)) (node (lf 5302198343) (lf 8707493781512778776584) (lf 5302198343) (lf 5302198343)) (node (lf 9445746397716005191840) (lf 936849882931986480) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3473689))) (node (node (node (lf 9597689991) (lf 3178857) (lf 9597689991) (lf 9597689991)) (node (lf 7315267627) (lf 109963243356232) (lf 7315267627) (lf 7315267627)) (node (lf 100949364644900102929465358) (lf 765688905688498188) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16040943787)) (node (node (lf 87420906365063) (lf 16107462768) (lf 87420906365063) (lf 87420906365063)) (node (lf 1098977826827436180) (lf 950349690724188172) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762089264516544363790356) (lf 8707628896098669903892) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303419347177)) (node (node (lf 954862087049461892) (lf 864778000074522648) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 140200551866551) (lf 122606955397162) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827037) (lf 1153014974101405732) (lf 1827037) (lf 1827037)) (lf 140204578824383)) (node (node (lf 88521357598865) (lf 13825998926) (lf 88521357598865) (lf 88521357598865)) (node (lf 44535120437257) (lf 738665108900970504) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 1071984262045827120) (lf 1892547) (lf 1892547)) (lf 3326247))) (node (node (node (lf 110510650499207) (lf 3424633) (lf 110510650499207) (lf 110510650499207)) (node (lf 12819194023) (lf 109964049203272) (lf 12819194023) (lf 12819194023)) (node (lf 53331750412305) (lf 1062926485121531916) (lf 53331750412305) (lf 53331750412305)) (lf 131957302051020)) (node (node (lf 26939175854089) (lf 109964249989192) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076626847213796245654) (lf 122606285078542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778311) (lf 91270202916902) (lf 778311) (lf 778311)) (lf 2007157)) (node (node (lf 1253401) (lf 1080969473886650392) (lf 1253401) (lf 1253401)) (node (lf 140750441922720) (lf 114354779979824) (lf 140750441922720) (lf 140750441922720)) (node (lf 6510321749) (lf 8781713118765142343716) (lf 6510321749) (lf 6510321749)) (lf 3162371)) (node (node (lf 303139) (lf 13691191372) (lf 303139) (lf 303139)) (node (lf 8560262138234951729288) (lf 7674647250169005228040) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443580645) (lf 1153055657374416952) (lf 16443580645) (lf 16443580645)) (lf 3178821)))) (node (node (node (node (lf 1335443) (lf 3490127) (lf 1335443) (lf 1335443)) (node (lf 1892519) (lf 864791194616905758) (lf 1892519) (lf 1892519)) (node (lf 100344827939109294114947084) (lf 1152999579327774732) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911047) (lf 1153055660998295662) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403045515) (lf 900827137522073616) (lf 10403045515) (lf 10403045515)) (node (lf 102816619602099) (lf 1144030866470584404) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858284177) (lf 1153055654421626892) (lf 114912858284177) (lf 114912858284177)) (lf 16175194319)) (node (node (lf 936828446616682632) (lf 819754097892048912) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015911276699) (lf 116011631378500) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777753) (lf 17181179952) (lf 1777753) (lf 1777753)) (lf 1144050111280365750)) (node (node (lf 7969822186296669536392) (lf 13691682892) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 112713432342661) (lf 1071984262045827155) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 7674728333653995716650) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244303))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 101166211170440) (lf 100067638706230) (lf 101166211170440) (lf 101166211170440)) (node (lf 130305886822541) (lf 7010501415318493364236) (lf 130305886822541) (lf 130305886822541)) (lf 16175145189)) (node (node (lf 112159850864772) (lf 1523875) (lf 112159850864772) (lf 112159850864772)) (node (lf 101716973740181) (lf 1144030862041350228) (lf 101716973740181) (lf 101716973740181)) (node (lf 8855446076609906933904) (lf 882783596853985294) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 62129722695729)) (node (node (lf 1243039678052057092) (lf 12080840728) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115691405495) (lf 1004407181514620964) (lf 106115691405495) (lf 106115691405495)) (node (lf 14564270233) (lf 1071984265401319528) (lf 14564270233) (lf 14564270233)) (lf 1144052310303654074)) (node (node (lf 10551960982613777399822) (lf 139650191573046) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503794375) (lf 639585917098639368) (lf 15503794375) (lf 15503794375)) (node (lf 876647) (lf 1062953972912341040) (lf 876647) (lf 876647)) (lf 3408159))) (node (node (node (lf 10134610055) (lf 3342697) (lf 10134610055) (lf 10134610055)) (node (lf 892971) (lf 1144027567130394702) (lf 892971) (lf 892971)) (node (lf 8781650092566125297806) (lf 7231889365801174908940) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1941613)) (node (node (lf 113810124972175) (lf 17047249022) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638441930791) (lf 1004396184787566604) (lf 34638441930791) (lf 34638441930791)) (node (lf 134705007206597) (lf 8707800032884510294036) (lf 134705007206597) (lf 134705007206597)) (lf 1153054011731837160)) (node (node (lf 3691192343) (lf 900818891721736216) (lf 3691192343) (lf 3691192343)) (node (lf 12819292319) (lf 950367284923760682) (lf 12819292319) (lf 12819292319)) (node (lf 1810587) (lf 1044925280483147812) (lf 1810587) (lf 1810587)) (lf 9445881518900173848766)) (node (node (lf 123705863954577) (lf 1572984) (lf 123705863954577) (lf 123705863954577)) (node (lf 99135164195684672269221896) (lf 8707601867903835865096) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925283) (lf 140753326932016) (lf 1925283) (lf 1925283)) (lf 3195187))) (node (node (node (lf 84122371432581) (lf 3539321) (lf 84122371432581) (lf 84122371432581)) (node (lf 16040583339) (lf 139650863153278) (lf 16040583339) (lf 16040583339)) (node (lf 44535388905489) (lf 8707664920497642422284) (lf 44535388905489) (lf 44535388905489)) (lf 62129856929871)) (node (node (lf 44531361882121) (lf 1144030866671910996) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279136281) (lf 122606285127700) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511432038938879508502) (lf 801734202898137130) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 134706483601589)) (node (node (lf 10330573011789929414664) (lf 954846691940007960) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 565315) (lf 127558314950704) (lf 565315) (lf 565315)) (node (lf 761941) (lf 1062940778772693030) (lf 761941) (lf 761941)) (lf 3252619)) (node (node (lf 1351843) (lf 131955220676686) (lf 1351843) (lf 1351843)) (node (lf 5302231115) (lf 8560145008904202862600) (lf 5302231115) (lf 5302231115)) (node (lf 15906676933) (lf 1153035866567475262) (lf 15906676933) (lf 15906676933)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p29538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c5e261838d09a91f9644887e49e2b1a8c7874f139d6221ca788c3b7105f224441784fe9e1f1c5438c85e69e1b154c7564f0b8b2612cc29d85b29e13225c40ec86d10393c1e03781849db3164419c8ed89e0b0c540cc4f03868a0dda780c7491d66168277fc4b90b7138de71b8eca9dfb16640d7834301ba074277dc59906ba38c2274c14d09d13be62978ef78c621ca2755ce571d55167629484870b393bd626685729d570d4c1978331055a3aaa779c06f0ef53bc671280229ddf12942304eed89f20f8a775c72f1d593ba62c284ad0b653b9e2cc8ee69db31cbc76c8e289dcf0d0c7184ee581c23912771c0dd03e93b8633e828e9dbf050c0114bc589922f12753cea702ba21340de87c78fea1f1a76ec585095e16d23f3c8790fcd3b6e42287b590f21ed276cc1a31d593b5e2cc83591c613b561ac8e8c9da7165c1a881cf0ae21d6a768c7370e6a179a767c01901793b3626687350de93b2e2cb873906ba1d82764c4c90b0e13a2763c4c909d113961cd84e49d8b17d43394ec389921392424c84b10913b062cb83651d7f1a743af4ebd8d46179a75dc6a30d4e179a75cc27b06551ece2bb84c302ba14b42c887b29d6f0a7c1954eb5853e0cba74ec68f0d2a179a414ce9d10513ace4208eb19122223a757c29f05e93ab62c7871306721d22755c24b0bcd3aa61aa81711c610bee11482fa9d4f14b42d04ea5877a0fe2751c889110d1ece26c882911121efc3d98843037605fc07c859e900722244014e499c9238aa750c4c30a42136474fce4f1c553a7644488929d370d6c3ad4e499c92221a3e2c84b0f893a66424884b10f93a460b4871b05e93a360b28e30881f06cc20785728cf7164c33d4e7b8b0e0e6c2734625881a3902311c6250c461472735c73918171c6c3ad4c098bb6177c09982b8980b00f405e4bf990fa1ee642587b897ef026c05a4be18ca2026c12740bf814a15ca05dc0bb001602fa5edc20517b51e3e28285070f1d2f6e09882c71ce12f162c184e8978315cc712842b01792b2e10282c10dde0ada3fec83f0ff92b2605e87ef885a11042b947e38bfa1c121dfc3bf07f11f7e09887dd807a05423ecc43d0ae51e6e1e080228f070dfc26983968f0317d4121477b80062f6c1318bee8ef3192c3394777836606c4011433b91061e6a14cc777000d08560d8832e818707e416e829a800b1804339400397de3a345f781ff04d2094c1358bb517ce301c01f809b0ca2083c74b8c0100060dfc0028c0b059e0b2c1628bc517f22fdc0fe8129042a2f84117827704f209ec6028bfd1782302416d86b905321f743ef87e30ef21dec3c187d90fde1e0414a833b01860314003421583fa0b7414c87df0ef61f3c74c821517fa1854748400597de09ac603825317ce19440ff8269176a00fc107809b1d2e3004001800517f208ac11c82bd05922f841fa8bf7178a07e473d86e902520a743e6c7dd0ef21eac09f40059592026c32881ff049e00fc1078acb000a1de43e687dd1cd62fdc1948327054a0c745fe8e9917c2087401183890ae6110433c4e9983f20b7c10a82130c2a014c604828117813a5635c86329cd707f43748e95053500165f7809b0ca200fc3ec80b501de0a5435786728007000c0028031178a0b3c16182c918162fdc5fc85f10dd20a743ee877910ae19cc60686af0d9e1b5c6048c050e4639aa74bc03f087e02f274ac2db05ba2ff413b8be09d0f3a1c14a43b3870a10fc1d9439986fe17c426983989d2710ec21485728f7722043ee4791830a1e443dd4e9184fe3022747c56d0891018e031851c9cdb0e141d9406580ca147242ac1ff1cd91f4644087cc8eff1dfc3e8478b8b8e1e2c42a4e8d8c0209ac6034e8b8ce23a26326864f0ae53a1e3e688810fb13a160ff86050dde083c00682b69d0704a414c4e818f061f8a73fc385008e181c1d74e7d8bb619ca73dc4d109a6300473cc385008e181c1d847af83f208523c3c7870f5d39de3e78e7591061f7a226c50905f1111e226855b088d39ce29f83f89ce31bbc15c4e6f8cb6029c1274e6d8c0a1bbc15c800d041d39ae30586328cf7160c29a85b48cef19dc2e5867a83f707ec02982168f7b22443de4e698c2e1912733c5f90c89387e37782c50e11295e70f8e1a924b24944b5806f14ad3996026860f042d387e70e86b11c3d398e122823f0bf61912730c0a70ae5201e37785f70e05028e05185728f1f164c2d785ad0eb215b422d478d90f621f43c6878f100e1ee41f184fb0305397e43688069cbb164c29d84b50b69396e2c98495080a11726f9c5951c8536e66dc86c30d8237ca6dccdb90d7a36ea32ac6550d5939661998e578e7a1cec2f34e559c6a07541fdc1ad00450fd61fd850507e9195632a86530ae5394e29f819e9ca314fc0d04e4f9086393644488289c9706b40544e499112210a20ec3ff0839207e3c7881e9c8f0c5c0a6819e9c8b16541de840509261172721c3bd08c139061de85930936117271fc7390eb938f62c984a70b0a16ca71dc405088538e62cb871b0e721d8471bc28106610cb63a481a38f8a212c44c4199834614240cc432b865a15c41954e3582d606ac0ea4e338bee1912718c1af039d38be28b8507011e0fda716c53305fe1c9a715c58b0a4215dc2d04e2982c206f2713c52d0b39389604c809d0ae5388e2ef85cb0086083a710c131056d) (ReplayFast.packedGroup 6 0x11127efc5f71c663f762ea87029fb71f0440d88509fb33f2c5fc8e2c9f730ce47dc8eac9faf13ec39181849fab004c0484fd38e1e1d1a7e8c6f71eb13d4617f8f509f9f0e347274fcd881211127e5c15f05fe0612780c70f1e013f261db84549f8f1bf4776c6311dd93f1628481d49f8717f43394fc1880e15ca7dfc08d0c86049409183f500823ef604b80bc90a705cc4294fbb88b21c943a1867d0c52197c3704fb991321f140e04fb781c2117a7dac0e102453ece34f845e9f631cbc3a14e4f8aee1bf47158e4f09a93ebe72688430b412046408882a9f5b135c72688430b3d207e22986c5103e21ba401c3dd1006106a7d5c16b00453ea63878fa78e5e1d1a7d2c56f08c53e8e30183ae9f4301fc26a470d880a116a383c70d0b9a1c1a7cfc55108a93e762bb86fd0b3e393c26c4f9b82d604d27ccc4ed1cfe0b623c2c78510693e5e38d875a9f2b0f4c4174f938bf20eba7c8c21b05213e3e10d82f89f1b026c05e4f7d9efa1c927c5c63107c93bbe41d8eef1eee0e2c37b84ec9f13086c1224f8785321eaa7c2c6fd1c593e0e0238607041d3e0674c85a49eff18e41214f7d89f20f727bbc6310e553bbe7aa883b0c620f7427c87289d430ffc2294e83858608bc17b4e558436391e14f82f0912301141d74889880a1172441c21b05e12206212857290f31a0c2294877877a0fc2438c0370076139a436c05d0a39219637b813709d5218e2c185b290bf010c275485382da008a428c58d1eed1e36298878c909f166472a484b8aee3a8241fc5951ddd20f60fe8e828e9314e472341bf8b2206fa109c1f9042516962c585a4853707f414d429d83fa0a7210bc1f9042d0e561bf8394872f0dfc1cb439386fe0e4a22ac58d08a9136626184d889ab130c26a45a38b16168a3a3c58f0e9106ee2c881ba838316440e044598b1e1d1a22bc58d08b1114e2c68452840f163422b41f783ee081a400c84b10011df6438877c8807220c20147f991061fe2408c86d10211e9e43687a6901321e4404483b90f221da418c88910612036444880c9067224441947f38fe6219241cc7f310bd20963f988248fff1fcc3ff43bb907e0eea3d0c83f0f411e5e41f87968fd7218c3f547ad90c61eb241bc881106d0a6644082988b8f21442e34837909e171a41ac8530b8d155641e8554906720e42aa48319076155227fc83709fd202641984fe900320d427f4789906213fa201c80908050eee40083ba800f1e24003477d8efa001a10cc1f9043116762c5859c837b16440de459f8b16167a7bdc0190571139629b858709c93d1e0b281ce8e97163c3a54e2d8e2238b276ec5931db9390e24e8e429e3307a478c439980620e6270fc6051c3d39c61028e7090ab0b1442a4e85858a3a1271fc5971c7d083e0ff820e87570e141d543b1870a0ec237ac4cd0de904d626781348b73164c2dc45b78b2616da2dac5930b6916ce2c985b289db132427644e78992139a275c4c909d510461c48410875b0e141d643af870a0eba22ec59508b916ee2c985ba87930e1c1e4424f8406093a22fc59508bd116e2ca845a88c3165423044638b2a118a3b0c5970ec11d662cb87588ebb165c3ae42b9840a0ae215dc20505750ade10282b68567081415942b5840a0ad2710c2051c41074e2cc81d2839b16640e64e318b3238c20e7c599039d07462cc81d08eb7165c3ad475f8b2e1d7a796c53b1e8d0d561aa8f2c9d9b1c547664be184062f82737c2031cdd38f629d8e3c9c6b166471a4f7982e20d7c0eac59903a93afe2cb83371d7d3dde0dd855108a9389e296858b030a3b6c7134f75880a11223c8c79110993dce78987269ee312ac1f94f6f82be0b9a74dc5971d353db60348f6b87160fca7b4c4d3170d3d1e2c98585094e16d2402cf471009204e42588128feb1fd44464ee98b263ba2401c80310193d9e2cb87391d35034606880d700453d9614f8f209ec7059477d45a18b1616827b0c4051ebf161424a84429ebb076c7544e8d8b26076c7464f5b8b2205740de4f59826e3b1a7abc49908853d5643c88049c871a7c7214f538cfa18a4372488f9122163c44787488fc321c43f04eff8b26077c77f4f518e221ca2605c59906c6302a721c5991c853d3e05980229c8703ac72144d78986135a7a6c5930b6e16cc7a5c4b903d53d261db83e29e8f21e44344f4583fe0b4a3c2c007107e1e12443c357110d3a9e2c88ea69e8705740c04e298b220ce47144f1d8b2e3c727a0c53f011604940918097017a010401e8f3f87e614640cd4f3d9cbe1eda416c0e11c811fd6425882c8f531fd43d448179122205a79dc6170d59061e01a80b482fb061c279817c9dab164c0ed8ed49e733ac443344e58992139273dc4c91cf521ae436886a910f0a7c4434f3784f20be2748c03905b1221e1858e9089d3132427442f385e6221a71cc357035e38e4796432d8b1e0cb2793c5331e4d3cd603f87269e6709ec1784f319e5e0b5437f87010bcd3cbe0a7814700453cb62cc8171035e0752795c4050ae53ca634e87749e03162c2bd872f1e013c9e0c08bf90e4d39ae19f85930ece39aa179c88910e90bc6178851b05e53c963b283749ddb3bb4392432d865a06f2791c53903393c862ae855f065d3c7e26186fd09b13aa62cc8ea89e3b0d5c7354f1b8116394278cc5930ed23bfa03fce4d10e901ce03f80730045)) (q (ReplayFast.packedGroup 6 0xeea649c52d0b4125ae6e980fd1925259e23d857b0a5a162c713818100520f4c1ec882f0a92131c20d8661106a1e1c09f49658626374418c830d05fa25ac4b3896512b225f438886fd21461c9a80bc1dd202d44de2b68442a26b0d0c0d7832ea26706bc0e851318a1214641fb512f84f6090a896c3c501b61172895c08d07e544a68518e2ca1ef023487b512785020752892c1ab02d6073a7d7c5771f5d1a9635283949f3706ac7cd51238f2e2172890c1ab0ae5380637b8f269ba30bf41868313063237441b4836f135207a40f08997127e260c8898907134638040d189a70e0e1bf41498de29b830ce41498dc0834719f4388869d13560ce40d181c1018e1a7c4d050678a76419a700ce01134e442489089aaa2130ce429987110fd2266417382e304220a5c1488f2101823c2c0e0899d0f8201bc8844e018a6644844d583391b82380484d86bb0d0626746ff849b1341448671f8998a23f15b43ae511d83620ada88dc15f02ba286288cc6f3056d3eae0b78faa9ba30c4c6e889a890f311f41ff83b710f1445e06e81d0a207161488151158ed20d041bb4ed38ece3b4a889c15f02ba2612888c7110e1e26fa80bc34d01ba074a769d0170b6e141c2848ed2a21f41bc394510d8a7612d41fc50178abe15741a8901706a21d6a884c7b51f953c462c68f109e6b1bf479a50e18b0a43826e8d1011ba20c4c3839108a21714ec25a85baa2131bf46a451078c623502882c83b0e51440e25785b8a2030c4c4d150ff8a7612cc2dd4dd186261c1c4d18313061a265c29287690ece0c4c17e8711135615fc37e872f0e4e21cc43a8eb11d4611643a189a70cca402c35986b5133e268424a8dd09e6b3cd426a50fd882215ca87dc34f06ed43e612782810e6e1d8287bc643096e0fd287ad0f504c609641378c56a1eb43d461d825d1a9543d61298269187143ce09681749b2b31ec12e8d94a1e3010c759c605041d25f6295897c957b3acc2cf497d8a4a14cc4be461b8afa136230cc61b0c3214724bfc97f0a5a2af2877c6050e1143b612c82631b2d43ae389815982b2167a7b9c601041d135e1c684d68e8f1cbc7b98746a1d31c9c74c859e89fb14cc41d87b50e5213f40c04811871a2042873c4a10b7143962a385450659408629286fd0afe4082871c15f1e4d438625685b8a1bf30545dd80fd194d43761de849d07f1436e047831102d23942736ce6d07e1436618990a0a1af211441d907985fe3d4471686290dee41e27b2c33f1ec9223e29d84b30c860fc20acc88f108105560ac800d02a9435637e8726a1a7002c04850d1868a0dca867c33f060e0dca866c03f0169395619f8e54a197028401150c981d6118a863c349060e0d5414f82f104f20caa862c6510009430e250869f0dc9430634e875ca17f156c2d950bd86260dca85dce2b1feb3fd442050b9892e117a736c03b1cd942de1c48572a16b1d941a590aea167181438150b18dfa3fa2857c30d06e542b634e875ea1571d94854c345214f1a7471f50a59f0a428e74c8e2aa1430d041b9474b8d36116a0d1c1a30e95427e37e8fd8a13b146c0ea509b80de18c45fc5099844e008a757c5090a0e0cfc75747e98fd21f9c3e28f0d912a3c3284bc03f041d42563878726a127086c120509180fa021c011508f8c7619042f3508d843a08fa845c64b0bcd422674c8e2ca10f18a483c5085906a1ff41ca5083853e420639c832ea0ff195c2f3502d818e40b4103507d84960cc283dc0c7037541e642287b510821f940af8181030a04dc03482d5048a0a5c10882e48f970d1c1b946a58ffe1f2a350c6a50d42179a83bc5ff075d41d61e4851ca0e7031c7e448118afa107440884d4a0e3204c44c407f89aa01fc392506f900221f2819d033037541b61e280e91cb541ae2fb8e3320d3175438250678c8612cc1fc487f8f8e21fa832c6ed0e09418e0638caaa0c3025c05a505f8e721d8282ec3bd08b5416e2a7841ea0b301041d650578082180c1d85055876e3a82829c5770a4211ec1c68faca0a3036c0114faf9f5e1362827c3b10bfe1122826c1d52097038c07380229f67125c2028fb29c77125c71d50498d3e20fa823c21d00cd41160448198a08701a417e8198a0830ab437a503f8a0a14640cf503d8e263e9a7e3cf5510763f1a81dc6071cd940e6168880705b140de40e8846a06b05940d0503389f61152818c4691d4140be3418457040e13ec816c551037540ae1de84bca053192c33a502780b60902812c38b0dee3b0a811c51708c5408679a84d8a03f01041d747f58fea1d0a7f8cff1112d407634f845a9e13114c7848458a03721c412350198f6a3f6a80bc51b039d40561db80c71fb63d541f15013883e153c3a14fd78a621bdc276838b07ca3f5c1ef501184461c74313500f80760242806c0570121402e39790018e1e4002804c365200f1ce43ad5005887202e2801c72f08b1400634184589fff0c247c74ffd807600d42234e91806e3a427fdc03d01693fe638b82a30de906f60de85530e8d3fde12483309feb1ef47588f0d9e1a38a2431c53510c53fce205869108b53fc640e82069f771c3c397880910022254445887d1f753fbe3978fed8e1e11627f5c3290ae53fa67568f131c591e2626183f907ea0ed41c587891c9a13525fccfcb17f23d427f3c1af03a93f9601b80909fc700640a84fe1806a) (ReplayFast.packedGroup 6 0xf94189898303ba3bf44cc43e5834644f418983e5124221fc1898319127e256c0d1913d0af60f9449081610e22240c295858b0fee134418982fd0b42210442287bd0fca1ed4491895f030a069c19b8969124e15743ae89030fee13440d1913d0b160f9429589210e22058417e857b0b4221143da818510821ef43f2892312be069c19b831312b625a43e6892692d3141c29b875b0e72291c4b08a428f9b24843fb84d1034644f42c583e50a561c440b082fd0af6168442287b5030a21043de87e51246257c0d38337026e20ec39486290e4e1be437b89030aba1d6c28387150e3213ac1c287cd03fe181c75e47cd80d200a40b0824304220b9409487cd0539256e0d1913d0af60f9449081610e22240c295858b0fee134417e8a350b3e210442287bd0fca1ed4491895b12d2257c0c2855d034e0cdc860495b86260c6448190a912b528d623287110a561684422883b0e5218a434e86e494330e6c87b49698e22058442087e5124621143da87bd0a56162c268892712be06142838ebf034d259e0b087110a560ce487289639fea16820d3c0291eb607042a681a9034e012c404813f07023e1a490c30d0626265a48fcdd3023231f2481c30d0626265c481836f034644f41f2852b0b161fdc18982fd0e22058448f89611242258c29b89590af616844208843108a1f94406883b0f6a248c7168f5112be061437b862f0c561b0c35f813709d60e2c4cf841b07061be402749638e2225844ce492182c22482493c83b0f6a3f42490cb130e222584295858b09a215ec2d08841108621143f2882f10761ed449183811c5a3d444af81850df61be431581271242249c528492192b224824b0c52b090e3e0477b49598a6e139473d86f7026e438a493c7110a5615ec2d08845107638b477c86f709ca2672491c1f903fa0b92490c6af0cee199c68c491f86320c4c49f4903834644f41f28313061a265c4d3876510ff14ac2bd85a110823ac477589aa8c5b18b44b3478d8a6e4372312c6390d321b921f2c3131351068e18989a90f1a078418989830fee1e340f481e106de0da418c8313061a0bf40d181a5132e24fc4839113133225644d58dc11eb2269a0d1c7f703461e3418c8313061a247c49f85830a6a04dc4cb8ec70dee0f94714887f1c590f962c18535026e3b1c4cb86f71c5a0bf41b7886308ca160c29a84e7071607a47638603132e240c0b083e50a6621cc43e87bd0f7206ec0c280c1018e03dc078862514be126c52c462583d20dbc1b48c7d0b0614d476384e70c06218c0208433016e0ebc312809912b22912481c6f706de240c71688730f7a38a449089270e723a6c38a8704923f0bf4186831306321fdc3c6836f03d2160c4cb886306d2247c48387c10f6a058438884651246267429785491e0e25a425089628a931f0c40e87c10b221522491cf0b134d247e714892287cb14cc318806f030a3cf41f241a38fee1e341b781e903c20da418c8313061a0bf40d1899703c2260c0f4836f06d2247c0d289071b8226644d589598e72451c197491f86de07a41b482fd120e058448f8e2902c2247c0dd80c71356266450c89a0923f25843e04549818e0edc404854908a9068e4318583123e28dc4c18161134e26ac4838999034638fa491c161037625640638923124e429c490495992b2291c5318a5d14331aac71f49598942297c8538a44923f11944ac8a3d1432247c299911b1e1612840c08a3514721ed41db80c71fb528de51b89829eb3068c8844a3782c23bac44a89618f6a24fc4afc53303011e363fb85350b060c4c2db8769134e0c4c3fb85350b0616dc3b389ab062626a43fb867b05fa0c4c18c85830a6a16dc3b38769061a1e344af849b092a128c4838a3712c22944520c533213528de33285810e5e1fdc33d82fd06260c642c185350b6e1d9c3b4830d0f1a257c24d8465146e21d44068ea30e861bdc761838b015a108251bc7131df226724afc5350b0629044af8f2d146e225441d87b51eb245344b14f598a6a160c51b88950f6a20ec7ac8961229b057c7e8c5331fa238b27acc581229929063898ef910e63ac451b4a3f8a9e114a51bd00b1341257e38985350b06257c529815f0a661a0c8058f13112a1bdc3da8f588f1b256451f8a3d14821c3c3c68a392016453c44a8581146d1e3629985350b0619ec23284a30936247c51a806f0c623be43c6887b026e397c273838b07c9453e387900b229a225451bca3710763cb477c8a349fa33f440c0514d8e5e199429a85830cf611941ff900b11262034751841b204a1d0a838c3ff0d06107c8388458a28f14d42c191450dde38848a350e38e22438a8a5c6ef0fc5450e76191431d8d3d667ac8180a29306bc0f651478e0a180c27351459d8e3b0c0989143808a05428a0c55d0abe0cc289fc21f0c4d3c4e39787271e26116289ec313134944ee2068022a273118422f85190ade0752894c5371cf5440601e804109cd034689280d0a0b7087414440d181a20fee89281d303a205bc1fd4f159e1e1d7a6e8c0d301b2008a4b2c08100ea008a41ac03f1ee51fde6e88313134a0c4c3fb89a88ff71d6c78a875c8fef44044b28313061a1bf489489968f5b1d0c056905a8803131c09f4127805220342bd858b0cca1204027841b072e1fdc3fd88370f5a1ccc09f84c7024e20c2027c54907fe10044178835009e))) (q (q (ReplayFast.packedGroup 6 0x23862cb85930b322382537c5930b3229bc8b58a9a91db1a6434985e691c323bc47588e111ca259c4764a9b94de2a6c8c1913c953729bc104820b03fe164c2cc911b05860b3c57b8a9b070a2a7c08a810f0136465476f81ee953f07fc57485630aca0cbc8c083850a261bd454f86510bce19441c281ff0a22144c13b827d0c4e08ec847811f086239fa574cae915fe093c5c98651153d2bde2b285630a2614541998af715fe0bd453f918516b92bfe28985970a2a16641b3821b05ed2bde2b185650666144c2cb85150b322e4c8cc82f706cd2a6e16782c314de446c10581ff0ac2155c54d8ae9049e194454f811908863bda574c5130ac61bd42cb85150b32007404d8a9f0ca2179c10f82f706ce29fc8c48ae89537092454d4a9fa2ce2ea254dc2c30ac615941978a6f04fa08240ff85930b32460c8ca81ef028623240114a6f962e2b54129826b16222cac04d8e9715362c6c53782c3059e2c645c98b3104ee09fc13e86e9161a2cb457b80c31cee4562537cb1704d62cac56a82531622026c74b8a9b16362c845f085950aae140c2738ef708722c9453782c516322e4c13b827f04fa0d4c5868b2d15ee0b742278a6c94df459457f8b1704a62c4456a826b16562f842cb82d516620c7414f84d3163a2a7c19c8a6e95372c842ab850306120b241658aff09ce2cc42698a9a972715942b1832f172546662b285630b2e16641998b9304360d9a5c9c5130a2a0bd453f8b9316e52a761358b2a9537165c2c98599153e2a6c5158a6f12ce2a7256acb1704d22b528c2c25d15d12bd68c28af4a32f0b0c1974ba995ea09d45d44e65840a080c19942e98e260ba2585cb1704c62c2a0fcc1f91cc946562888515208d464e1318b7a97172e2c1318b48a323045c05a518f8406093c2ee8022a31b003c05e4b9384d6094c5c9518b822a07c25c9cb9317c22d728c4c26916e5461e13e8332853b1ba414e4ad9a30e2b8c1318ad8a30f09bc1348b3ca30b09bc5a4513d8b2614542cc85032279460e88d85930b3245fa8c0c5630aca09fc199517f811207ba229c3ff0e5e114a8bec9051212246c48e8967122d45ee0c981eea2f3016c02b828ca2cb16644c44a7f8b2e1664532ca6522ca29fa8bbc2bd065d4536289851522993ad62b285631d6945d60258070a2e302848b851738aae140c16182c51d8d45c62ca859904f208fc08990f2a2df03bc0f651578482455c148516d8b2616648b5c31703dd45a610f8240a2cf165c2c9876ea2cb0ce45105163809a454a8b0c5950b32025c08690f2a2bf1ae48aec60b0c69456e07780b6a2b3014c8a951578c2e16542cb864b0d9a1ab28aac30b0341454e30a8216a2a30c24849514f80a6183c10b514d860e0be289ec19f03dd446e2c9859903e1445e31a911390721f5a879c05701d91fa629e85b685d3058419c87e905d1062e0c590f2a2130b4c27182d0a1cb180433c50e39cfe0ebc01d82469feb0d347fa50dd8a7a079476e50a9876e11bc22a509b8a7a079c0ce4ff583ba445a7e8c0eb06a93e1e0f1837095671bbc15b4661806a04343304aab95562a9c2378ab2954712045514f8188d611c45524aa388ea121c5514aab88d211ec55546978d2e0f0c22d4f598b0e101424b866f074a110a1f7c3ef0bf200ec1d84f3d825e027c01144ef8a521692229c4750d0613bc22c84f109f2167c81b845289df225c44c881d1092114c277859e9dfb1ba40614ded9bde36dc35f8dec8ceb194430086749a7f350c68d86bf1a7d3bde01f80bc9d7f236431888ca9d7b0aec16b4e9b801e006c05a4e299c52359c1378c7c9cf735941378c7a9c53098c1348c4c9b83181416587089aa3370412982631aa137066af82591b1d31166e08c7504c631126e0c26f04d2357a531ca631aae09bc6344a6384ba09646264a5f85b204c415d4a5d83aa07b252cc00b0032054a528c009002a054a523c01d002202f2522c1b50ae5290e0278372947b07640e74a39892a16ca51bcc2904b2309a51ac90b015a27124afc909015a26ca458c7f706e522b67128ffa8f9b01e401143e58032055a1ddce25220202d2173c03d02ad0a662c185350b6d04fe0408122824f0114011404f8626013c18c893e812714ac2d0406d8a86167a035c75d0ebe1c64768404f87760e2c1c28127034644f429683e50fee1344189830d05fa1f344c188af116222b448389a9132e1834388815f12be26744208843108a14dc4ac83a30fca20ec3da8927133e38b47a88fcb0302157c2ba848300da01ac37c804f05ca0b9c0948337027e44940e881cf0f56017c14c809300450eee0d1913d0a5a1fdc189830d05fa0eec07789a9132e18340af895f133a211429b883b0f6a38b4432818092d315e42cf485d86a2034241bc5790902167a330c097016d049e189830d132e0c4c4d4815f06d2068c89e852d0fee134418982fd0e220eec077860d12d222c4456895f133a210442188450a6e25643f2883b0f6a249c4cf8e2d030206142ba8f2109061bdc09b829709d61be4172838b1ea2013e406858b0bd6183c093804f0c6a106c42b8661106d1836296848900de169476d8fca87770c4c3e6890687030e0430683bb10ba18d24b4c3131331257e29685a10b4a241c2bc8489133e25644ce495b8af61682491c20103fe090a490c04309d9240e314913090ff010c02384e68f9b) (ReplayFast.packedGroup 6 0x47d6376873ea3e70f0403e83f6a3e3087412151ef8b9647b62ed8704a3ab47543f151e18e5e47826a2c6651a8947ae3b38f9786963e5a8f4c5cb0bb61c0a8f3c21b05e20be40b682b8a3cb089c17c51e3a3aa3c32494c293125147865c18fa8a3bf140c2b951dd8b2e39bc04d85730e6e093a8edc21b0511476637791aea3af17f42ff84eca3ab17342ed8670a3a70f041fc4b2b8eca2caa8e8c46912d1414604d80b881ab03548284f0d8bfa1c0a171c7c11e190a5e17f871110761f9c71682e30dee0a5c16a51cf9b2e098c6ab51cd894a1a7c7db51cb8e5e3ea43358b82a393028414851c781d2008a813d027048d37ce24e8df28ebb1d7485651c586963b7a226c5070899409e8138090a3871d941a28374a3830d1c1b851bf86963c928dec6fd0f5946ee37e866b1f6146e61a29006a36f19ac056841ea2d712748b551b5869e0dca868c76521a140ae1fb902b07e946ce2839006a36319ac5d451af8c0a1c128d6c45f08c60ef426051ab8b2e1ce473083309f333b1c29b8f988f5b3a8c40685810cd61eb28d4c47b02b1469e0ff82d0926b11ec49a4f89861a3e228b3c533030a1ca4034862904893f4e10582d89db73d0c76d8c9295d3141c2848ae89d4b1bf48b34de78a76126c7524d239a4616c46f34df59bbe349e68c85b11b9921be4378d269bdf3f4c2a98f5a90df37d42d88dee90270d4c7234421890a02b433484210d96204c43751a58e4a0bce1798742a34718e431f8ed0a343358412c8d9094eb1c443878a7494971bf4525519f849e172c107519d870e132c28e519ba33611a44f2519b88ce11ec4fe4fa18a4a3e828ccc2a52325465663d84d31845464e0b18134a313356c1388dc6a30b059c033518381b2411e1e09046a3031b5c41a82469bef12947da4deb840a080417b4cdd9bee33742698deaa2e30d6c7b38f2920bd45b646888d30045455645d88b700453a060a691608b8f3a042e3466382d245521c7c47d0cc60e3c20d516b8d3e41728b3c57d0a4a18c41c68fa19f421caa8b2c16901120c440d049038a4a1bf426a872b0716240a58ec52516393e3e1b0871b02d20c447c75161862e41128abc2d905a21bbc15d513386b244ca6f9c69f1be5453638d8715056d44f62c0838d1e6944ee28285b4a257038488dc6ab08c137b625185b50a0a142422e856f0399135e2be84d69b7336e46f64f138e1e3c4a87cc0a121f13f662998fd89f9f14a47e74bf98a662fe27dcc1611f713dde2948f7694df0d1c5374aab95462aaa7c0c4751f01420e32890e492ff25f44bf4e4f8a42393a7e5c35721053d462998f50880714cc7e543838706100a550c603154128e62c28a38947b059451e418b80b2062a77bc09b1ded3abe1838eae9f5b14842bb8fac9d6b059475a4af78a6a2bda769c1e11da543c616790f0a1530a9c7665071861e05a484d4f9d88c2117c1e2913a9ebf1674243884710d61b2a111c29f041608241114edf8eca0dca75ac1d91dcd1d7638c87151da23a743ae4ea78a32142432186d507f139de0b4808f0e91382e02e83e70791289e51382d89c1306bc0e64da787fe42a25d4cda704a637325c9c34106e1238e37e88e29707224c751874296e711ac8384b5d870a0e247af4b45866e0dc25a0c34705212cfe29a85831d852cf61c4838709462cde070845c96630e141c3853b096a44aa596c38d0cd6322a595c34f06f12c662558b1896430e142f085cf0a72139c761814d0e092c7637e84d8963738246e586b51c1523e6191857291e723e4234847b11e523e647c846f11e12c661c2838701162c3629f83f2900b05c417c422385e2088411187771cae0cba3fac4711e92201436544d98afe1fd426c4aff893a21da57bc58309cd2ba610d835305f12a8627183b08ca7185c32985e68d8f0a4c33386c6953f14ac7ce4a9386260dc22a2c5450aa63a9a53fc6d30ed529be10d914c94db0ec42214a2985b217f4513c2d10dde1c0a470c1f30aca158c2ab850315b20ba45358be1145a0cbc15388e10b9e0e1451382c709ce1c0a513c8e1070a00441748ad914d62f842b1856503e628b419782a51452026c2ab850305b23b0c0a98f87016923865358ad901360ba451481f3145a0dc48b8915704f608745f085630aca0cbc15382a50ca2080c4708a2694d729ac1298263166d29ae59e825916ad28b61a08be094530c4c0f948e18aca158c01a9161051e026c011824f054a0cba174c2e904c609c45c142e9967a09ac5a241f394de2b6417481f2876701042ff83b285d329bc56c88e1167a09641388b5705d22e0a470ca6f15b2098c129826b166e2d14174cbe106a63ad20f9ca6f161629ac53788e105d207cc8c185150a06446c0d041f38b2616640f98b0a944f091c11f861d043a179c01185f7007a0b62470c5970b320d9c53f8a2c85d329bc5358ae9153e29b410282a505d2238401142e994de2a840448a6f154202c4536829714d61454281823f0422068408c8a9b1526289c1748a289543164c2cc8aa095d3164c28a85990a0600f4040819f154307bc5854a9f94d629bc54cc075211929b65358a6f15ee2e4c13b823f14da04545854a6d94de446c5854a6b94de45b45854a2d967e098c5b94a298b2a164c5368a7108d229aa513c5950b2616645148a2d08d2289a549c5950b2e164c5508a9908d22a4a54dd1931681)) (q (ReplayFast.packedGroup 6 0x20bc1da83f2872327540648391098e19fc2bd852b13b249cc4ee808b0a7e12042cf8a9f1086211409b8e4d1076066c0cc82fd120519fe3ba897312ee478c4ba44c78722131426389d50af614ac2c889d924e626bc37e84b7011614fc2aac1610e22190c3c444c7898a0e444ea899b02d20c2c78d9272898b03244a243dd8bfe17f47614391819225141c7ce8113350d5e01e8152837720843e381ba830b17fc33940cb8e5e1c3c8d240c9830a3c740648edd22063cb425785050a6a1db406586fd13ba274c3188d3308e244ac4eb40cb9dba14d44ec40c9830a3c744ee80c913b21bf44ea80cb096a03244ec86fd030a270478e89dd13360e3c17e82ff135e0a7c065910b1cba1db42ae855f06ae1c6c19a8f3320bd032e065847d13a50e3e0c280c913b2266c78e89dd13822ccc752872b13c23974388855f1f9626ba064c18513823c744ee867b2446119425a84a30e7227540ae85910cca274c4eb863107fe0edc40f867d245e26bc17f8f290a9a152c06440cb9056274a064c5830a6a14cc0ae85910b02199446388c313a6275c31883dd07fe0edc882880f1fb615541c786810cfe106c06480cb098a131c1c887849d4b3a944e94185830a276a794c53305fe1c448874f1d966e06144ed8f1d248a12e433d89e10e5e26bc85889d89e3b2cdc93a818513b612e433d8b370a662ccc4f0876321fe26bc4ec89d5214e274a59bc1a713812cce0c289db0e1e19ec4ea872b8a6605742c8858113b21bf489e872b13a5222624c8888830b166c299817712b63efc4208845107627040c289dd0eea2ccc59b89e11e3a26bc7c28e2d1ea2276437b863109ca274a59bceb10a6605742c8900b0e1e275c4178499080a0ed459b41859382061417f8729935e069e736899a830b2704299895b108a1ed441d88410f7a166c46181771f7e05742c88181030a04dc39489af1f0a38b4388896713b21bdc0d389e10b0e3b1c19b87390a0e3ca2394c53312b621142cd81771f7e12c44e0883b10823ac49238f1d13c21cbc38784591ea61ca27dfc9c124e2274c4ea8fbf0eea277433286771a8d3efe25b8fbea4e3266c4a289d51f9e39b4938927585fe26ba74ec71b06ae3a72939c9d91f9e274a938c57b13aa231c4618945135e11ec0ae8c930e222104421884521d2203441d87b50c593a7674e905ea043174c3394f3f8a7e15ec29590211e6a43a409b838b08ca3cfa414c83b0e491ff67d488290ff949be2ef8672a4db12ac1cd8444a4d7020408e4ff98dfe3fe28fdc30723f53b6e2bd8eda8c5b3d4437c86fb0c5949a602b8022a1ab149486a52678dfa48fa8ccc1b12331413e8278444a4cb020c0a48198a0b310cc82c52638c3238ca930c4af0cf53fde7fb8022a4bf1c041d2c3a509d9497637f86f4a48f1dbc39c924689fb04dc27e525b8b0a12b42da4d339a723f7c69951e38cca1bf46a391e31a911cae29d872aa44f023409243a38836489c3a14049874621c4880887f00911e3e3c7869b0942156c2ae845b0a2e1d6282ac46720a9496610d871b06c20be23ddc7bb1079492642092490659495e295895a8ffb15fc3fe5255873614dc3cd807707e544ee2c2849522761c32929c4950b69494625a867aa49f14f42da524d874a2cfa925c5e70cda101c125865ca493151c2d050e98a5643a2923c69d245d49163b190e09df305740dd43dd8c6214bc41d83dd09f23be2921c51b22e1490625c87630b7548fe23e882aa47b1b3c82f523b871a48ea415c57d071a18c4415523b8a4a15f426a523998fa2fd40788cc6a46f0d4c7c84f7d8e360d5c82f482b8a5e20aa188c169011e0c44729407f8a4a01fa72fc21b0485205624280ad102a439a415c4d51056393472f88751ef948d632d8410883b11b420e52339cae15ca918c6fd23c13fc63418ff0a0e711fc1ff9072a14f1c4489e506f8ec640961ad90a6978b14d45e24ba3970e09ac5d150138a760ef424d83f28f370e1c3cd4f6d901a3a8c8094815820e1ea440a4a3385fe28ca395c4c30a661cac39383b520dd39b6184821b10251ee624d83bd0a7639b46f3472b8a661c9c43a887d1c9a1ee426a8f6d03090f7641d8f550e5640941ee522f8e360d843b0522d84360c2411f522b8ec642b2914c69f0dc1439e24280ad0cd2107a3c7c7630d361284873878f0b65489e1c586f7167d489632186e0a4470a6433d84b90ed919162fa86449e531d6c79487609bdf1ef47588deea20b1b1440f886909f24412834c5c920d148862e785e10e0946762eb85e10e3e467290fc5cf0bae191290ec5d10bb208040ff86450481486e13b8240a4331fdc1bd44218526108290bc3eb07d2091c81dc04720750eae1d683ab1cfe00ec2fc8246a42b082416c521380863dca52fca5f05a548461a7876aa41f172c2e6873ea41b39fc59f4f939f2641ac59f520b9bba098c6bc52098a6a2f147d18af6a40f0fac43883aea40b19a414980ad18ed480e1318d7aa40319441274d699b76098c6b451ff848e423c8d94a8395060ce453451fd81b2087414651b3848e08fc30e8e328b6f1d9c1a291b30b6d47ee1bd837106961daa7c9c3e91f2547e607981ba9e3f04c419747fd8a4a3c7a3e4c7f706e10e5e01985f3072e1ff43e481f6a3ef17d432285d30ce1385e3a08e16a133141c28482f49e4f0bfc7934deb8a12141c17b8deb2131) (ReplayFast.packedGroup 6 0x4bc0da521186f648441b852758aee15e44f851278ed60dea782c1e301163c1274cc35d035e401c71f851b224d167629586310b3a3a64392419d8342067402b80371e7949ce26784c902ad49c66ec87231bc549969328dd90d6e374a932c6bb0d723832924c44508960a1c36d87610ed5491e0ec8349061e0dc28eac5ed03f247261ca87f90f9d38de7978bc499e3475467844fba392093a1f1c1af0e7238da0bcc53109f605e41f144e98a7213a2922c33f0445490632c824ea4672c8c592857287a304dc1e84375860e0dd2911c7670531478e328864d06614756131827104de31da678ccf104d609d461d4cf19ac209a46234ccf99e2333c2698ce8a0eb188c83a51c7902e1ef453a4877892621da8d3c12f02a146960478de6a333013c18d44f589520e7c22184450dae00d41fa445189ea114441851878e361d826f6c0df1bda077c2ad855f08ba14640e642078ed2440a0ddc4770a86210410381baa30705940ed81d2a303078c8b250b3a1660b52799c76706e9150e40b87bd1e6506ee2d185a50a8606ea89ec7f70635411e03e9046a13f02348c14ded83be37b22a2c34f0a8940b6290902ca0831c5c82044d78a46135a7ddc58f1f75249e17f8926844707fc11143bb89920eea7e3c5231f8d256617f89588a9311cc2a450238a4a427a741c2391d0506160c2844482130a4c084475fa0461d7a895c6e508621b7a887c6ef0e15042e13a826b021513ce8c3832e837713cc0dd42078a8e168a0ddc0c70376081a78ec6ab220906fe0638477037e168c19b88410ec21ef440b867d1e3906fe23b85a3037e2102428c6dd0dae111a036c84100da205c428510d82ea41d2882c35b20bd43e6021820ea183087c12243a59d660e941074fd387120e142254c1b983603f46604fcb899e133415b40a9849202a27cfc3131fa515163b290c0865b14b40ae83390e26258c2a2854706593b6e2968eda9467374408f41c18cfa3a920dfc8170f7a031c0e081bf09f63e7a4aeca3312b937be2a2815d0a561c3c6f792488c7b0c5c7e546378c7a18da7c5c38d1f15414601f9050a07340e412350db8a123ffa31bc6370bcd42de26590b6a16742cc16850b9891a1692858c477150d429e31886c4a1471a6c3ba5087840a469a824c07b1ca53dde0bd8f76a0870384819c499205f101422f502d8aee1352805c4cf099a0aea7fbc21d23093f2e0478e529f7f101485c4d338992165420284970d2e34ca795c5951e553e8e23b80c71f27205c3de85530a9e40ca7c2c3a709cd3dae202916a9ddf165420284970d2e38ec337866d16653806063902e8d0344a427281371c0113f629586310d02121c42284fd1ddd3d7e21c842d08b5039607291c69ea7145c0334f1d9e3a3d4a7acc635072a1fe442c4f5388ee40b2799c0c71e653cfe3fb90869ddb01bc7764f33a05a3c7627d84569e13199c14986ca9de31bf43924edd8d563a96202849320b91f0e87c828a88ab0d1c857406d8f861ef440e884100da11526f5c5950d2e2cca699cf592465300624b84050d2e16541de8ff3166619bc1ce8e3a9667179c72b8ef495431c6c1a5875e94eb031c819474b880a125c3a54a73894a1d2a526c21b0cfd25de3188f5e92eb0c5c93249738a1e059c778494187861472481c7771fed231e0b181430335230e34189d685f70d4c17d488785fe249c17143cd811a0c241b083cd245d21e671280bc905711f443c868307fe0edc40d8f090a962022410c21b047d207e02181568f1301a4122472b808a2a82340c4870b4919fe122823f0c7e083a331c967128115563f987d6898f133c2b944c589ce3e8c76343d382864662024c53f029601221e8c6f717890f3610d86a305e20914151908e875b1aac4fd4391840a080c195438f81c24122064c1370331018606484c521ba0e3c29286fd0afe276c03089dd0722274c243859d153e211409b883b1f8e410c7bb43918a4a1bf42bf85910956022c29f90db135e05843888f3f0f120bf43148f1b00fe14647b540618192131486e89db071e0e444e9899b0962232446286fd0afe16441d689af02c21c441e6862901120c5c8b081250246091493281430162018401143cd8a4a130c392807f10e621f44178849079a167a1d6c5250dfa0eb44e0888713c21c3c8518724875b0c2c25888c90c520224932916122ca0494123814301620b0c6f54391819212c4262838f011614fc1c889af0cc6266a1c8c53f0a4a1bf42bf85910aa90e3e262838f13b103264ea80c9072216442c084c50d0219fc40f84c30dfa149426389d3247e0e345398a4d09aa05843888827227a01fc41782fd076e0f4c1e8808924ca2a5c1d684a31801131e37e8581135e022c25a8525098614f42c881610e221e243958629098d207e06489d88f0b034c09146818722131429e8581019212e492085bb0cfe29d44ec86fd0a4a1a044e9838d227a01fc17e8629011209140918125012e0a1c3c291810dc11e1693280bc8d0314f42c0808b0d011cae04587270e4a0bf43148f1b0a324432340c5250dfa29d42c889af13c205847758789112a18a4414467f8722131429e9164819327541c8867b096a032429789d2819303241c889450cf6119425a84b9094616044ee89d313ae199431883ff076e200c1c58b3f15ee052c0a68f9323aa34f21c8c39113b5131e03f88730716)))) (q (q (q (ReplayFast.packedGroup 6 0x3b0c79082bf06e14c9e1a187c89e4f23040d78ff51e4e237499388e30a6e4ca2993c8a71e4e1bdc46088dd0a56233c1c280110042007400b90c7264e14dc2728ec30aea4cb42cf884510761ed44329154a65b11dc23488a0a64f3c9c991c0110042007400b932322d93c9e46093270a6e4ca479388a695970e140108acb09ce4cae166837095973c8456583709e4f237429b8343035e14ac1c280110042007400b90c7265a3c9c99584e69e4f04dc163832f0e7222ec79388dea65b14dc29583850022008400e80171d864cae2ba85a1108a20ec7169154a6530e14008802102a24884275532791824c9645388d311ba38ac4598845218e20ec71688baa6471bf446e4da79196369c46648f58dfa23d2432ce2d10ca0602990c51b1dc54c7e1408d9ea63b0a7c18390b2999b161478c93089997332c66685b119594c6e14e8d189e9301a43148f48a5934b2489944538af2114a98cc8670d8d4c5e3b484b92511303e4538011002e38f490f88cb1d7e11c470684af181e227298ac30f068e3e1a473c7110e1e239a989c3511479418e2369062a457141c1a7922a91ff1bf447f51c58ed21fa26c9c307238935566c982631aa9353e6c682631a9d3ca60af8f28981f02440378c0ea623077c8815309870a00441c4801d26114c3e1b280dd051d4c362c38b20a6172bdc8788b3ea613161425680b50889223e1c28387111d0a1e14381d4a60f11bc44f415988de0562982c8cd21ba2272978c74108354b7e29c84e6a16f16640d790b69f5f14ac7d7415783ce004401090710a9a055a96ec58316411a3629c92f08d174b7496f45bf8d1616fc34653038b0a16ca78dc15d1e354c0608c80ba9a933a247624c319a9230c2778c5230c623bc297fc0f3175d1d1e17f87469e470c540a68f22a5fb0cdc7804f2782be1c4c79344f192b613c47d352fb83be495297cc3f907ea0e7c3cd4a3f876e11c43418a3f1fd94bde0758fb2a5eb15bc221524386ba06bc9218ee29f2b057c3888f511f2a100a3c7c7630f1d4bce38b82ad05e94bc60a684eaa5df0cfc7c34eb9868a3df414f83071d72391a443c15d110d3d0679684b51e814bb60b2929d81ba073283dc0eb22653b3e01e8ecf02a51536183929c8a931524404854d20f54bae2a68808a4f720bc413923aa033031c23983b702ba406478350758b0a49ea80ac87f1d653c6e298806f2029049e10081ff04810196032907480f7022c78d807b0332058c09352e986960be2792c1e31e494b9e25584489a67161c6995283896e4a0a972c1e11d514b8e0f292889e970a647a58862a5c31fdc1b48298a22f17d43668672978301045e051138c1e18d488981fa8cd314e4761429d84be0a722f7c60f07b200ac2f791d503f219a488b478380621e0a319c58712410a761358cfc80a7183c0298632825304a414e52df99ca097c67752dd84e209646845077807641da96dc25d04de3392385c5db0e154b663c987d103f14b5e4a480ad12014b5648d80ad13ed352612e8d069a5335246a087231a514b4e05d92d304d2094c61452d3817633f412e8c2aa5a3176c33c52cf87960242966d04b109d4b2e0a68bc4924f057c49352c18a76126c85f905c89af4b0426b4921808e2482964c1f503e205947f351b7876e11cc22b508987fe46da5b6c5250e8f1bf43878746969f2dbc5b682dd169d024e8448092a58f043c14752c583de0182961c1dd24a93ebe37e8faea583209c40b9054a23f0374068910110e204727f5c1dd06e13f5e0d78572968b0c9c7f5475f968a3ea20bed11f0ebd05e67eb813702fa05fc3918178a57f059495ec3591fcd4a360f3853d062a05349468198902314bc37e8810a573020c0cf526d8ed60dca92ac0dd2265012695c856f0abe12ac894926d009204bc8d380b124aa3cba95dc51707e54ae62b7855f09560e7c0598444a533059494c52b7840a08041784d9f835e1ce41ae83308c67085c889863297cf367c1ec8be6a56b161c1cd8442a5670d9407587610ada15c4231851903a939460478e50a563412c13e9124817f39bc32880bf049d4abe12382450412087448152ad840a080c19a42b9899a0ae2955cc2b01e22f2a810c5c920414aa68f48fc29497292c52752a78402080c146497382c625ca952c1630575386e0d681cc9c2f385c70d52a386860d2415d52a18d2241722a1c4790a8546160eb8f6290b71fac42d4ea18a5e11cc7aa87b51e921c8478344f9902e3ac475084f908b140e604190388c3f01e410e91850522187c73150398292082481c529f8fee2e4a929c58524a5168e24085a2a53b0cfc1b850ff8ed243fa94dc34d06ed43863b490e09e0314ac7804fc19f82179a94cc1db0a7a460c0ce81cea52f0a1c1aa529586b20cba03dc16700f639420c0c15f05fe060284ed09d0ec14a4e28784cf0ace075422184490082412a948c35903a94a3e33785e6898b21c4262528d8b0621c49044ee3839e3b8c0ea508586fe4212945c341049d475e8eb84ed1d8e10fc29b901ea51314f42dd4a95864e1fba545ca8b08e62a52943c0f518554a161b286ab01d644e2941c1e31e814a0625a927f8a7616ca783c5311e0d49f629f879b004601ec1f941ab8356073293dc1e70fd137b62518dec8093022c29f8587073644a4255804907e605143cd80b11f9949e60cc92070cf504f6094813ca4ef) (ReplayFast.packedGroup 6 0x48ea228c4f708a10f8e1ae83e290bb077442e4b1980564752477c47d11dd23a62bf88e8830314cc0c045b78b0216da565c0791fed2b061b592e094db192c88b440b88164a823c1c5f10f0528be59e80c89457029c91a48ff96ba0322479c52f1dd90a5e0af82969057163c41548ef8a4a3e2a40ac293102923ae2c091ba84470c2411148e98a4a3cd21d2c58707490eae90b83aa91cf06cc8d548e58b36466a17dc71d05f5065612081950485238e11482f8919f00d483048a98e764102451c0350136464244dc5871f09223e6f282e11bd11c2e35989ba8c5b16642b9850f039d186e2e5870a8baf080c005801d01420fea2dbc46d2111162669f85890d6a1ae469e45899a321ac468b40858a7e02140cd451f94561bf451744bfa4c216147968a6c88af3bec28d8eca88a71aac959437d86ca1aac075817d25661d3484e415b8a2e3e920abc6f70dfa1a3448a40c991ba0e1406488d502ae1bdc37e8b3f11a5055e464837d1196230422b80c911aa23341c280110bc2008400e85cf002e055c0f4834102b62cfc697838d22d9056e381870526562bda0abc8c908ae2334467837d1196119c1db815b11ba230406488d502ae229c0ae8533036e1634008801d002e03b444e8091018e01bc7ed8ea1158220221bec0c911aa115c466815b036e233c2ee801d0b9e005c44788d90ce22cc4235866501da22740638cca82af233400885dd0bc2008400e85cf002e079c96e84190e0645b40ab88bb0e2205841be88cb111e23643388d4486fb1494261858d076e49ea064c8dd0a56233c4648457119a4744420881708d21604460815b06fa229c20c851f0192232c839889d037f0d047c340c991ba232422b88cd0b020df445388cf08d2106428f852b23a2210c726859b1182056c0088021003a005c0df916d097e186c0f1808b019106fe20c852b23a2211441d8581164222cc2ae852b070a3d940a688bb1e0a1c444b3889d0e4a237c3148e2f037d10661c286f70dfa22cc34688d286fb237446788c908ae2334460815b070a05dc20c837d119643dc466837d119614ac8e888450f6a20ec0088021003a173c00b88d908a6237c2c48e2d22aa0c3410d808d1cda4cb22c4c3850022008400e80170dfa22cc469853710ca3ae48aa437d82ba14ac8e888450f6a20ec421880d1082226c1be8fcf0b1222ec38882ff0c5a38b220cc59b08ae23340ad81b7119e0e14008801d002e03b444e81ed016e031c8318caf182a32a425e84190db632b222bc45711aa23742db9257108a1ed4453852b11820e142eb86f70dfa234c2c384ed026e16240c088ba8baf115c46a88dd0b6e495c422883b114e23040088021003a005c716858922a916de464845711aa15ec46e88c1119e0044010801d002e4c348b686fd097e2c64465846f06823e1c28fc2fd061e43a438888ba897f237400b801d004200448b686fd0bc2173c38188d50af6056c0db88cf01da227492b80c708ee21044218f931d461d0c1358cc488af104c46488c102b623744678585199a236425f81e7260a437479685b7018e115a25fc8c911ba333446c815b119e17742eb88a7181e14cc0ae876711be1ab43979001097e225c44c8b31103a1f1444e84790a3d22861318c72903714f40f54747867e0c341b8451f91b2380444e44bfa43e163475f88d911be232c341870f076e12fc5cf880882b723040ad851f0b1339b4459451f8e8e233c46e88ab0b12147c40d850911923b4c1a188a11145115e46f88cb0d06115a451c8d9114e0044010801d002e455429980110042007400b82ff11be45b434186fd1e2522861c28b3f15964ca23a3c8ab10364454464451f9156147c1ae87391df63f9c85b85a9263e38fa28fc8ab0b12166446e919d0a3e14d440d8ee71c6222a447288e911de0cdc3a3481b83c2232222bc3b71fde225c40e845720aa46dc23888a12612228a2c4c8ab0b320594460858902b614f47ae919c82b7056c46a45899156230475a815b06ba3a3447544bf9036225451f415b915623240ad81d9069a0c641b8415b9182056c479834311ba488485e88e282b74c9c46e852b119e3c9c0ee88e70b4a2104479859b0a8216642c6836f232e431c9108589097e434446588ff233a0edc387815b105e130c46948e788ee4c1a2c4c36f002200840a986f705aa166c2a083430a5616642c685a510823ac446583b70b121cb439c919d11fe0ca40e2870f1dc211622c4c011002e0774048877b06de00840a98343035e0e1400e85d70b9e42dc19880b5144e239c1228e6310a21622473c1af070a09ec13c909d1fce056c1178b9511ce20ba5cacb9507b22e62910c8f32649465e47988dd11c64c92479c8f3218e22ca479d32703ba0d0c0d783850022007405a88f31fce1424994922119e24cbc2ae8f21232e0b14275532f9d860b3c2735221870a0e242ee85cf0ce619e42c384451d86139c36d82cd06e523ce008932703ba0d0c0d7801d016a23cc910532d841e08fa910c385244245041958da721e948861c280110bc2008491082b702a20cd42ae84ec9b4f0b0c16284ec91e709e40279327018207741a18f270b360dcc99690b70e721dac008801d016a005c048824511ba14ac467838510a223cc6d385a4a65b237429588cf0aea161c2d08da79082205c6d3532786860e147548ee70a124c9c9948acb09d6)) (q (ReplayFast.packedGroup 6 0x2da66b0825f1a952d9e131827123412d965b28c6d04d6320a5b2c27504d236ea5b1c2a722790856152821495070e1c1c480c9094a4072511ca8314452d863fb90a09643026c5904b5f8136093a450c8a118852d766378263187d15f604d928a8a4715f42914b5b84062d525acc6390bcd2d5e5ab8d8704c635325abc25904a635625a5c387169603225aac69f019223b200fc00f003e054c8434b53803646325a6cd9504d2094c6334ae384ba31f256fcadf15c609745ab4adf84a609a456f45e38032003405e42af8bc61c5c01182af0de92d2e252845c9673026c8c743fba0960fea59ac0dd24d52c8601a80bc853b0a746844b1981d60322587d0151d852c066f7893e9593086c5644af9815a267a564c23f1592045456ec03517ed2b2611f8289022a233a562c00d02662b22561c019001a02d21f2c00b07c92a060c88a7b806e05424c0c5cb0b9a3dec127497f8c0a425a4b5c96b181925f6027824692e3040c07b8c1a912334f469683d51a691c662e48fdc8b87170c8d390fc8b3b1c442ce46a78d4e1c6488248618b0a493a424c48d0d9520960a6819890470cac88c8330903f059c82447f3853e089c17842e5854e1bd20fcc76d0b7104a609481f905c91fb62028f568fd3211441d88431c9a14a481683d90e491f5e8018f390d891f1e0f4926089e33ac442484f08f5f1ed414b813703011e8e35986bb1a311e860aa8b5d05a51e7e7128c048f3b0c5c95c4787967e22445e2478186ba2c823bec2df05ba36c239bc73701f6040c5dd4737979603e465346e99a2a2f3407e8c2e8d130aa437a46498b0e3dd230ac72f1f71184e3808ec68c23128c7db45eb92fe25f429085271301171e39a87371d763c522e2c20104060a2a2e1c00b1fc517068d7920c8b7f013c1bd458b861a424a2aac30d23cd13fe186925889231ce44cc448f87ba1b7c20bc5f90bee3b0a1f0d2b51f8613921ccc1db0fd10e0e3008780830b061433b42b9899e0ae21bfc089048d0cee2518fb486170d64826429b8616067a139c2730d6a1b045ce427397421aec5cd4267899a132438142658aee43a2130c2dd137507f610184cd0996194430085e6837b18043bc41418c963f0a067c60b0bd61c8c74a40c3837a2cd413080cf05922d6c1678b6901862d8c39181bd166a098406785690ad60b0c19989ce818706f459a8261019e0b3c5b4826509921d045b283b316be17c41bf860116d60b0c5ac86e903fa0b245ad81ff045e04ac36b8b4b16ce19cc06186150c8e171a067c267160209941308b55037a2cd42b58569099209ac5b283b316be033c15e82cb06662da42698a7a819f099c0de8b3504c22c042b585690a1e14045ad80cf16c608ec561819f02f60504139896c819f09942648b5504ce06f459a826b16ca0ecc5af81ff0a16140431485ed019e02541168af91696183c8a787d710720a6c1e583f10c6a10e4182c6af0ced0a6e5aa81bd166a07fc132809515f208b45a5914f0f9e1fe4264826b16ca0ecc5af829b07aa2d8421c86770db62daa14dc26509922d5413381bd166a09841358b6507662d7c580856b0ad229dc3c1827386660b145b440cf8c522d6c58081bd166a143c2808ac3033e096c0bd80cf12e1099e58081bd166a098413982c516d2099c5ad8265037a2cd42b5856909921d045b28b6b07662d7c269814102f62b0c587823b06da2d8c198872315010506132874116ca13241d98b5f09a600c45b581410f621e1c3ff87ed07320c1420987230cee1b5c5b1427384ce098426684c92165099e26487f684cb2d541348adc84c3133c26685690ad6266419982b706620cfc4cd425b8992142c28083f707f210cc81d42578992133c40f412b8c2e04aa067c4c9019d09461ec8b18837b098c5aa412b899a132c2fa908a819f0f2c1ec83db16be41645b040cd809603dc03840558992133c01b8054815f1ebc2e0829a812b00d426584cf012e49a202ac19102a50146581817b158d00b628091de804f1b7436b86d304ae09440138c771bb63734661809501ea113c678823b17e608bc02582651afd009e12886dd004e09d4639402784a21b5c12b802704ea305a013c2510da61abc013827518f1009e1338027189e09dc62b825b045e30ea013c44f0c9218a419b826104e6105c04a80f500aa1e7c3ce87a30aaa0e0c41287f311262254248848f09fe1a242df8f550b16170c2e286130c2215ec39780af101220c4028812b0efa00b401383e0815f2d3413b8b5280ab03d404a8417089e033406780010096015402887a1037a02bc43041bd882e192434485bf0c2206f427f8823015f0cec05744ff892214a424741bd8b2213fc40087c7113206f23d0cb3904762b122aac6490f461fcc34485bf0c223e9a133c44f0c9209b2128c6d30dae1b7412b86af04a209dc134826b04cd09b630a91590aaa1a22133cc911932314c60e80fb19e208ec5db8e8722c509968ac87d50f420332128c6d30dae095c146822f04a1095e13e825584aa095c135825318c9095e134825584aa09d412f8c5684ab31dc12e8d9084a30944132826d04aa354a128c257188e0944632425784ae099c61c4aa78912123455345238a463c5a552caa5090a12044994aa59262123455248f98ab6116a192c32511f12d760988152967b46546384b21835e420255ec57b0a562af47f744f78dfa) (ReplayFast.packedGroup 6 0x226a6fbc32b223a0cc26c1d0a91ac31fcc88245c386b203ac2e1845c883b0e2c20e4d45835e0d646a24d4d9d9a1fca6a2d2ad2099338e72b8fc099c3075c9764cdb89920f747454bf988ba0322447c88f1b052e4e13d8d9e90bf3e0c42f4a2f874213aa100c20104060a22505ce890ce5281625c92e293f745840a18317011225d44c78df7024627260648dd08f171a7c4db468796aa0e2486480c88d0b1a14343878a936f1254386498f840207fc11f494d99c2338c35d8cda91a706bc1ac8ee291a31c543f948978ec63ba2444c1db1ec51e760a4879c900b161424a8f7486c71c6c1b18804905b0d9422980eb0a36074a415cecb06ba146c7f3481d884e10dc2b947f38d56032475d47d781be40ca38bc0df111114c637085b10dbd13e610f8b9c875b0d7496441bb875a06ec4c78eb5139106ee5048717136e1fcc5058eeb112e20743eb81bb12ce28120ddc4f9122a06ec1d68a2f13e21da487f92890a62279a3f9c9c9215606ea3ebc9c903760eb40f38a0512ce42ac50547179392268c19f83ad02d20c3c3f944f9875a06ec1a28a05145e27c494189e7139211ec27788411d6213e44db8eeb14161fdc6a644f99ac20eb21a2c1e3262d06ee1d681bb062a268a0ddc9c9141206ec4db834514160ce45c983ad03ce3c045024345940e28244e487d7145e27c448a848511a2234c1d683450e721c5c502852b106e211c4d1886b20720f4c4818079255e18a478441bb93921f5c48a83ad037613e45c941bb9cd63df40dd8a048faf27240df83ac8e2f0eb41a781e71e65184638b82f48b430d0493644f983ce1f2a1d6c3ad09f23a344e444f993923a5427c4531a0e612844fd44f9931e13e448a8a0713920eb451789f10a622d843b38a0b14121cbc2d089fb093627c450384850cca19dc1498dcc8b4312141ff80c71fe24002298c4f9122a281c4e4894d13ce01bc504863117f235144db44f99392263c1d681e90a62279c72e855b096a281c51789f10cca20b427c89fa8a6325340ae8a2f13e2281c23e894d0a620eb40f485a11416199450486310e1e20ac3eb89fb0cfa128c0708611024204fc20680bc9d2b0d041d6876911613a360f0929e8b431d9c78144f988d619dc69a43ad929a28142968a2f0b420eb44db84f913453a1e8d684bc9c5f15b42b7832e9c0312447cb4db585fa42522c5c34d0b151f2e3b587ca9a470cdc5494a2f945e4a7c4e44a2f9c5e28bc3b489c921b2268a517ca091c5e07a448a81e7145e0eb44a68e01140e26dc17f8a4113ce38f43fb876706da282c39783391f72348c07d8db48f5f0ce43d782e29cf71d9c9158ee89c5f28bc5024e01940a07844c74de98aba15b42224d7f8502047a6a7c4910a8928be4ec8a2f1392353c4db830f06a605a44d187f387a60a7c3f98eb705ea092438b8d7f22d9353e4ec8a0911a2234c75a8341131e353c48a896714161ce48558a070af6495c2468847134621ac18a83d30526199c78489770c52279c04792ae9bcb2b2467840a9816210240d980d3015136f618b82091b2936c6336928e9b2b020c11f4d9189621b826bfc1492639358618792ee9aa7118c0644d4f86821fdc7c34d4d868a3c926a5c4a9244928be51783ad9a8a27220ddc67d03760eb26a2ce6d134528be4d18a2f13b134be0588f4e954309148bb8242945f26dc4a6852d12b61fdc50487c78e22435a2e1c5191fcd13e6422883b0a5a282438882ff09f238b22e0c71105fe459a2c5c1dd152513e67a886f71e7d0a1e0b8871b060e4ba41a8875b154215c4143418b83be3bfc25c855f0b76142494e412d8b063c640f49223145e19ec25187c70a6a49442648593009e4874096837f09f2162c5e28787028e173420b897d12ca45441208d2f031606b47fa458b86fe1c0490391b289f307a492885350b061f1c096837f1e32013c911867b094613242c98af7167e1bfc8d98371068e13e41a6818a89f334bc931824086ff39fc997412d8b1607a492887c70a6a160c0278f1909f23514904837f244619ec25184c90b26170412085c31a5e04b40a84d2f80ca188c38f45c38a6a160c6a292090992164c2e685db0f0e41942e145c183d219ec92887c70a6a160c0278f1909f23514904837f094613242c98e7f1a5e17021bfc7c703d2494494681e924a21f1c2c18f1909f20c641bf8e7f2615351643f901a9a7f01d48f8458b83d249443e385831e3213e433d84a30a6a13242c991651a7e162a27cc5830a6a41ac20b878687471a0c39785810cca0ffc27c880b110a0e8a69fce7f10fe170457b8d2f967e176c37685c29a1314f40ed8165033533362c28f2a99972bdc2198862995f166415b82b31f961bcc7eb4ca98ede1b8a641c47b09dd2d2e5a589650245168693a85a098cf0d646334c69a25a101461c4c678d3e44e2632c55f0665312e62582631cf5312e6b282691895315e264910110f12e6e6a782591735311e0f18319208930fe1898834987709646c54c398012004c05e4c2384b22f8a60ece87229d303e28285070c4d30366118bb302f631b25ddd2711b792d2e1c48b4a9743363c12e8c74973f31c412e8d8a95c72e7c5718d96973f094c1348c68973b2d541454b9b9a9e094c6ae4b95972a2e6612c826319f92e56673825319c92dae8e790ed04a6359a5b4c3870712116c0644b6796ce2da4129826b1aa5))) (q (q (ReplayFast.packedGroup 6 0x173c6a9461f82ce411c30f45a1860e3ae42d047cd86820b547cf82d9054e0a9410489031ba201d410e898f05220a2430b907e8f3b14e43a4879d0f993e066cf87751d313dbe73c872b05a53d161028f449b9f0d341fd46b18d62373a7b2cbd31a3e03f461b4edf86de091a2e0c5c104222aaa64fc59b0ed61152308c2a30c21321664b8c850e46327a37cc3511dbd1a1637d86f90d0904a63f0877f02511f0e0ee834d202e1f0c7fa47fb843e09ec3fd4f6384f208fa7a3c21d1e5d17060af85c086c33df41b044c58a721312083c46b020d2aa604c8aa89e4710247b14aab85fe3dba551caa315552a960778aa4926b044480245e98bd224d278bc4391f293bae7d38e7e98d331a400441db83b63e2a537ca6f03e53a2e21f8f808d0f179434345c5a2e62382227c5c5089d006e00d8e8a958b006456244cb89963baa2aac3470aa90f8625583e0855f17841574ebb81d603248254e5d8e7a41f2705d0f5240233c26eec35705b12b2e0b285070a2e1e748258acb259906760b2819d1e8d22360ec8ddc8c43188437244f1910a13c44464ddd82ca3c8a5e1ccd91b8e134c6ee4a398406432c42747c38abe142472e417980de05e21b0c3610f8515160db92c4891f1bdc37e8f170375088634e834f0b8a1d9434e8545069e42b4110855d091d1f0e38d821b0f863e42517c64b230d205629b8a2e8f4b161c92f417d86ca1aac075817c8a8f19ac64d4107852602b406383ff020e20543d28547238d1e2e43181ba827b00a409e472197862ee2262c1910989163651c85050f1515261db84730b1a14cc0ae80c720323aec7ed87210a91230e46189dc982f403c7f0405d80ba396a352c57f182d016e02d829087bf0edc29783de83ef1a940fb4cdf8556451a603ce0b1fad184e29e8583029a184c7b24a4f980e05ec66f49799a3a1c8c68b495d92ba293a4abc95700c225e27c5c53d20693d062648f4089af285c4fb89eb14023e2c26b5049867226ea822c33913590fee89283fa9edf1c447b75041826e40e637b86fd178a281a819c68312951b1e34184790d8d40a65e58d1307b2345a60bc58113e12eb607d810117592a4607f8c16951f40a4230492f925e2a3c23f8a90a053117c282855b0b692aee2e48aba891f141c2474abb8ba619e2555caab155a2ad42338aba95532b0c0da4aa395462aa20d5c16b03552fe61c3838917f121b62fa886ca03f004c869501d86b20a42802c097200921b6787886c8013002400980b49ea7146c7a9501b807e2b0c0a883a4a02b026c866486da3461d6202cc05910d93fde2af92f49d1f15747474ff182ca07523ecc42b0fb1354e2f083890fe6354a552c48b15490ad652f82b49fd7141c95d4fe38b0a38ea7eec95500de27b27ebc197031a1472324ce7f0c9239e27eac73f23ea483c37982d5212d3f267d581d49f831fdc18983a49f6f0ca437982ba9eaf3d5c1234fa5936e141451c406381da3e940314fa7a0760fa44314fa580be03b26a9c3871aa50ebe1e583ae819b0f640664f9d8406395c920413d82f604f2019c5f3006601341eb91c922a53e5e00083949f2b045c05d4aa78da240a2066c02b0bda0334891915e926324c449cc483154d24d6358915c926324c42408934926324e424389309f0317fc80f4f4d815a27d2558c91913d201bc4a848c391862782554cf81155211f4558493788fa24da41fd1cd01c21a7c41f855b0a0a3d327c9c993132a18c44c54f8b94261a0c5004c09981215ca7c3c9df0dfa1a6a7c2d1eb060e12423dfc3ff0f7d3dee59f84310cf539f683892a5213529d62e68e7c9063196439f4819a26e111c221856711591efe2c888310f7e206453a4f6595ee14d42c192789e3f05448d38f1e9ec7101c737928b1c5d3d7601a8fd501693d5e01a90269e9f199c3358ab49e830f745054f3f863206fa79cc3491fd53cd62e692d0949b14e47c190150cd1074e0c88a4c828b052c0a2419d833a074a799c7691dd13c2e3b48f0a950b1cbc54243a388d60e8a471c71d11c53c9e02084429e4b043c08c828d045e1b82185c1af06153c6e0a49214877702ec2c383ba9e2f161c2744f158322091a58ccec91cfd1b2623886310d9128fe8c18b1925310e660ed853d0731219e84784a721224be21ccc58524b61db41cc46c98d061b2443388171d6228fa789c35323b53c1618492449e072da47ce4c6781d6319a77fc10f20c11a1e1c386869df7079c8e242e58e760b92467c10d119d099e2fe826682831b3c0a049d9858a4762103c1e9040d1a6e0dd89d8829714e40a5440b893a102a34ac6950d1e1a6c06485e6931f263c9574eed8a663e520bcc52f02f1219629988649dd715649494ee1931e47fa769c3172071240e1c8890291e7122c47944bf895e12fa03dc38500f525ce28a89729023119c4084ebf84064ac275dc4731e353a860f48f409d2b437c95580f725fd3a363cd83f891db395c476924a889f06c43bb8dd1043a0a42136c44f04d93a2e0d9840916652f0e0798bc2853705a414d4e6b9f064c2a6a2cfab1a89397606e8201223d226e0a7889a828b12a40a292b49283165438e8940828b1024894839b0952051493e4b5987fe3972343c5cf0bc21a1a550c69d261d1fee76887608b8f4ab4550863f16b108862e387fa82e705cc11082f6999b41b43bb8ccc9cbb119c7e4414b8296) (ReplayFast.packedGroup 6 0x49dc3f7429da636094c14e42f586de0a1e143826304e23462143cce704d633ba0a2c2751bbd04166158263184d007e17a90b505ea04140a281bb0af60a1c188834b060e007c71589cf10861bf475188c11286273449b866713861d0c39683cc86972664188c2f506960e440a28eb90e0e22a47be867d037604144d386671c5626a4423886b12622674046871b1ac219047c442f5820a05140dd82f5193e273c37e85210af638ac4208843108a3ac4751883b13a21cbc3878fef11d61d0c392867d138a197c3148d9085eb04140a282f51cda26ac39781bb02da14842bd8e2b1352210442188450e1e3ac4751883b08b21c943a188eb0cfa18a432f8d91133d0bd60a281bb0b361dac867857b02da392455a4287a62a04120e9c6cf021727241474105821604140e98f910eca0a1a0e9c10b020a0bd40a2836303750416082831102160c1c1a4861103a504164cc810b248e05140dd85210af6431c1aa80c11c56210c422884d1d4620ec3d4890713561cbc0b6884b0e8609d413589a9127e04140bd9094862305140dd8363021605140dd90c71c56211c43589071356269c3638fd11341042e0a281bb0b360c44183810b03da15341ba91bf06c50dd62cd810b03da0c442a683070aa9042e18881450376042c75c90b506c7273c48586fd1c56211c43588431d4639342bd884b205a00c44e688bd0cce12341498743109246f44bb87310e6618ac3179084821705a41888145037615ec7158843109a3a8c3d483630dfa3ebc09b8e6d0c7a242c4e8810b13850d8e73689ce862305140dd857b0b360dd47c8831103da38ac4218ea313561cbc383816d1a3a09ac3a1431186ea3e440a281bb0af638ac421884d02da3a8c3d4884b026e0c4448389ab13522674085c72f0e1e12243a187e9021505b637e89a8828b05141838363069205b42d08611841608240b88611256e1a1c10d888316aa2e7414882a101ce28e21b1c14502da39b41b18d93139e16840ff820b041224e419b83070436220c7cf8291054227222d0c14502da364c73689cf060e24e419b81d3a15e074c1b8436382da051473683070b36364c4e7855502d214e43a48e7706c608b419a82f1066e411a2aac59b20c627421b1c16d028a39b4183857b02d214e47c7814d139e067c16c852b24ae1bdc4208843108a3ac4751883b13a21cbc3878fef0e861c9433e865f0c5233c45b388a30dc105160a2899885f3406c05d4145867e0c3417c814515d20d8a17cc33f215e0c340b682f90e8d0d8e7c18a370aba307a17cc33f03a70d8c6f2414582da0c3419f81690a724bcc3a381451f0646bc275885f03a505163a3833f061a05a4979816d215e0c340b488e30a72460495b855519e202ec0a282f88aab14e436d86cf0dae1f8c5b482471b62023c0c8907709d50d8e36b9092828b4c340a242f982960be41b0ccf117ee2d9a17cd30d0a7205a495b84c91b621f8c38e8941154a0be4032843f15b105160a287e309c90bd6605836282db05b4183859b0b421f2c1a5871b0e6a4adc86d85550cee0bd410587f306c115562c3855505ea4cbc1cd8335110515562cb8f4107ba15c45178672866b0b1458c42f596ce33c404d824f24821a8c917416d861a374419a8c9f02da142427f416d869612448c383711c021c6c17a85870cee37947c1871b069613fc2aa888302da173473890f909d50bd651b82f50282379219acdd10b362ba43a3833f061a4adc19a83730ed612446f28f83146e307e79089d909d6217c78f4b0f8bf639a251bcf83161d0cd633b8587265229d481087e307ba45148a185e71cae06c4328833486eb0dd46e8859b03da0c341a5837086f34b6c51b43759ba20de42cd876b03da0dd21bcc59b0ed637440f68999067e0c341bc4b018cce0a4c4bb4ab5934e26ac3338fb089e315ec39784f10e852abe4de89b1136614ac88891a8953f134454f8aae955b250c19689ac926741b449946638cc624f217ad143228a05b417a4aa58b0e19a24e4c0e1139124ee3fe89d092733c044e847358e6a3fe249bc48724ae211441d8faf0dfa3ddc7e3459d935a16744e149339306269458089aa9263121c85347218e4224c4499893712751c8649c8aa5155a11fc55a40fda4721c8407b80fd183d41e61a18370833b07640ce50738ed21152838c9ad05fe273a5e3c9ad139e0bfc5e34bab927e265c17f89a8972f1da486c4b0797562e5c2698b06a0db265c19c8982a0d701f48e945c1a07a225441d87b50fce1702831c1ed139e4bf41b8504b937e285c4aa852b2095416616c813105a5414e422883b135a273c4a1852b0e2241e2825c7c724ad0d8e1b192971ef9411e4e88f01139506761a6819ca06b1ce43bb83308343141428c81a0a0331da414c5017862a42944a14c138a5a14cc5074c0393a2273c4e589ad12ce261a5e3c9cf16da274255fcc131806134c5e34aaf955e2afc8298ab8a00b1c3c39786fd05e643527fac953065a26f2489c475091a244a605c7391d520dbc6054fe1937a0cb45074fdb854e2d52798c39105220a3c10f821d0492092c79882a7054a3edc2f387010f993f5e1c887391aa6085448147918a5a05743c88c9296330b0c58c84ea9f4f1bfc8544d53819203846a947cb8b361f2a7cfc307256e2d5415188829f231d947004f8b8c961ab21bac34706e937467c78c9e9aa7)) (q (ReplayFast.packedGroup 6 0x1dde0088b328e4f00446f546a1802234ca342c0111d391a0e0088ee08cc700448d146538022214a2f3c0110ca5088e00882228bc3004479e454780221dda068c01101a113f6008908e88a300443504073802201ca200c0111e5d0ee60088eaa852b004478741a980223b4209dc0111cad04e6008884e8253004472c406d8022179a011c011004500a609689a4800f001c014834d03ba06fc00f919906e100a62c58007837e0bcc003801f0cc5001e179812d037e007c499829705e6001c01482ff02be15ec387858f01de495c8528093108221140dd87e510761ed42c389591ea20604201898b1f2604a427e8eed07b612c43ed829516ed00a600f8984800f0a5c2bd82f30e5e007c295870f0b1e0cb40ae9257116a22e44208843108a3ac441d8fef0cfa410c4da80290376130c37e8faf1c9e20247888725027604e42f6839508a20ee43ff81a9000d00a6179832d003e495c4208eb11fde19f482189b5108a20ec45c88b502ba15ec295870f09a201b43938edb0f221a04342802913621ec42008f1080db0044179812d1bde007c92b88411d623fbc196867d208626d43418547208a02a445b833705fa28644d8806d01823cc47a3829085e704b41798a1083070c4c0c142f3935606fc00f831320950a5e4fc8297025a27ca14bc2f309ae0a5c0ee898c852f135c4c68297067606ea26bc01f065a26ca19dc0110f850a5e14b8e2a85e706fc4a441e38e5e1c3c37e82f31de104b609687f703d20dc419b837b0ed204b40dd81bf2382078c19d84d712a6199c1a244d7866e0d045e343458afe48c219dca1312a226ec17f8b6c83c70d044e8418386e20cdc1bd81bf0ed2253c5078a1118263ea444a81e313220d244dc815f0305078e0df894f06e20cdc0ae8183238226e20c1c7e70f6a20ec17f8182837f078c6238319026e0cec1a28b2b037e26947408a9303760cdc26b41bf863206fc4cc801f03c60c6419d8b2b188e04dc7408a9313f606ec19b8465096e12c42f044d7941e1ff4508433b8632078c79f8371066e311c09b8089069e1f2c75090dd025a0cec0dd893b09ad1f2e18c81e324211ee62e8926e8f5b004481a475f8bf200823a3c74704c609c46ea47479aea09ac6af473584a62f5238bc25f1b1d19c66ea827518e9179612f8d8a8bc315dc2908a9f0e5e43ac5574159937a283c5428a1713d6280438981588bbb35e41358d648b9f09f409140a38a3214247b8405f80221454287805f0eee028c011459f8bfa443a2cec7751c7d151e50a8a0d1326007c82445138a1a144c3f7449d8d8633b224bcb751ed22c0a249c5870fc613b215cc2b91811106620c8c4d04ea35ea20cc27104de327208ec27902390e2633389ba870f27445568986870b3d3448c419d9b1e09a463140c99f363aea05cc20303fe43d2010c55d226d007600882032195005e0ec8eb5139e005c18c80110a7e3ad445f819c802f004400e81bb111a005c4578dce803b3ad400f8577003a1bf42ce401d8022005c46b8dce802f3ad44ba89988023232400880b90bba173c33c8a4711aa005c1c2930b19e1004605c80170022007401080b5025a235205cc01f11ba14ac2ee85cf117602e40108679119a032446c8481106e210c4598313070e229c17f8b64870f237400b8419029a1eb4623889c819315ec46e852b01921cd4232849d094a167c465889d108618343d68419114d008600b80c9070a0e242ee85cf004102e600b80c9070a00441c485dd070e00742e78a47016a4c342c387170fda229c4558673065a29cc46f40218b0e125a00bc5e1002e173c2ee85470ce1005e24988ff0bc2005c05c921e802f124c47f85cf01921ee4465849311fe178446680110042007400b932311ba236491f916c8bc31fa42494547892617742e7867311fd02e62e785dd0ce2124c064801107120074598849b1c822da414080b904a9124e46488d50a8e124c33388d88927124c2ee85cf0a8e19cc2f285e11aa61daa2f0c5dd003a17843e583ed25160dda249c5dd0b9e151c3398011003a1d1c05a857b01920e14223849311ba236444e8b0111951d1e2a3801d002202e42ee85cf0ce61d7a2f0cc9d04d2377a2a3ca8301920e248b587470a8e00442ee801d0b9e02e433c85e103763f3c46645e1870a23f447d882d1149151e2f085cf0e0600442ee801d113e23dc47a8747017219e447880ad0a8d1cd639a80c8905b02b459647e98192128439a47cb8232043c5fc47a987aa2ffa3c4c2711acd1d7e44e88d9240a233224bcfd3088a125c33943ed87da365c12f8dde8e8f032424b87358d3e2da2399c4071d12110a113c22716810a5e3878841108a3ac441d875f05fa4352108c7672205060e14b8aab1ea204dc10886290f12060a398c37b15820dda38ec1e513f51b1e851876e82fb4a1441685b102f91ac67fe92f88d0f013c3e3462f84923512294c8951a463ea2036c3b708de14a40ae806d09dd0f361e6845887db094c1358dac87cf0f9c1f6851c8c5718ac6bd825f1aad18ae12c82711b59184623c8473151916869328de11c321b0c709455595b20ba4535831d17c115362a68dcb1baa1acc6eb454d8a9a1af435b8dda8a9b1ac46e6445996361aec3608e14879b1ae43618e0e86eb0dd407980fb19010dd6664810118310d8e1298c2109a6317a1a5c26904ba33542698d8a8623) (q (ReplayFast.packedGroup 6 0xbf44ef89e1131225142e08821135d286e250869f034227fc3b48fbf121a02ec4f4c93b0ef626344f48bbe9433397c18d8246942b098c5de4a138206098c659497581f203dc1e1c3c31b9924ee49d89748e1b0dd46ac826f18d91bd637a826b04e22f5a37acbf304c62f7a1e1c2711ab90686250869f034203ac13c80e101d2028410186f50ca248041e1870d0b0a44ec2028fa50cde1c9c3b485471b7a07aa503c2631ad924561318bd8900b098c6b5470d8786028407081a10dea4804075827901d220143868b9703d51c3605d81058e1a09a4082480581421bd490083d31b7a00721e1c0e103421bd4328869f01d603a405083c30cde17f42ff85f50176312c59f90c30ed2292a386c10504de339a37accf106c202ec0208fe2878720143b483c3017619e467843c3849e1284101870d0b0a44ec2028517078607ac39388a700da0c9c2a386f502961c1a402c4a11f4a19e437147918dfe4b2a0d0c4a10d3e02840d092010dc61da44e046a182660b520d0c4a10d3e24dc07080e90142092c35087910cf203a407086a10496128434f893704fa080c37186e10ed208ec402855b0abe3c842d4869708b601b41dc82a704722d940d0895c900b1a7c25086e104761b8c3b480a101d203843508791049624dc13e8203140e15b471789d9122a007410a8804922b010c023892106c6404c48a89f1015a282423fc47f15112826648826b18e5281e07580e101d21a7c250845b0e4e141428c8547047216d4021819f03d524de3008936900b083c7b989368f23080c3868585100a101428583c30c021114453804710bd1a86101803f20a2151c2c286a10f2239e43e149ff88c2117c28290be93f700ac36f49f58a8e0cca4f7c639218125c64f48971000527ae5be8b7f0ae527a64b88bac8053185c01440918502048202ec05d182e024202ec05700b9279e67f82dd1a0126c614a923d0eb9264e379873e931f06440fa498d81f603d45d9493b81f224ea4bacc1b02062a42436c6cd0dae21b2440c435110125ce267802281e7345461780f31955259614a910492b3120423a89ee8437086c146494f9d1217fc33c45438a8611e498c4949896e489a4a0d20104ee002c7b98240927725c460d80f118e51f5e32b824e8e2f1c5c6df82531b391c5e135871688b3093c0d788a481a302a406884590cfa1f5c461445981520f3c22c931101a2276c49d848708ea274c77289d69277116498880d113b6278455e89de92732bcc1348b8881a307fc0684931888e111430084070ce511660ff845901a307741a688b301a22cd22a6d07112851166054876c839b20b40e643cd8a9a0f3435f8458815302a40ee80dd03fe24c2054c9c10962037449c81ff035e0d6405488a4926312c409080b1126124e601f8039023d24de2fd86e0926306ac5a549198c4e01b2481c4b111bb3e0c22148d78ede2b8a404c56d0aba00fc02384448dbf17b41ea860b1eb1184e33186de8a531b5414644d5824245fc08f43df9d3e40b21e7c9a713ba06042cd876b21b227320c0ca0d142a06040db88dd12a2284c4d381e10a5220ec1e789bb25ca27321e7c70f03c2235c17f8e2d21aa273481c8a070686053c1fd4181942a1cbc4c989a7120626ec3898ead02c2224c44a8e4d1d461ed41e7895114263fa48208180879f284c0f383151eaa20ec2c783df0376130c2bf86fd11d6149440484d513ea1c941e78f2d13d10f7e29e85830c260534412867b1e5a494c273806908ca27a44ff838b07bd240e4d38e6d13990cfe19f8eb68f930cec3e448ff98de2d741358675190d23f62b585650ae2026445688fb830e066247bc4fb051523d61a987e906a64792478c4eb0b1523b600480b50a8e026c19848df83b225d445948dd93ba264c75a89cc91b3386c01148d5940e282431889e6919b030c12982591675232e3a384391889232656184ab0bc5230616482cb09d51eae134826b192904f613482751a3236cc5f98cd906da36fc3d5813c917b30ac1358c32917322e4635825318b122e6134825d1b091eee3dd88b7916e09a41298bb08f771eec134825d11711eee606825318b605ec61047ab85b61eec3d548bb9772323462a8251192d22e66c3817b19a922de5d9825d17c522d60dd8a0f137a285c85d89948e2f097c6c4462f8c5e1c5c6ea462f84a609ac6d5458b83760d8e1b1826904d6322c64d84d318490d2e1a58b4c86c72f0c13a8b3c86970d2c1b18b3c81a302cc06842b382660c9c8ab82b285e7286c5308339147500a632b806c800f001c0144183862604b40c191268053162c1798029025a264409681bf129e0c4c4e585c11caa26e22e0c3390b81162e2c580288023004431740e580220392459c0111b9d1f3600887cc8f3b00443ce48ab802228e23fdc0110ff522a60088aca8443004411043fb80220fea436c01110d901ae008806a914f00447ce48a580223f2244fc01119c5006e008801a889f004422748678022219a2e3c0110b8d227600888ec90bf0044666485d80224b32429c0111a5d213e0088db0909b0044826430b80220c2a3aec0110eb92126008896481ab004406a40498022012241bc011131d20b60088faa8ffb004475f47ed802225ca3f4c01112051f9e008885c8fcb004478247db802249f23e5c0111c6d18de00886368f87004477747b1802228ca3c8c0111801) (ReplayFast.packedGroup 6 0x1e3c2c281c5001e1e3c48e41c59e3227820b7c6cf0dae213c808851911c503160b780c4835b059c3ce416f801e16141038efb12010316007894521ba2432007c00f018a0e0492d85091dae270201dc0410169003e007803b018a0e0407784ad138206bc1ac81d51c6a0804284816f105a3ba43f4831b0e760a3c3678b5506c2181c01040f598462f5a012c93b116d003e01d80c50f1e0e041cc8585095a27041aa83591fce1424774800f13d23ff401c803710e219bc367901d046203d4513895c801f12b43c780c507020e6401d81ad004a003c07784131eba00fc02081c50562284c6608cbf19620f5c2f981f6856328545df41c5818a1e3c1c0839901de06b47ae803b13820d647f385091dd206bc72e85850b260ac40e286f4856303141c084ad007627041ac8fe70a123ba40d78e5d0b0a164c4ba81c58cde1b3c216901d043e1dda0d6c03b018a1614256853b1c7a190c0d6800b001e00341cf84f5038a4be41f8856f085a00e428c92911c1506b63218e3d0a7600ec062878f07020e642568593056219b436792a705f610240d68f7906360a3c1468e4b06b210fc1fa83f1045a08c42858b570fde25748fa899305a50c6e12489c085f720b495e89c08563190c01d80c5070203bc256853106c21a6434981ff056219fc13f8458856316142c9840908860e7400d89c0838b002c0e242238186094c12f8b80838b003c00686b0807703bc062803b20c207140e181c705f61e3c1c083990172088c1b090f504f20284140920101ce217415886d704820c6c7cd8155059a163218dc2a505560c6a158c0b90b0a12b471e86e5209e18e471782b1109d088e2e380c5038a070c0e382fb0f1e0e041cc84ad0d36130c4cd8f87128a277c4f082230a4e15fc4d7815f20463eec034806f076a419c4e9403b818a070c0e38381095a00ec27c80c50386071c01d83fd001e03bc005867f0cda19bc1c085850b2643d42168777138119fe12a90cd16cd171e0628381138113e640484cb866227021fec00f077317542e484f88077132c06281c3038e002c13c800f038a0bec2c2859307720e7c73c803b075233c4705866d08520ff21dcc4cb077203140e181c704f2071417d8585095a1114223856d080e39bc717866f054e1c0c33f8e910b8d19fe06281c50386071c17d84cb095a111c33783b90b0a11147378e2f054e1c0c1c082bd0b1b3e1c62544cb877203140e181c701de002c13c800f0b0a12b42c988cf219a01042c684cb088600843998e6f1c5e0a9c2e3458d8cde19b42168be107fb3dfc3bb43b9818a070c0e380ef001609e4140800f038a0bec3c7838107321614256859307fa233c8668041143208fc31c863f06360ee4127920109961cca1fec78f018a0e041cc8155001e002c2c284ad0b260ff42d986e50dc6140431c863f2402229c1dc8e93063625743838cdd13450ff63c780c507020e642c284ad07fa011c01c844510a2091473781a706350ff606283810e0e292c62542fb8f1e03141c083990b0a12b429a886305f6226c88083a710e221fc4288a1885f713243c780c507020e6407785850b26418417d83fd21ea4c2c749825487fb13242c985731cde039c3f4832f042a337a17dc0ef20c212b429a878f018a0e041cc85850ada3a3c222866f0cda0e6c05c900d07fa09e4050824f0652039c42e88a71f360bec200831b0cfd0ff687a8a37066a0cac4e0438183c24382062c3fd018a03bc1c084ad03423dac20286970b0a16347ba844521ea39e452687910172213a2c6c405095a3dac0d0858d1f7e14f4774858520c2233c020803f08862e6c36b8d5107b60f54348c91517d9163629e8ee9095a101434b85850d221b3c71d844916ce3a6c3038e79149a1e4403643fd87fa03147b585850b1a3bec4a3458d818a3dac4e943fd818a03bc0bb83818b1a1da434f81eb22750176202858500b9031e34c813a818b03141c08988818b161425687691df63c2c39b886320e6031c5b080c4818f262c4ca893d130a01bc81140c58b0a3bec83984ad0e6e3c2c3c780c5018e273c1fe872f1f7226b21fec9bf12aa3f748114381818a031c3c789e10e5e3ee439489c0818b03144eb9073136903163c78a031402161435780c512963bec4eb40c586723ea444c87c5112a1ed441d87130e5e05842c882ff1fd23ee47a883fd1e0e1bec0628380912f18a403f483384aa484c87a478f9cf61e3c44b8507095a1d8c2c28ec109892086033802290370b0c909478f8b0a3c6483789c08f17161478c89de8e6f1da43c546218c3a18822e0c3291061163e37e892489ef29e453e8a21125a29dc2a4896c88ff11fc59d826b168511fe131827117010dd623f89f0837330d469c81011a3903d61ba8c6d197a03d46db40f381e606e460a8101194d06e607d928681ef1cdc68a8cab01ee2f32001c93b000625c40dc44c58b66206c2dc43fd82ba14cc9758f5a837326345df41a18b82128434f81a113fe1da4547845f07fa156c23083b50a0a3efc6f9878f13aa277c4f089d3104226240dc869b098a251444389c1246e26ba0dcc52f0e1e1cbc2c78581098613dc4138eb1106620bc0dc8fa89043128434f89ff0ed2319c4e045c189421a7c0d089ff0ed22a3c22f856d0ab611842828fbf0f1e286c08f81e503be3bdc2c985c113aa277c4f085810cd6315c802869a8b83)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x233453580650cfe43d4190880916ce209c0e988cd14d6205443888ad1c4a23ea438c3710ea20d04907432190122d9c87a8827102a074c4668a6b10fe0dc443888ad0ae21d4443b920f06420b4c340487f83a6219c0f64877902a282a438c2d90d01219e4048b6721ea209c40a81d3119a29ac33b902110ba35443228d4914da009c04c8ea506da0024076828e90bb43d440a8677087220dc21f8b9b20421bec3b388cd14d618a436186b7048e3d5c29d8877030e026432a82599aaa09646b1483783ce493a404c31310110c4687a81bb06ae0c42413c82706de1a04189882796ce074c87a80bb0cda110436b87650ed22334535802505b20b4c456899306420dc40f6882383223b7a410c2d900490c465cc8cce83a720840e9804f05b1074e41088cd21ea29ac5b381d306d60b4c41187650dae0c4479a834114be0bbc1204311816219b44138310904720840e9836b05a643d44668a6b16ce19dc411882786420c7c3f7482383a60dac5b3836d10421e3c53a91fb14bd074e4108a9321ea00f44108b6706de0e7c82c81d310450c464c98310904743d40df803d06de1e8408a8b670cee4084272864512f920865b3878f0d020db40128a750ed612444cc85c71bed20562208676901712443b5480986de1a023e2c6b713f51efe680825d18591c36386891308f227f23c8c4cf025e3a4a3c7c7670259175e71885d710591e2e58f8afd09a62cba39bc48b08f22792074c3c501d21172394c72908e2121c52d472994aa11d4529470d9226245a37dc59b0ece060237cd2410ae51bc6287850b099e208236fc5050a12019a33fc0bb016a110404c8a0a8cd312cc334867f0d6302ec0f490fb025919fe3b3812d017519a633b8cf089671da4259837b096640643fb45c19e6a3c322dbcc4904c631e2259c1e9001e02ec25987691c5214c63fb83131cd512ce0f4800f01761da42598ae2898f316c1298c6c89671da41b984c7032e079c0f4827f0a6212cc80f82770db20912298c651001e1b942fa86788a43094c63a44c78ed20dcc0f4800f01760954263827f0a61131e00781e103d202ec12a81a1145633c43b4837303ce164c77585fb26161a6c13f90a1069e1b8c2d384c72516029452c83630e0647d477a44c799e24c2c12a80b90b26093432c91e906c629440219277098e008a108d0210c890636108812c804f3cb433b40259336009c01287690b7d009e0138025001e266c2e080ef03ce0da405d818d19e243d432886fa831b17040778025001e266c05d802706d2079c7358155031a3dcc0058039032e0bce3dd893e832f1944945418d83ce39ac0aa81bb1f0603bc00780bb04aa0d8c3028eb3001647b49454027933600943b48a42804b009c4cc818d004a43d40cb914106561b7c2db86b10b8203bc45781ed158602ec559866f0cda10fc4d8867e804b063436f8999004e1ac44cd85c11f063dcc41a804f001a00e4012836d0be50096195914106e6208c15b86d70db615bc2b886f11e6a09149248024831b1b7c4cc80270b6e1ac44cd8b6704aa3e0c4bf804f21a214841b691410cd21c5c0c682f28dbf009c340c29d0d0209a4131825319ca20d4614468199fa097412c8c2b106a339a33fc18d134919a64cd804f0dbe0dc20c6c669031917ce2f98b6a8a4317cc013c99b009e009a032c035007a0662013c5c101de019480a899b1a9e01947c180270b6e1ac44cc8341134a063429c8a4d0b0e3c848418e8511e243e42e68e2080cb009c2db899b0b8203bc0328cf1032e0dcc3b289a506c202ec0a5818c832f065c4cd4065933601940cbc34113310196013899b06e20dcc36b86db00c90636358899b037615ec290867e80cb17040778195048e087c13c818d032e023c56e85c1115e2b64622870d0df2213c7d984cd00ca1bac34046f99e6a1f8c340cc4b0e4626a2013c5b70b8203bc01386f90d011bee13b928b047e0904321901e8df3009c4cd804f0dbe0a1c5168370804f170407790151336013c2db85c101de07b47c180ef06f60dc4013827d06823a544a08039233e3acc1078019203e054440a858a8dbf16dc8b785c08d0307b40824145828a31f22dbc68113364a6c4d2899b0eca26ac2db893f1d6a2662340c99b03b2013c37c89ab134a24fc2dbc6b1132e1c4c0af852d133617044d4860d05fe42944ad899d0376210c7218681101a26842db899e8d63266c839899b0b8f007c4d245c19336241c2e38d4f0b8207740df89a5003e24fc2bd852d0cff260c4d58963132d17ce1f6883515c5171e48385c1037e16fc3b28999135226944d5801f233241e449945c1837e04b40f487691c02466459545a396d6425c571458d8af2168a291c6b70dbd0046101801089f30d6c7eb43b98bb20ee227ac0d920b512b62bf900488b31bcc2e04029840600a2204c3171e350ff601f8934873f3d14457439da10e22ba1ccc2050dde01b21c0c215106d0d5623687be863714ec43342fb899e2b12158c38d1016209c9788522818b128407580c4840f18641df41f78aba31920e2c5d103fe177c33c8b66818b1a7c4ff400f801e07dc48d81f7038a031400784ad0e5e2434799873707021bf4482890b1fd2241c757890883ef03140fb81c50f16161478c872f040e26bc7f48f870a6a221a103c5851e322cda0fbc5851e3207dc97d898883ef161478c89c0838b) (ReplayFast.packedGroup 6 0x9b402d81bf21ea20cc300820f009e00e417940d581aa09b402d81511e6a19dc87a86010cf2193433f81e9037e2264571836d0dae43d4134832117420a6c450854c8cff21c433f47bb84d22e7a33fd0f50966131c00f8ae306de228451a44c793e602b448b432184d209746c341518cee016c13681510dae2b8a067c723019e216c181415184da016c290832101aa054402784c70cee2b8c33f836d004a0a6e00f87e5141e1c8c5a690f110aa0bc484c822d05361eea190c26d00b60354438832091732e7c1298c5e90e30db4571432180b609b44388151009e131c33b837306421b5c79a86790c9a228446d88b905b626b246dc5211142131c4ec8b4d0e46273a290c52118c51eee3dd896e91430cac8a08df713b20b0c7cc81bb20760d2a44cc36f15c50c861908c6e910f177c33c48718c02054602d826d21e9016e136865100b6054433c405b8ca2016c2fe867880b709b406a908310e2016c0ee81e10cee1b5c36d86b91236283c4fb8483114121c606a805b03ba194413686790c0217d42fe86b925a9016e02d8669096619d2404c8091041016e841805a904f2d1c5a4857280b70354136882704da19dc02d865110e238a243fcae104c62b5a438c0d503da1b5c33c85fd1e2a2082413c36f1c51016e32880d504da19e430085f50bfa016c35ccc4b188a1c8c714836f0c8b191413782691ab11916636826318790de61bc82690b6e1adc1378d628b6f09bc6ae43798b6e1ae435b8c7280b70354136867700b605463008e2880b717f430085cd037e0dbc36d882106f60de40a8805b14be007c50743798bea180401b8379023d016e30085fd06de0dec1b686db0d9e09242fa86010406008c1bc805b0f610dee82c802486f3044c12340d581aa194433c860104da041219fc36b24350c361318c4081ab013c06a4297852e278c2448910852f120c23d890e81ab19dc1bd86db1656191430086790c9e035413692d30d0204944a48183067e27148e688e481ab09b41bc826d1e6a0c3433b8601104e0dc41a180250b7e1b6c33f91c303fe2aec09d92d3129204940908183052e01d44fa82a501aa239419fc33f1a29209e1368f35061a00e433b826d06f61b6c09292d2861b18043c2830d104e0b2c382430d8c021e1400682bd061a0ada413c1f70d411e16189820e8d4343d449080470086191e1a581ba8bc3151c04f85e10d4206d2322c37904db19dc13688cf1642191436785d9017609b408a8b53006a2c8432288b300c9191613680bb022a2c841bd8c3f16d509b605d80ab009e191477b803f1f7a19dc35790e50c8e192c3c2837b26021b94117882704a6247c6f08d8104da331a413cd7d197636a41368dae8f0b191433b90e50c9602ec01f80bd1f7a3bdc36d880b0f09208e8198954902b142c43b480b86da0a3a322c67716a6013c55d8f35101602ec3228f3900ca2daa405c6511f1a01b401e85fd1041191605d804f0bc629ac4668b6b00ca1b6c0ee878506e2048c6028343039620848ab8644901300941838ebc8cff1da433b40f581ea098c33f47e3968e098c5c4473585ae009233fc73517ad1766116828c89b73dcc46e433f84d2094c6148f171a090c86134825318b901965b390f500ca096436b84db0642176455d9069088210fc26f833f016219fc20082cd04830894120467f84b2136c5b38065064243d455d8441087e1b5c0a0862389ce15d62828507227d137e0a692de867f136c190825916ce43d403290690dae1d944668a6b09be0cfc0048ac302ea13c618982411eae14dc31144dfa1ea2aec2ea85d3119a29ac39f8aa90fdd136e5b382590eca1da403285fd119a43d453587070e06170437686ef08821fbc26b88ad14520dac1958aa889af104c0df8007141e007c4ca8ff5142d0c865b382590eca019446690f514d60c8432286ff0cfe135c209884f000e236a26bcb6714d643d4466806504b21da419086450cfe1d942fe81410dee197c33c8e890aea135c26d8a1123c2283a26dc33723c6288c1478307021e470226bcb6700ca09643b4876514d643d446683210c8a19fc2fe8679052e178c74484df09b613842ba86f70cbe007c26b852b09e21cbc8f08743066e222c8f1883b1b6a455a278cb6704b21b6c5cd846908f61b5c3b289ed15fe280a26bc65f09ae13c450b44d7866e478c4e74297837e0a5c26b467f81761bfc74d884e8c8b17f43f190650fde3cd2190cb6704b21da403288cd21ea29ac2af8571064222b4322843f25be19fc0f686808cff17f43368399009e0b42322c0bb21e90c861908b6704b243d404c86d7017a00d44be44d7956e2ae451884d712f50c8612c876516ce01940a090f50826001c46d884f0dfe1a041b692c684b32d9c03285fd119a43d453587b90cee408443b8259064238cc02492a8864343d45b380650cee10e45cd8a6b119a17f443b8099087e3f0c3268815028235440e983cf23de4aa41a787610a0e139c93b82c70655096687a8b6700ca19dc21f8fc30c9a408440a8141119a29ac456825925522bdc89484e70ed638cc283876106d63d5a12cd0f50cee10fc40a92df2551074e36186b704b1019646690f514d62d9c0e98827102a2024433832100ca191433f80b50bea3894405882305b1191687a80bb087210fc01a803d207e3b7c58686450c3a3652032c32110122d9c87a882703a6)) (q (ReplayFast.packedGroup 6 0x79408a835705a20bf420b838b0082415c746869b0c52277c2bf8fa0882f0f0c221840993ba275423589d687ef33c41b08f27017500de01b8f6722e216c42d785a906b60e442e691050d461a7478e8739042a082c1fb8361078633c40059101017600d418d8ed30dea2ac439b890c87ef082c01b8f6722e216bc2d4835b0722173488286a30d3a1ce410a867714da05041ee83f721ea3114124831b11aa312c37e89de87ef0e4439c88ed006a10241218b9303d500de88280370c0a17f42fb8cf116ce04548974037a2e207947b385b10b5e16a41ad8391220a1a7439c821504160fdc08a803709ea2d9c20ac8530ced00de1058739042a09ec1c18243082e17e401b869b13ba199c5e18f8707fb098c2ee43f7a1ea33c413d824910920e0a01bc153007a00dc1068d7f21e90f0e1e1826b04c635ca1f5c5b718e50eee3088a9709162a1a0b9c71305fe1bf425688e9082a05ca1b4c7bb11710c867c389d513c2277c35291ca85370394781427f85a20092139ca03123a11b44fc42658406092c4b2412b825624b2130c00f0175096e3288a6284af1ce4194876f0c5509367fd88208447116454a41e984de2bca0c6c2d3004905ce387826482572a2c24490b080d746d4298812b00d61ac4678412ba36a05cc0fe818d236a05cc09581db00d60d820c6c1e9031907f601e8ccb0fed076e01f878482e701ac8da853119e104ae095806b02e612bc80a83ec82e704ac25785cb00d646d42cb8b670afa2d7c1bb87390b5a0eec3fb412b8b0a01ac8da93030b721404283836923721d6c2b880211d1e181c8ee8b6680d746d402d9075001e16140958a7521f607a41b4806b1f0a17fc300924d227a05cc981850723721d6c2b6844515860aec1ab82d682e7016c21c8e288257016c00791b50bfa01ac14c92a880d70da43dc877900d5025643f826904de2cea02ac6570c962d9a029c079004500c60298237047208ac12d8051006213241d9850b0a1a05cc0ed90c5044607f2029c12b099200c481d860703fe1334285850d02e6014c0ed90c5109e2d6c313405380623e0c02a8173012a143c31e8047099240ec30381ff099a133c28080510866026c011906b00fa014c321802917461d045c08b05159a09cc0bd895080ab1434018812b008e132481d81ff0ace1334267850b0ab205cc02a824507d601f4011809b0892431442782238c4e1b3c49c405580623e0c16190f103b62e8c3a08055170104ae26480312076142c280822f045a096c1fc843100a1014e01882231f06076c162812b00a62e02111c4c9099a37020edc031106205ce26480c304460ecc2a6409596de1324135809507662e42095c26b00a902561348ae680ab00c402384c92076181c0ff84cd099e14342808b91171a088c04a8aef0866026c011817320d6190c117802916a209cc13040538062197c02384c92076181c0ff84cd099e14342808223012a2b84219809b16f2008c0b9906b0c8608bc0148b4f0e162e12028c09515de09ac57040318a1a140412b803105920b3c02a850b07e20fdc028854d01860b0c021827f099e082c8f9808d045a007402980950ffe07f204ac26904ea2e0202ac25700a21534061803105860b24021827f03fe159c26684c9099e142c286850f0a0208ec2fd802907e60a6c1178e830c8613f402a81531ca204ac0f380948257153406185690a1a17c40ed85b10eb204ac12686f082571534061856b0ad209f42798a6516e209a447f4095897a039474340558992133c25a85f1037e054a028c031008609fc0ff850b0a020144111905101360c8408881170de208bc1fb4051806209fc285850100a20fdc1f88055022e4144969405184fe07fc2858501047604ac321822f07e619d41fe828c8063095c13f856b0ad2143c01882c505961e0c04a8e5310661c24199822316de016c028896c90671404285809507e60fdc3c1827f15c2153413a80c305362e0204ac0311066181413f81ff0a161434280823b045a0fc4553862703fa030c2a68095051920ce3c18b81044609d43848ae08f0720cc3c182690062181413f850b0a1a1404384826b15de07f411d83f1045a1ffe55386268f0709a413f850b0a020fdc1f988330e120a6c1358aee85371b6433a403180620a6c38480c304a62e1a018c29b04fe0f2c42a8b0316ea1e0c01887ff0f3202ec0778321011a0444563917515f5215614d87091067094c061470984fe3bda14dc709092e0a6c1348af08e13132434d429b892e09a456884d315d5095e280829b04ae1c2401c8eb31ee623c44cd47098a02142c1fb85fb04ae0a6c13f84cd0992153432180c30e1219d41b1869a8537142c280829b07ee19fe2fd9096853709fc285850104763e541f8427f8642129c2558567099e142c28685590a0219fc225883307ee00e42a6808f00fa08dc11680c3003a07f4313829b0ad6143c13f8a5d06e120ce2a680c3106318ec0fe467f864210e42559015044517c63ba8ba704d62e2217bc54d0185014e286850f05ee2bc45758ae715c22b9456d8aed159e17c416e872300a60a4c495454d84ba094c570429b83ea0a6c17943218a1614041f9823b07e10bce569826916290a6e14d90150186094c58a429b9612098c58a426d84d22eea0cec4c9017e08844184151843e13ea06ac25d0339016e02d80d502a22be4483405b81aa) (ReplayFast.packedGroup 6 0x73c3fe8509074e3b0a16cc05b0b0e081487a91d7007a22ca15ac19b04420b64187831106e228b40328b5706920ad45d582a91bb90c46110805b061e10fc216844105b206ec0cd831100ca2f84194822316160bec2b983570f150c461b5822100b60c3c21f842d08820b640cd91250622088c5f083290c590c3e08282d983360844110805b06da0dbc19f865106f20e1c16c87a11d2201141878246870f19142e38baa86f3088c02d8441085a10fc21c8be101360ca4289802d06f207b405981150f420b641c38fcb0fde3cac2888a9b07e61ca43524387840a0aac32988f486f3016c1118be10652144c04d842d088216640ee857305f63fec28784cd05b2075479b82b6867f0dbc0cd82110442016c03290f503ba11042168ac306ae0b642e38cae856b0d0c1a482b486770dc418e83470569066e110805b0336110421d90f50ca20c3c08282f586de0bd2187c8511d890bd635c824703220b644d4419b833643d417a83292482116400c8f8f1f6d0bd6110805b05ea066c87a8ad9012a3a4c05f8aa5063a04141b7830f07a60b640c88149211a1fa2187c1bb02da312a0cdc22105ea016c216830f17c2026c194802d06761fbc28a819a8677143c0cdc1bf030e3fec0cd836f033d0c3e02d8439087e0bd45358065119a1ccc75a931313261fba17ac1bf0abe15bc099822300ca43d40ec88fd061e0c5465742238ae215942b5855f04450846110805b0b2601ac2c28211106e10e487a809508b22204111c327017d0846110805b04220dbc7bd87f684231e3c3b482210446009c10882f510ba354217ac769004e084419f83708447088c11087692042016c2c286fb0f1e01ac2c981e10b62219c32884590ce63b144c0832705ea3f2c79584bd0caa0de4622430781363f3217ac7690ca23b14849422384421da48108a7500b61614035859304460b6482c82f503c216c42d788670ca219cc76283dd0bfe29643d08a5106ae48047488095088a0a7c1fa84050e3e443217ac22320b20b64110876914ea016c1b88f7b254629640cb886684470dbc183810504421da453a805b0b0a1e3c035859308722b0c2da82bb0a021424773822310cd089e113920a84430bd4110432d8e72490215cce6f05722d7a113c2710bb908865b38221063a0c9c1948cf1013608141138131007a3fec54c8022844f11fc1748cf105b21a94113855b178213b40dd8667178605b41fe422785b220841b8847f05d215cc2d485c70ed60dc42d486a5044e0966352893f132e26a417f86671ad1089e5b38cf1013611fc17481bf082e02ec3b0881d0d561c341e1422196ce33c404d82e91cde2d7c92085db056a0d1c1b8801f04420b6415c85a91349088604d87d7040a04c401e8ffb16722724113409181221b820f1c0391ee507062e5909682e7142c266891882973a4c4a74093881a008a02ec04d07b200ac96c8070802f017403589cb003e26b44e7834f002e08843b28d4f0376405c1b9401780ba01ac4e5857b139e024c485852b003e2734333848d052616944bb88411086270c7518999009e078c76e9053138e005c24789871f461d0a049c9cf00ba01ac4e5801f037e250c299804f12b6414c4cc406b8ece01aa02ec9d100ba272c00f89cf0a56052c049805b138a05cc4858c03146a02ec241896910863a8c0e088eb037622344cc41c19396273c295890b090625a442287b51076210c4068579003e26b44a1907102be183471389c300d207043fb8b6483833d4431485370f1a219420e89c682e7052c04989c500ba272c4e789d1003e26b40df894302e60cb40dd833b130d052e02e89cb003e052c48581bf070e07741a687c8829701744e589cf003e03bc3438c02812701744e589d1139e007c4d68967130e104c003890b117e1c242bd814b004a1bdc049405d8cd2003c4e68585025a164c4e889cf092a0704264805d138644a4272839b094e3cb4878881903c2096453a854d017d0176387890b052614bc36486310916271c784805d105221a224ac669001e273c096890b139a0a4c4e88e3d13861b244e3849510c61c2a334c12d0966078c4e6405d8b0614d437b805d09d2079c52692530cd1017637b890b096627344a181e3092a13944e1805d09163bca0f1c1e312151c2e25989cd025a242c0e081e380b6271405d9204838306ec4e889cf0e1e1cbc2bf86fd0e12273433381e30e86270c4428eb12002400c0e089c68e13273c00789cb003e300c012801f135a06ec37e857f117e024e46f809312851a1e4e5801f135a14ac4858017139a250c85c86871331052e00f89ad139e22fc27289c30c1a250c0a581d911651bc614084d48d631b5c86246a5804a269a351c26904d6327233ac1af06b2085400883308be31b0435d85f08c2320b442645f184c635da248c155013630142c3803d234e49cc24891dd06b63c7a128c2511b0116de2fe8be1028225922bec0a51cc11536326873e8a871f74665453183fe080c5b344fd887219da25ec0bb17821fbc30444178a36141c0c38ffb033d00de1ad8f1d220a19f434e86a70d460e4401b8d830732358453a878122e20cac13d84170596391c4ee898913ae277c4d786670a86223c48682ff03ca251220bcf6706b60e4401b8d6122e216c42d791050d4e1a8c6c183991e3a1a7479084cd11ce38bc37b8a751f4e1ce410a8cf107ee))) (q (q (ReplayFast.packedGroup 6 0x3a243b28fd480c7009c0a7805b030a206c22091d7087e18040dd814b013e056443b87650ed2018a0acc5930b2e018a04fc0c304a6125a031c06300b6009c21c842d029e18042ca809f205e11743678814813f00fc4679061021e3ed2031c14f00b60614013814b103611048eb81bb007e30fc3008063119e418408783710506091436b819880c7053c02d8185004e052c40d844123ae06ec21f8063013d052e41a8c3f103608145f083290f9a4052031c14b00c61dac367828f00b6009c21f814f0ed643dc20980070162061440d844123ae17ac0dd8439106a081419b836d1696060c152857702b1052e3b586cf0295066602d843f0f1621dc5888253162d052e013814f00b6061440d844123ae10e421f842d187e1dac336880b03760dc43c5814b0682264c8be92330ae603ec58b414b8b320d0c4c9857280c7009c0a7881b007e30fc0df9061202a1dac3678062813f027c1298cc5197e134c651409f996e32e42698ca080c7202c2ec8198805b002c0cb86a0804f018c1b6814f0452016c21d819d05860af4016800514ea4084862864d15be0bdc0a58133063e4a8c15d81b523f60bbc009878f1cfa009c8078e62805b018c1b6814f0452016c218819d057a06143b286d70ed20d1c0168e791292027c1a6827d0569027e1b681d0805b0894379819d05520a9c266814f00b6061415e82c30452018c36b83470ed21d941b68431085210ec2728ec90b8a13a401680bf169a027c06881cb18621efc07987231235027e1b681b50026027c090900f04cd08960a7805b030a067416180630dae1b3c1a38205109e089415085751d910a863b4876506da053c15e81d1869a0742112c31d058107465a68c310f7e1c8c45a416f9852094c6154063829e067415e805b040a018c151816f00b608a421d814f218a2b7c00282f71d12018c0e881bd033a0a8414f82bd06e21dac0f0830f036907463b28005037a19348c34063829e067415e83710452011c02d843b0586061410281d1000a06f453a9021218a193456f82f7029604cc15d81b30a8e06bc031806b20be141c7648e79103e13d40f6406385ee2b7c1b882050ed61c7c3c7885f0b5e018c14741d1829e0674114804700b610c421d87650dae1da4367866d03a208944c9900b05b22b7c0a5830f813e0a3a16cd00b0032016c336820509f6028405f822d0b321ec4133c9e922f908960a7819d04521d9436b87690d9e074402d8205054e213c12483b883a3016c33682bd06e2011c10281d1054e0a944278023078e089431382450a3601e442480571fce07b20e8c05b132648048058adf1d2604cc0e881b48453053c02d819d057e0b0c15e81850c0208140dd834b0d62194411190c504ce01b43b286db0d9e116411482c105b20a9418e87c3060e0c3a114c651053e0d1c11488f685b3053c0ce82c300b6061415f81bb0696099c160831d033a053c161805b030a0afc0dd834b04ce0b0415282050c02194403690c50db6156c34b876508b21b3c11186b1057a0b64187c30f0f9a0c441048610862343cc1c0430f843e0a4216cc1bb04920d2a160c2bb0032480215fc5871b4d099e53a86db0ed21d940ce82a3054e4804050826706da0d3409082b581e645f2133c14f033a016c153920114ea1b6c18385870376002c05082230d9e1da43b285db05460aa432f820511ee08b43d889e9123624748be8a3d1212240417f84ac833b0674110c02514e9067602d814f030a3dcc319800d24263e0c15b86471ee600e43588f88830b43c437782c521de3e0c249414f829e067487a8cf10ca2016c0a085fd1f860e6436b871920d206142c382c70c4506760a786ef033a088413383710aaa28b4032835106864a8c2a682fa84cf0b048a54221850e06760a7836d06de067402d80bb0bc604541338b670dde081412386390c7e08840364267833a016c5b380bb022a178c1b7836d029e1bbc341822184962b2415d419d86de0db40a786ef033a2d9c174847f04420ca4193821104ce17dc01483990c3a0a44467823e84cf2d9c04d82670567061c76f4267822a3b7a108c407042108860ce8b67013611fc174836f06da053c3778e6f16be2f6c920821115920aca108c5cb0ae6161c381419d829e17f4220843f087206745f08a6b119a08443f78a0b0e661d948fa421197c201940a0836d03a3070c147419d833a088c0d78064833b10fc220814f0bfa0db48f18fc307321b5c38c906904ce137c47082c70336139c032850903ba13c20cdcbe106521fba0a7c22100b60ad4264858703a20db40a7859903ba066c87a843f23ae00f44568ec320c215c47e2419b83a2053c0ee836f06da088402d82b509ca161c0cd8223030a13b4761850903aa09e40738fe5047d053e15a822100ca053c0c2c2230ca2016c2c384c9087e10a42188ad90ae60ca4379819d0309053e110806500b60ad42c384ed1d8604c4284814f08b213fc7db414f856a088402d85871d86140c276813100ca088c0cd821103a207b41b7836d0992081444087ef017e0c1c15f814f1092047a0a7c131040a09e44e4844d029e388215fc131033608440e881ed00ca0dbc1538a7b1ec6047a0e8c22100b60ad42c384c90336074403282d91d860afc281837106760c7437980be85b310fc08242bf8b0e13b409882bf0fba04120e8c05b0b0e0b64111834d03a2) (ReplayFast.packedGroup 6 0x39ac2c1802d02aa05d40eb809d005a160c7358155083205d604e81e700d604b45618543017505560f0806b025a16c41b68174813b079c0168155013a06042d18707005a1fdc107800b212e3e0c0dd8373032e0d8a0ebc25b0ce5063e02d841883031c1c04e81e7037601ac096818106c233c4113803501761bd471e858e83030274016805b001e05b45b5409d83ce05540dd81e1005a01ac09685b10ed216a41b68707013a05d6032814f04220fdc0b6c6510ce502761079097013a4314350402d80d604b40168e6b0c0218140b680010b6216a40f381bb02aa02720b6c02d1cd605b40ba81e702a905d60168e6b243105b6035802d0c0a1804096817502da02ec10b416d80d6166c2598181005a181430085fb1f0639ac2e585c91ec21ab452b816d037505d6035859b0966060401686050c0217ec7c18e6b0b96172409681e70376063c05d8f611c7a1ab47ae8174831f00b473581bb0c0a18047c1836282eb295c2c78abe805b05d42fe805b0bea17fc0eb90751c7a1614035812d031e0dcc8138f570059063e0ba805b0bfa17d42ff924d03ae41d40c7913c83af1614035812d000216c40a7836d03c201941838211056611120bac06b025a05d400085b1029e16a41b68b67031308441fb417583fa17dc2fc8b3f037601ac0968419158602ec1738585160e075c035812d083202ec71e80090b9207f42fc8f61079218ac56185f7167e06ec1738b0720ea16142e6859303c2062415b81751e46110c2d6871f0a3907f6035812d03fa079c10c8419158602ec3ee8ccb0e0d0866304841900d604b4020836083fb01ac09681fd0c12106405d843d086616e20fec2990e0d075e00082990b261fdc1b882190d15063e0c784548313063c035812d03120d8467881fd0175063e000836f031311541a3814f110505a6122821f048e082c09d838082c7059c0c4818f073a058c4298ef7007e05a40eb81bf056a0d9c34e8f24856b1c5c532869d02150aa66db82531b3105163518144854737241348c8c8543381c35f8e02853f27844d783391311099e1338bfd1bf20f646fe426784ce2fec1ed8dfa84cf0f5c3d441c58406071212eccfb04d633da114ce6f0df1089619286f88433172c94580a5014e0c942b9834f241d085e5e281590b15084e31c876a842338bc737420584d22eda0fdc26b04ea2eca0e0c25f1b190676135825f19a906161298bea8297335c1298cd8828318bc135825f0d7a3632099c1db05921e9206acd8d04ba31ca04fc7690ce5013606a8520805f08740a54001809e013400081850136065c143802f040a0b3c68e87411a3100be0c28001013600bc027819725160704143402f805e0d3c549402f805e0614000809b219a3bdc101803f013e1e3c26b402f809a33440c28001029e0a1c67382d700b610fc21c8651005e05047e184131a26345468d86d70a46345a026c001030a067402681850002026c101828703f600fc77b90cd037e027c54e813304220dc494582050cb2196c1098357025e20742e742138b0e051c1928a448423026c86681bf0f1e3bdc16481550fbe12442c38f2312061daa099c18500020a1c77b803f1f822a740c2800101360a1c8668ef7007e07ec02683712516172c2ed8659041e084416a831d04fa470409182bb02662072108c185050e000404d8371251619642ed85d3153a080c77b803f219a027c0fd804d04220c8c13b827d036a091409188c90dba38ca102c1972516388c14341fb84d62ca20e8c263093a33aa026c001030a0134143819d945a013e0278370809b00040c28237009a08ec04d83712516195c2c4822d04d634f467d827d195a30740779014809b28b461f837080030a7402d8413030a10e421f8063172a30fc1b8800104a63414681819d1792040c1eb804d19ea08bc68387c5050a342a026c02b009a279c03887930f2a1f443fc82190b7a0e520cec23b045a341c67a85ed07aa1b0c30789e70c6a215c42c87d10ff23e5c10c4001853a061402d8413087210fc6898d15033a1abc36b86cf1a2e346c2f683d50c16148c3e2863500022f2c42b822d0fa2085c67b419d853a061461f8d11033a08ec1168cf703a2233c65341d1853a018c68782dd1a2e183c02d81850872345421f8d1307aa17b467e911303f61adc3e98d1b0fd605044bc8302833b2c5c0c2829d0c022c5443b81a500b610e468a8c3f1a22018c21f8d131a1e0dc42098bcb07ae06741178cf705ba0134015841306820d341a3821314ce28743e787d30faa3cb473a87f90fd61e5c534883d1dfa0e4c18087b300e106765e58d17048a1f141428d1a830b06140b7c16f04d2097467e418585e62b540c2818300c60414300805b0cbe3c8c0ce90c50eca1b6c0e88f210b0e0cdc0cb81bb014203cc48e834512350746192844506e2011c3c2419d83060414900800b1ee62a4c1a78347017222cc0508185218a1da436d82b4830b060c08281850d022a4c0ccc341002d061686286db024a048401c80a11ee6065c5494183830634641348c32830709d445e409d9f060d8c01f90cd0176027426d4159a0763cb473c414ba2f20912031c0630266053c013803f040a0264011857100b6061440d8835187e002404f87cd0369027e3f380d080c7009c0a7805b030a206c22091d7087e10b441a8c3f0c02018c14f8be114de06ec04f88770ae6)) (q (ReplayFast.packedGroup 6 0x410b8f831d0a13b4478855b0b0e141428385090a7214dc3b5876104f62c3c14082451fce07b408d82bb08ba2a8a098d0f9026217342fd8a811f123882021c221042e097412a80171e42293416c80431e3e1ce4012876a85b328dc29b85071f0607fc2768eb30c0a41a401280390ed61fec73142219f06016c909822109250b3e55182ba84bf06ec0cece1f06c506160ce818517e5067612f826b17c5052e0ce814a858f07ec5f942bb85760b0613a8a08857737341348c9085730aec15c42ad855a097c1298dba857709d41348dbe857331bc1358c86856b3bdc12dc25b056709ac3c442ad9b0e09ac6cd42719986097c65a425d86da000212bc1af06b20cc2111d0f508722d9a019ce2916d61944019822304f619e42ff85f50dca2f8402d80bb2602228c25b925513be01845e98d311a820f6451242238446194433c422396420e0a019c66d0cde38a45b58b8b0fc610b421c844104062f840cd86250eee06c411180330049088e101809b04f608743728023046600f413f40339c522dac5f0842d1716110400787e3064a42f4337866d040610e43128777035e088c21f8413047e090c18b86cd03de00cc1318cf2844738a45b58b8b17c2080c04d8441087210b4337866d04ad066e111819a84af18943bb81b11092061a019cdc917ea359c6e98d8100663782120cdd304a636a210cc4b3121907f60d4876e83bb14c43a8861280a70f4c029419787961caa0b1c965049d01ee25881ff016602c40a1843d00f639e43a48163032d050e6a586431d4e39cc31e81430f35058e00787490ede1ce40b1407b862e07fc8b0882500f60b0c7b741d1a106003c862409f9c72367c3c081af06ba1ce42cb84c9228e239c2b982150cb618440be889b0821009e013832b0ca20e4430090c5210626c4007876f0592010c1959083218a180401381f30722027c04d80b5087207440b486e510922d5439d821483a30cac3288e2f072229b431c844f0eed027e1958045004e07cc7178e292106010c16480730db2190c82740738656420c00780430c0201cc25880a90de21b92039c01b00e607c469489de80e70cac3288e2f072206bc2eb8777131e27ba022c32b218a38a4013801b0656431416986511d8a408433b816d1c5e10e4022832b013600f405a8391065a38fc27c821504f629440398382808b0f3c2d086ad050211742e18505008a16cc8bd404583a2347a013c8b10656006c10b82d3218a1b3c36d86510c02027c35880430002016c7178391026e197c0dd802702a604bc10a81690e4e1cb41168291119e044c0fe838b008a2c745078a0108ee3eb2022c1bb163a246a013c391032205a200dc5fd21e2045c05c90f515b202543288fc30cf2077410c824104ae3c8c01383250e0e0b341b983710e321c0c36d86d70d9e07f409d801b0dd61cac02287911d4a1e6c0a98c071ce5095e163859e804f43c408b81dd048238a4013800106da3c82120c21903ba43c408b90f50ca23f0c70583e514b20b3471486d71e2a000210cd0f1022e43d43288fc30bfa19e40ee84e309c238a40fec6db004e3c8c22241dda1e2045c87a86511f8638a436785fd0cf2003c4e082650edd05ce1f5826304d2310a093c09b013229ac46687ee822f049c87881170cee1ee47e184fd14d6233421f84410c9a1ccc456817316d6075c0254173825e43c486e87dd06ae0b34024867b022a46ca093c11721e2049c5b54147899a2334101865100d9049e878811714d623340b98147024d05ce2fe85db0c9a19b43cf84e10e05049e36b8173115e0b3409341738bfa19e422090f1022e2334535806d0dda22b40b981d780ca07740004173822e43c42fe8679085a23342208a6b00da1bb42b988ad1c4a1bac007876f22e22a8493b41478dae43c483482cd22d1045e87885fd0406194404e809b0cf210e42168441022e16dc0a385d50dae003c3b78f0d20d2085c1208400828f026c7fd8117001e2d7c45383990ede44d426b411784062d7c04d803d21e23fec08b889d028e00f4878870711c20b343bb8a990a8d051e37f8024822f080c2ea86990c421c0c83484c911c2051c19289c905210336286817280e31dbc5b5405d8ee22daa025c77516d500ae34088351f0619fc077805d1a26345c68c80cd0222045c6538bcb2052012c01585ef00e233dc3cc827b107217a468d40cd9a2a1af4352405d8d0220d47c1867f04d634b469e805d1a6a1b0c352405d84d603bc0888117195a2f4402e80cd04ba09ec6a1419f82ce01640cf417196ce33c405d800f15863a6c10c809b1ff602d439a8821008207f40b880211fee06d414381f51fe20a04371876f0ec222a48a641b583e20a1a0b8ccf1013611fc1748ffb0e6a2b0c41081fd0176003c10c843704ae15c419381b503ae0ae40b882ed1ffd095e21b809b0452095c40e425b9af6098c6ef421999e208641b0424d855a2d8a10ccb67017609340078218849b00f40068b5f0bb6202210ccb6701360864006803d10421cd40fe837700820ba423f80bb049a0ca4193881d0dc60a047f3850909d61fda126c1ed062a009210cc24d042f0dbc00041fd85d60c740ebc2bb0bb6093a0cbc53922021fb20c7d037190506063608d1e81a307bc06881f482eb33641388cd2813b17f40b6402d805a0004398402d805a02747358769001e05d40c7402d813a) (ReplayFast.packedGroup 6 0xd040278119007e06fc0108f1f0749039600d80450002005c1a0804f022a07fc0b4806b0376005c1a0801b02660af477b832a80d7006c02280630002005c1a0804f023201ac07281db057a181c790832b1c5e110c77b40e580d6006c0228001002e0d04027811503fe05a2035c6a5008a000400d80170682013c08a84d10fee3e240df806302322eac6dc40638002005c1a0804f022a07fc61f816910690116000801f002e0d04027810f0232006c0ff85fb0cfe08bc03182890522195c77b86d3161e185c0148e45054e1ab47908e2f1a9a3e9c37b809d0376110c1c583df00d60114506406b803e000400b8341009e043c00d822f05220a2432b861700c61b4c77b8b0f1c8a1ab42fd80290cfe3e9c0dd81ff054e353437b8f21023238bc04e844307160f7c2bf87e50c5201fc38889b8808b007c00b801b0bf600041a0804f021e08bc1448291005219fc32b861700c61b4c77b8b0f1c8a1ab40ff82a71a9a027487887e50472046408a81bf12a6280450789bd0cce11d4527888e805b09ec1e64027803e285c7f089948037006c00fc00100d604b200dc199002e029c000801b16ce33c404d801f2156009c10b814f04fe135c60240278036096a00fc04f0002006c678811916ce007c12d809b002e00040df8217029e3c8471782d1007a3014221910914a213e43b5401b805a005c00f8249004e42f410b814f04fe006c0c64027805a007c04e8027042e053c1694027805a0274328805b002e0e4400f88e10fc638a4220819b09fa0b5c0228401004e31a42839007026d00b60168000814f4b0c000401f802e0d043528025002e00040df89a5127e007c8cc8373029e075c71789971352096438890a505fe258402d865103760f844ce40658066096a016c1d716d5009e1ee816c8003009c0728217029e029c12e800101d200b42d485b102aa078416985fd03120192074c02701ca085c0a780a704ba000400b876b06561ce43c0832f03da029407480b5082e1d8413d8d9481d303940008027029e005c10b80a70ed61e040f6825d065633c4328809d1d8a0bd2072c0e5004e00cc09840e5804e38a4013825b00b610e421680e90ca2005c0728e990b8604de1e790211d8a1ab42d040e5826e03942df831903d904de0d180e581ca04c6013825a81cb03940138e2881cb0394074c02716d503965168372819f0acc90140c98566377a053c27f031a006c678803d06c1009e0cc8027002e4364016804306e61fdc18c82f880c708e41b94027802e018c1058027007e00040ff8eff202a23b409d821f0511018e013802d212e173480a8ac30656171c15b40278002085c0ff802700d61d940ce801700860cac7908e2f0f021ce410490c503da0cbc10a82b90366151c07281670e92018c053844b1cf20fa40b440a788ca010c0b38749042e2d9400b87e5033a13041d5881f0a7e40ac09b8629045e029c4dd838505be0b6c62840a7837609cc715884b108e21ac78481571235018e0ff8449057640ec3ed8720804f005c013825500c60caa013c027005a1f9400085a90b5e16c40f387690df6085c0e88b6501d2029c22480cf0191029e01681ff0ada196c10880a7042a0a9c16288f11d8e39e418d903a819307443b486fb049603243338c76819300042d881d101921da437d86bb0d821b0c0988c950502185c5878e410d5903a600080270b620744064821716ca00b43f28209041616a42d781e70ed21bec0ff90f1058638bc22480cf03b20cbc10a854702a61e1c835822f0c760a5c35d8131049603a435641d9842e2d9439d813b043e0a5c35d86c10d8604c42f38c94819f4b5c96a82ff121248144d940c9858232441348d26804f010c105801703fe015c09d825f065608240138001042e1dac0f683d3049227bc0728022804f000410b81ff03c2076400b804304be015c10582090fca0cac790872d02760afc140827901420324073813721e210040dd802716ca04c415c876b0bd627bc31c86e1201a12a411082cf04d6314c64a8c7f09b20b8406742cf98f61d0463b42bf8002078400b825f0656010c10481d9229207fc12488a4852f31dc627877d071109ce7a784c718a631dc63f82e11251015e00b81ff00860c4c12f832f03660dc489a82150412151c072805714fe05a2072c84900f207b202bc043041207fc00b825f065e151c0d28215226a0c4c1b88e2f1e420cac3f2821d089e0a440f6805f00ae03943a4816903761ac4261876b22fa1b7432182bb089209cc14b872f13e626444fe858106a9097e021801721b20676021801700c60954194819d041219d2110d2d525ae0bfc4af419d833a088415f8043057a005c03182550652000416282c303fe097a15fc043057a005c12e81ff0a720cd4321808f02d1097e3e681ec8443067403180430586097c30380470762005c81d8d4b03fe3f6a0cec76b033a1d4c0318043058a0b0c0ff80171b061aac30388f104be0afc29b84bb059d06763b5801700c60954194825d00860b1416181ff0ec2141c12589650c0e23c2098c13118f209ac64c413184ea09a46ed4043808606ec7c1802505b205144d28001044204c40ce42d99f06484c86280050c360d2a110c01f0d4a005c0a2821704ba2d947908e2f0896267c9028907037e2eaa021c221028a010c0008131134a007c012801704420954021832904ba)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec654811504f608fc18b802480f700040f781af138101ce03382868077017c04c803a80cf017c04c8041016a00047c1805f013210cc020801f003615c42af800f00ce1a4c0398b5f050206c42a38b4b01a21fb40d6909f1cf101ce0008f830036003c14e811501a201ec1f640678002003c654401b8036007e298843f0171006e0138001003619b43478d4b02ae017c2b8856f0cba02942ed85cb0aca15ac2af800f035e0c9c19281b10d0a06743b0852f0a36007c7c18e790f3a07bc0c18433202a1b842a282391322495c4ab87c7143d007e0008cf1036a010442483b1003e1c143a4806383de0a1a00fc001031a1cd48bd82868037017c00d866f0c0e180c2fc83a901ca05c469f85468037017c00f801b15c610fc1f6401b8d3a000402f801f003610fc5b38f83013210cc02082950ae215bc2af86e11a961d8411d822f0c7239e40368fa70dfe497434484e9066a008c282850900ce116c0e589c909ed007e052869d02c5006e14a805f0ae2003c12a90f5086221b4367876100c6006c12283650002003c00f828309a9006e2b2856b003604240e483e68037007c044801a80c73e0c218805f0abe0b2411b822b057a0b2c766884f181e050c7638e7880bf000400781a900be17fc33680630d9e02e4039808f03fa1dbc3a883b90e721d443a687fb09f501ce00081a900be018c05c86cf0cda17fc00781e921ea07f4098876f043e1d4427d406380be018c039808f80023e0c0f681f31d2501ce02f80630352079a031c05f0066000402f85ff086206a400781ff00c602a4039912b047618e433188d7023e02844534073800207fc09586f111ad018e0008f8300be17fc21881a9001e018c73c8073046e0c5c04e890c80e7000432181ff001e1b9409588d704f6091404780c7001e19b48fa8072829b09b46424143981e0efa031cf8300be10ec21485ff086206a41cd806280e700040ce81f51a51018e0ff80630dfe18944274063800207fc031863902762702031c00109d2003c0ab806303fe158c2b486e50256235c13d8459048a0b5480f9201044a01ca031c001046e08e418b81f51a822f4c1ed8d3a80bf00041088f8300be003c0d4842f03da07cc211857300c60512095c7570eb9018e30386d504aa00040ff81fd0ede19640ee873902a1017e00082111f0607cc0f6804703fe06a40078e8f025602a40318255042607bc26a80890142050c73c858709d205343a4822913b2464c02f412b8256084e0d48144825700040d482111f0607cc0f6860703fe003c10986430c720aec73c86490b0e04ac3b78fa7113d084e0d48e8f0dc208447c1860703fe003c000876f13821d4c3aa8695065e1bbc1724211835233c20f3caf50852079a0f4cad919e2025474941e7883210ec74981e9104d078636b80328353078421f8433001e079c0ff86070422084c0d480010ede0fb2109c6990c7210cc21f86e08423000404d832d114e1a6465441e783c210fc0078b67013604c492041e183c2079c0f6c4c9006239e20f3c43f08fd078621f842b087a15cc00081f31f060ba2015c681050e060c015905083b700044f0408b8116055a07ac0f503b30fd40ab41d780021dd45718145218a38a20dfcd411a760f5469841bb811e055a0d9c405034741740ab417d800205f20c4c84f017505f64d782ff128904ce00089d6821300044e08189026606640ce810920121d8c0ab8001121a00042978889128a2774037817d0c62199c14987f513ad0426000890d11120d740ab851b0e363f9c060819d128a26bc037840302fa41bc3db83bb13ba1e9c084419d8002277a0ccc00113b506260008027230a4bec9214133800204cc4e080010b363e02099c001138200041ae8391035e1ce42cd91710266013c10a88a882671a740994167a6020a1a0adc0eb08a60df4355815a82af00044e94155800207d20a7c0010ed904f601a803919e104de00089dc826700041b293210ec104c600087390ede0192096c00113ae11e44ee40f5973635441ed80f481d3043c5ca40e599e22d7c5b340af8002462a053c66104620a3204ec00101de07d47b240918be6420c019406399e2018c12a406b80022752031c1250476024202dc4650432003c12a90f5126e19e42058e7f261647a45a68001125e1bf41ba40578ba2221a027c001133501160008774808743d404e8cf0804f00044e0401b8002006a00fc00103e205ba00dc1ef02dd005e68f8269186d001e15188bb04d22fd41288dd880030664022801f0036097c00b832b000e43147908e2f009e112c3038043000242f49738e7903fe1dac7d387f304c9001e00f8017014e013c209801b008a097c1958e2f1e42010c0ff8001037e12c422486010ca226c43f28007004e254a027c05b008a000400f801b008642f415c831316ca082400b87e504be0cac0ff81bf0496013c0b4822f00c61cec02b82150e8a42ac7d3815300d60b7c16d813d18a101ae02d801f0036011412f8389067a1fc409e87e10efe31fc0578c5280c7007c00d80450086082c0ff801700da1a9c109404f803e005c00d804504be0cac124804304160004549805b03fe08b408d88490226023414882bb042a1cec4538b550d522a8a022c01b002e00041a0804f022a011407290970b9a3e240318ef70bc60adc1954063803603947c1806b037601140318001002e) (ReplayFast.packedGroup 6 0x26c1368186803f11fc5b38cf1013604d40348027005201041b080bd003610f42158433026e2d1401681b521ba00ec16b801f0192053c067401f96ce33c404d8041017a006c23f832d00b61f64272801e80772d9c678809b0052010405e806908660d8400d8137005a17e421581b5097e10f4013847f0a6204d401d814f065a1f6402d80490e061bac01b405b8d4e399a01dd28110c63f7a016cb67005a090a014c03b044e097c5b38cf10136016c59f80291ff605c4115817509a61a6a014c05b007601a412f802708fe2d9c6788531026a028c09b828702320f0c1eb8157010a3fac31d864105ca04ec03680290cb617c406487610eb216a419240a380b6097c25c83c307ae43dc0ab405b836a016c052806480b700ec12f80272152016c2e586090426409202dc03b004e42a45b38531014500ee0138b6719e2026c298805b0e021bfc01d8c0515ee096c052804501471a54132403b80b602ec37f870100d2097c013847f0a6204d42c384df0076137409f81570092028c2558207113d04fe23f8b6719e20f641eb8747078600a421384af09620c94133403b8b0e2bdc273803b0a1206a205dcb6719e2026c05d8ffb0b0e08a202dccf100b6069c05d405b80d2097c0b3827f026a02140da901316ce33c404d827b004e12d402d8feb017a0f0c09b85f7004e2d9c8f4813f1e7617c4064413f84ca00dc140813e836b011412d405b89563fac7fb8cf10166028c2fb847f16ce026c298853b26063cb42c281e507e6186439983c10f36227c0a7805b04b208fa0d3c13500d2097c0b3827f010a09ec01381a71fd60a1c0da853b260600dc0a741b584c207c40da41a788fe33c4253881d035e06d2042c02716ce090c89883f5010a129c255827904c2069c0da408596ce33c404d80bb180a02f49808111096a0214704803a84ff01a412f816719e2190c1fa84b7095202ea0b3c02708fe33c409a815707b20f5c3a383c302ce09ec40e81af1fbe003c25881b484f717dc013873b0e05059e0ab83d70786059c67842778c86055a109c5310dba18dc10983c284e7199c6fa40c9829e0322136c115050d097e8c4826b04bd099e0e58261813a096a12fd18904c635ba12ec26703b104a600d8de8810711bc234815700d6006c1fa40579576015c33c86510251014e041805284b309dc3fd42519b860f646e5423192b227cc23589fc845702dc149813684532bdc96f8155050d02fe2b0813509b5002e3008651049e02fc0058135041d08962548156824303bc05d40f3824203cc05b411d823a09e474a80b6844317946e3421f896e055a10cc1ab11b1085e099847103ce11d40ab8f2d0331056633d815884270f5c0ab421187b2055a0fece7302ad07e66f3815680fb01f40ab41f5877a055a0f9c6290c6246940ab41f187c6069a04fced50a6a160c04f41ef8a76055a0d1d27f02ad0686232847d0345052623491b0804b00942c0806a8067068401940639a12231c0a480228067018c0198b6683d71b84140825480030004190405d80020172038c00100e106d600081b481a30004068404b8002012a0f4c001053d00de000803683cf000420441dd800213120e8c0011951072e000859c8393000446b41c780021b1a0e1c001118506e600085448363000453241ad80023e1a0d4c00111a5069e00083ac832300040fc418d80023d2a0b1c0011dc5054600081a6828700048b84135800207ca098c00103e104ae00088c4821300040f740e5800207aa063c0011491031600089ae816f000448640a980022512052c0010edd02760008772813300044c4408f80020d9a039c00114e1018e03184a1006648a2031c1a10d3e018c033c22f0519018e00780330342095434f84a103fe00fc14d801901c202da019c001094200cc36b86cd13fe03840d0806300ce071c2fa800f0cf219347f985050b66157c03981eb017643d44e0804f09e6206c15e903e80f70c5c027406780ce157c2ae81a100f30004265407380661b34250855b08b60f1436b8063258227fc431811300e606447f24073847608f4410823d0476201c13f40678002128401986d70b661414062838f098900ce01990c280c716ec2dc850511f1018615389f48067003c25080331bce018403186790c0217fc0d080f480c7055c32890f5009a39fc45b83d906d1018636780331bce12840078e8b034203d401f90e50c9e3ef422f405b80b61a24157913c80b71c1c1668399026900ce01990c30d9e1284130810d022a2a3a019c03321861b3c2d785a900ce02e4250800f0b26180401c81e3046e074433c82f70c9e102c7f98e8908be0dfc1e281c30b821782019c4a1001e016c2dd85051fe619e4300803280b7016c300806680b7128436780610432003c33d85c1037219e432890f5009a08dc0ce805b0e460aa2030c0010942003c6f680630d9e019c3008679046e0744327840b21c6117c98581130b8206745a680610a3d019e0d090f480c700046f68a05107d017e38786fd0afe00963978b832005007e097835680370004007801b004a10fc00f876f1c51007e00080471f06009421f801f0036017c2b885650ad6157c007876f11ae029405f81b10a8e0c8c0318079062e06b40b486431cf1018e00080d1002d0096000801b001e00943b781448077000403140258002017c01d806716ce10cc00d800f00e6)) (q (ReplayFast.packedGroup 6 0xae5ca8105050e026c32886770cf209dc2ff810b006a456c0464029805201cc0158b95050e194433b86790c7e049a015c02900e603a40c1802b033600fc10583ae81d300a403990830c0205bc01f83af04a6340c1ea83d71a0e08ec5e4407381d209ac1298d3521063412014c029164a2c8c074826b04a609a40ff8d351a0a30bc3008651218a2f8401f8835088210b41928e6d03ca34ac1fd81e88053045c039819b0036056409b80450051066e13588911a5a08ec1eb8bd080e7045c300810d0036003c336807301e605bc1308279050209f427d8265014a06fa086c601026e05b40de86bb04a6342a039c117007e02fc21f8601001e09840df82530d9e01cc6818be104ca0292039c42d088220d41ea83d7179e2c9c6838237045a066c5f08d2519f23484409832505ba0a4403984890219098611d86d717a60f5c6984117972a04141438651087e097c08b41278bfe045e08b83d5024d00b601687a31a361b046a14101975e2f2c05b8101179905ae0b580b681db1ff407640f781ee048a12fc1e11d89081e103813684bb0f343708136831b07d40c681b084b307d43a541a3823e068a12bc1ef023e16d2128c40502a9093e0a785ba847f14cc41d87b5212a0f447a14233801e04da10dc21b03b108c610d813684571a7c09b42298096084c430422783ea118210fc0eb1ef105560fa845c81df03bc96740b581de02d2076c0ef01d904c60778130824b03bc0aa40e581de039205bc125016d048e09180b68323064405b418d831a02da10dc21f016d023604680b680ef01dc05b408b811602da059c0b3016d086625880b6842712bc05b4211893202da103c4a5016d081625180b68223044405b4119823202da087c10f016d07ee25c80b68237046c05b4081810202da070c0e1016d037606e80b683bf077c05b407580ea02da086c10d016d035e06b80b681b3036405b40db81b602da06fc0df016d02c605880b6822b045405b40d381a602da089c113016d07c62c08f6c83db160415841418cbe05020f2c3911361077639e840e817f155c05f41cd87221eb2008c01104ad054e2ac8152838306bc94a41b9879615020abc3f902ad06d61f8815683630fcc0ab41a78736055a0c8c4ab02ad063624f8156811b02340ab4087810e055a0c5c63b02ad06261d08156830f19040ab407780ee055a0c0c53702ad05d6357804482e3055c25a80b68113022405b411f894e055a001c00301ab047c05b40c381aa09a41298c60806308ec01880c302ae094c2b5856916ea2de41ea89ea82d72f2c37480ff1855059e2d8818281f3059c02d80f904e1059e13581031751054e2b381ed0885007632880a1003a09f410a824e802b151c7448014828f2f9c1ea83db17c904fe6d28da107ae2fa2097c3f502ae04bc09f825117dd04fe1ea83db17d904be1fa812f02ad042e1fa8157027e042c0a383d717e2098c5ee4147940e371209fc3f502ae04fc34883db100a094209fc3d507b21dea01dc03b061a31c2097cdcb17e20f5c6e2406796ce019c1e6412784c633a208bcced04c6345a085cd7104c6372a07ac3d51a2503a667582631a29033e5cd8d5107aa30ec6ad40c998220f6470340bd807e20d409a8878817704cc23a8198814f01ac241819881471eac338408f858e07ec102406d80da09a413a8dc6810b3bdc14e4071856a0fb2036cc7104d6322a030cc89176a323c1fa821080b707045d440558936055a025c1e5016d01260bb81b9016e1524099403b84d209bc6ad401980ca420c0a2401580da04ec030400d9a3e34ec3618d40801343d400680e900110036006805500ba0a3a006c00916ce01542ef90f5001a00548fe8414802b2d9c53585cb0ba6051c2ef85db109e005402d864d00aa43d403880190dae00ec57b80f50e06029c410403b876601042c188788033015400a807121ea176c02d80090b9628140c5818d0dca1c0c410823301d20a3200ac009002a12e40384015a1ea13f45b3400d8bbe005400680190a8e01245b3864d0032005400685df13ea43d42ab82fa80332d9c87a85df017a002409b800d0032016c01d864f00aa012c2af84410176021404781b1051e044408780e10146160c1d9825d029e442c8fb4085826e003400a816b01ba08646708085051a046404e845f129a168411882330ef6384c6f8817b1045012e267803b16ce1934327804b011e1664890404b96ce43d405e8009007601541478111021e038406e81b1009502f62ed85df0ba6213c2f1404b826e064402580a3813a08c46ff405b80b604bc05180488177177c4678115051e073404740a396ce43d402d84410bc5021606e81df0431016e2ef805521ea00f4004805b021601761ad802680b701c4004805b0b2643d401e85df001200ec5b3864d0bb6174c2e58147187219dc3cf802713ea12e42c182b70e3a3b3a02dd0f5007a2d9c21f804b022e2cfc86e815280972d9c336805c801343d45b380850096164c5b390f500b6174c32680550b9610fc1118441028e00244568127030e03d40138257172a077407280a306b6053a051c28b051e08cc076903f136d012e5b390f500b6012a042c67700b7176c2ef85d3031101265b3864d0c9e174c2e5814714d615ca01dc05521ea00ec467821a807748b4027402d9a6a34dc35a8d14805334ec0c08d46803f33c45b3801f0dea) (ReplayFast.packedGroup 6 0x2ee7658026816f04ec01340b38e72009a058c66d026d02be3b1813681471b6c09b40a18da604da04ec6cf026d0256366813680c31a7409b40598d2604da028c1af004d013634c8136808b18e409b40438dc604da01cc63f026d00de36b8136805f0a9c01340178556009a009c6af029d003e1a9802680170d6401340099bbe1d046f14007802600340178431086a013c00384df0012075c09286db002d0026007930b00862cfa003c04f026a00bc2128435002600340058027000e088c71480950012018432886db168a091c2d881251f86064c16b4007801600bc0098601035a001c36d816d25522d32003c02f0862004c006841301fa2b8c07782790db2001a005c19d009a00bc1168601046e08ec01c804f026a10d400980b9001a00dc00782250cda1b4436d80cd15c6053478686eb0dda002c2be80530372016201bc02f0cbe004c09b8045006d013601780131c52002436d88cb026e0674022c631023e075a017c04f005e004c0068045027a009c12a80b90492060c098812501420f4c75d4045826a004c678802f027a0514028825501720034007811f0b56009c105824b0492051c0298058805f004c0a2800d009e009c0178167017205ac05b83d301f604c2017c013009e08246784013801a10e4009809b016a013c01f801e802710e42198465001a088c1f6803f005e02d401381850026045c0588221009a04dc1398044805f003421c813d1146088c298802f016a004c46788a30b6202bc092816502720d9404e822d0a5101b6047806d028a0f6436e80a281630954219800d0526094c13581371b46013611283d907da1b743174045813a0fb2017c00d016a026c0174037801a04dc149803708723752017c43905390036026802f001a08640c88213008a04da030c11d048501160ce8045220d013600681190432084c0eb4037809a4314051402f8c5200341098211043206442328137004e199c0cc84ef108e21ac362867d03860d6c0e5401d825e094c09f401582e64314061400d801a003c09b8585033a0054013804f003a18c4046825703de068c0ab814f0a2e00da00ec015001a003c095804f004e00740a7873906b6085401787e901660824622402f86b61ce410a802f02d247c406c821d04160b2c7a98d82805f01d404087e8803b003c09b8585002a16cc0d18e0d0a0a11c40818132801b003400e81d7008a043c016401d81c2005400d801d021e044c10d812f03ca09a4030401d81a20074097400d804e02ec00a800d0036034c0848089009e248c06a810b024e0c5c1e980b30162032c105802302f600ba069c12301a30074015808d01ea345a006c13703ae01140f1800d0197042408a804f12460c5c122828502d102ee06e80bb004e0d647f39133257e146c0a180a501a2019205dc0dd03ae02cc058802701430d640d782011149019e0f781b0802b019c53685f50cbe18a400481ff004e013c00a867312ca003c36b801b03b606640ce857b0a56032c37b81ad0d1a0344016401580ce0024027802714da174c33686510142161400a803f008e24c200ac13503fe29b42fa822f051a036406989730029028609b80a1008a0902050c199090e06cc05d40098bea0784339816d0011019e13780a1016202cc29881530bf608ec11c820f045e02fc013812700ce00847fb8675029605ec138812282f705ec01b88d104c905ee0ce8099018a076c0f487af1e0202a411481988297009c2988185055a0ccc15282c30046052c06c86df1ea6067c0bd80a880cf028405980bf045e17ec107823902a602c400d842b087a04dc33382751752019c08780e1042d019e05080b30162054c2fd8239041e08bc05f801b085610f413a8137024e0314013853100ce0a2430b835906b604ec04c81db0fb2069476c4275826e199c09380c5004e14c45a28325111e067417f80a907a6008c06c861e814314c4747844719e2095411d8f83008e000c01380a104e3036413e8215004509be00f804e807705cc01d83d5188903be0b68ae280b30164077426d826200aa133c6e5026d078e37281e284c717fc2fc825c84c3115c013425f9d52009a08ec11d21e907de0ed806b074604ca0f2c19908de04ca0f1c5a1026d07360fb8026837f1e04013419b80d611b409940a184aa02840014147852a053a09fc1d9028e04fa0c6c249004d03de23980f682d7049405b4159837606c2019c03300aa04dc242802a825307bc0c641279cda009a08bc35b0399043601981368207038472d41018b6a00ac24581ee81f7059418540f7891227f2079c47904a204ca076c03f016902de0c180f301da02da079c105030643140b740ed8db63d9205bc02b020205ac08180b681d31a7c14d408780d6119c099407d81be048a016c01d1a3d00ae00e8d1480531b9c09b401d805200ac00e8b95020a0a1c328843f013600b414080e904be042c03e808d010e03b2074c1f51ebd00b600e8b95020a00a407b808d010e021200ec02b005200b400e816f088210fc12b80e9011a233c1298d0501f63292074c1d904a609dc0228d0c803b431413b801b03b201f401c81e3011a021407981290039021604d80b4805b00a40c1829d007e026c016828101ee02d4046402d805a0974039c277026d00ae014802b00e602140c14073805200ac0399083021a05bc13b8121011a03dc10d80971d2d))) (q (q (ReplayFast.packedGroup 6 0x40cc80a90a5a006c055812b00d6000c00a80110266037c00681ab006a03a2008cc83108a3d54421880d1082205c23d857907fe004482a841f018219f432f81231e92097200ac0010332000c00a801b0256000c06f800d02aa06ac01a807701250006002801b015603640358003035e043433d819d02661a6c40881ef0b7602bc0ed800102fa19ac2564001800a036400181af0cf61a6c0868133003602ac0ce806b102207bc2dd80af0d4a04ac0458123012e00740f48000803b035c031401b8006003a00ac00b005500460c78b58801f00140c1816f21060412006c003040e01f2005c005001d000e005801b0006007c35240038036004400e8003000a006c1188015008e0032001c00500d6000c00381a908f601ca00ec00500360714008859b0232043c01f801d004201ac2f181490266071c7814021800a3bda00ec00500e2006e00281c50022166c55d801b0016008c8418601004202dc15e801d00ae0734571856b0179008e002800b002201940c880a3013a042c2ff86790ca2193c87a8b9b021e117c04181328037002c00281c50022166c00d90830c0219e4325801d15c60464087803f0bc609041338f03010e01ca00ec0050042180484180a3006e007481d8047075e06040ab85190e9204d40844021800a420c0488f83014600dc00e401b8322091a00cc0050392029400c40178322007a00ac11b00da08c2008c01103be0662008c0990332067406981db0e5e012c05480d902fa03147f482e3047e06b2007c06b08d204ca006c607075d002e0408075011a045405c8113023600340088237045a002c007815105e2063400b8022802333c404e80648017001408d811502260234006822b009a016403a80b90102032c044800b047608dc00890e504a9004600280b9210628ac0148b65014a2eac2c985a9041603ba006c005001a08ec116825d21060a32006c00519e243d432886790072098c01d400b8226045408d806100ba0a3c148822d02f608d4131803b0119001e00280c302e6420c15d40058016001c002801b002207640dd800b000a08cc003800d024a00ac016819908ee04cc0dc80a48017013c00282330022001c006812b03321224136800b0056049408f831701c6014c0b44005801a0a4c010848b000e005400283c3007e021402d4021802a00340108041010a00540108007000a0034149805b025a0104003800d03960942010c0070022001412e800d052600847fb80270282377c03c87550025009e0028007001a0a4c008812f1ffa021400a4005802a001c0068293002210fc0978035010a0054003800d0526004421f812f006a110409e800516d6033c53588cd173635440e9802f03ea04dc3a78026805f004400381b502e9001600a8007001a0a4c008843f025e00d42168441000a02fc018864d004f389405a40158022001c006801504ba0aec12a848b005d0056003800d002a122c013814f21ea00be14080f2804f0034245800703790046008807b000e009c1198585001a00bc0728100805f004401382330b0a08f4017818b030e068c00980fb037e080c04787f3013e064a017c233001a122c003877b00de02a2013c007001a00bc092802d014a05d401380a104c100be03d8010804f08cc003802f00190046003800d004e08cc008802f84da01cc24481988023009c08b8051004e001c04d801103fe0e741cf80d5032e06440104011802200bc04d80510b32009c003803d00860194058823b012a1104216804501dd02561198007001a03dc4b5403d804e00bc04d8233000e003401b803d01ee0f0a01ec01b020600dc11980070cfe08240a681271dfe0982008c027000e17ec2fb85f50bf2059c0b28021088e00f4008402f804e001c30b80950a6200bc3af80b6805f009c050802f0bf60192017c0950a62028408e816b04b60514017867e8137009c039408f80a2166405d850d0e2a04ea013c00d004e122c23c80f9011e026c0b68007001a03b41408251018d03b604d816d001a001c0d980c7818e03b400f408f81f205b4006848b000e111c0d383ef001a0a4c0038cf1011e000c07f828118ee1acc63c40f9801a122c00380f90382095207cc00d000e070c5b3803f0476061407c81cb812e02d20e1c007001a122c0e0ca6d037b06cc0964027800e00341498b7b16f206f45cd805b018600fc2208005004e02d20dec00702da06f415d416d8bea05b20dec09b001a001c07683c2836b07bc0da41378d5e3e2a036c06d026d0056357801481d303a409b41b984b204da0d8c6af049d06be0fd8136804f07740134083810604da04fc09f004d06a60f581368033006409b405780ae009a029c053004d006e00d8136825b1abc096406580ca04da0cfc6af03ad0246048813683270934013419183c204da0b4c169004d05b6357816c82f70994013416b8382009a0b3c37b026d0596410813682a71abc0f341519e26009a0a7c6af037900163578004829b074409b414ba0f6009a008c011004d051e78e802682873e9c013413f8d5e070a09ec6af204104ee44f802682731abc66d41358352009a093c82b004d047e95f8026823b2d5409b4117a5ee04da081c851026d03f6882802681f7367c01340f5804e409409b40ef8eee009a06cc151004d0356732802681a704dc837802681a344cc01340cd87a6009a065c547004d) (ReplayFast.packedGroup 5 0x344ff40118cfa067400780110016009404c81df0e5e3fb444a883b1eaa1ed401085a700aa01bc017817900621a6a012c00b02ee06dc07282050043003c3878745001a006c012886303590046007801903de010423287450036067400685b310c6156c34d804d0cfa017a005c01d0016003c00a8019008207bc07080108017003c005874501b203140f4801b0b021cbc81e8893112a3ac44068ea30f6a1d0c00786f70b02006c00e800b013205740158ed90c2a154420f841b07162cfc34d852709a607b40bf80f102e1004602a85b50ab60552005c0110015005e0b8802a8023003c056800f04be0314389872f029604cc00d8581004d000e0cc80170022006c010803d00063842010c011007a351a00fc01b007a00846ef40098cfa03f2002c005007a014a002c01d00120e2c01e800505fa013c184819d018a1c44474869b178a0b2400f401d807a00440238044801300f4002800f0036002411b801d0d362cfc0088e1701920604460804e8013001400e869b167e00f4004401d807a003c00d8581000a130c26881ad1c0a38745d2838d033a0044292804f06120c5c06280a90e2238b40af883b10fa2004407888b076a1d0c0da854f005a05c2004c19d0022385c0048013003a010c1cb8d7a80a708e41374005809e0b2c01e801e800300140fb800080a306c4000404d83420002012c005004901260f98000808f00140384045833e0002021c2a100010106000800502a500fe2c68000807b00141828000807704fc0004039820e000201bc001000a04e201ad267000100c64778000805f23cc000402da1ce0002014c4210001009e5b980008047290400040218526000200ec6bf0001006e3328000803311f400040178902000200ac4850001004e3188000802305d4000400f800a01aa006c0130001001e3658001800a00340008011001e005400385b10005003e0078000802b001400080a7021a066a003c001000a0484003401182420062006c00101ea02bc0068131001f0014090800e801b013c0308051001a146c05d400d86ca03d40578061039e07540b180e701f603340bd82791156083400b8194800700149808e29028a420c57140018006000404c800b81ba0342000c00500d6003409983ff000206640058579003602ac06c80c5000605840ce87110a5647440158841108608c44068f11083e09ac589400d800a081c0068001033201ac001802b08f6022403981f503f90036002806b000206642bc80d9018a000c0548c93108a1ed40ce840300d2003410380e1024500360068001033202a404c819d0006002c02482310055003600d8003001a0444068400d800a)) (q (ReplayFast.packedGroup 4 0x1c020801d003600140ce817d00190046007819d008200140be801b001b00f44374007801e026400e85810036001400081db033a03142cb812b001a132429a8583000e081433d804b015205f449380b30f82222c00881a50aa615cc01b8743081a21bc37b804f00322cfc3e581430312036c2288460802300040ed8ef90182446a003c00f003a00342c180990b02006c062819d0e22058400a80110a5e004c01180a9003e1c94439887510f61ef475181f110d61d0c003855323f1004600780330022039200fc6f709d2013a008c00f033a012402a85810376019c1c58028801b003c00e8581018a0674388869b035a00d40f78055001a00cc072804900fe0e2c0ac400d833a1c44006806901163f64054400d825207e41c588968017003c1ff8581003614bc00983b710060e2c59f86f700071c944398875105e3a8c2a587428003000c000801d0a7a003c00d8745033a014400682990d3600d402f80550075000600080a88007003c00080a9003a012c3a2800d003d00060078003001e1d14005803b033a006c000805f0d35002e005817700220084102805501ca03ac01384630ade087c0124027801605dc07285190a2e067401180c506be3ffc02740218022002c0bb802101ca03ac89c822706be0096062802303390086008874501c2) (q (ReplayFast.packedGroup 3 0x674003817d0082007401e800f000a006c4374007800a0074001800103b604ac1b28a3e8007000c00385170002076c0048147026500260cc83b50a2e003c00081db007e210440b80092061000e00380c5013205842c8819d0e22000c0068041026600440058014801b003c06280070132000c002819d076a16440fa82050032004c015804b015205f45c78f288007003c2c0801b033a1c441da809902c21644006813303ea14bc0098023006a02a434d8583003e000a006c00f00720262003c0c5013205842c8801d033a1c4400380410266003400580150072003a00ac04b002d002e007819d006a002c34d400d801e) (ReplayFast.packedGroup 0 0x1b200040ed800302b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29538 : (runProg 6 (evenMask 217) (s29538,get4 s29538 0) p29538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6695 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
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
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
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
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h62 h64 h78 h84 h87 h88 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u62 (R u30 (R u22 Z1528 22) 30) 62)
  have u32 := (R u62 (R u30 (R u22 Z1534 22) 30) 62)
  have u26 := (R u62 (R u30 (R u22 Z1537 22) 30) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29538 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5175 u14 14) u78 78) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1898 45),Z6863,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2555 113),(R Z7816 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3866,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u87 Z1190 87),(R (R Z5740 u29 29) u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2063,Z6995,Z2063,Z2063⟩,Z2793⟩,⟨⟨Z369,(R (R Z4733 u14 14) u78 78),Z369,Z369⟩,⟨(R (R (R Z1434 u20 20) u26 26) u32 32),Z6182,(R (R (R Z1434 u20 20) u26 26) u32 32),(R (R (R Z1434 u20 20) u26 26) u32 32)⟩,⟨(R u107 Z2226 107),(R Z7322 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2992⟩,⟨⟨(R Z588 u16 16),(R Z5048 u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6478 u88 88),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7511 u64 64) u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z970 84),(R (R Z5258 u29 29) u32 32),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1969,Z6904,Z1969,Z1969⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z232 65),Z4020,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1283,(R Z5782 u32 32),Z1283,Z1283⟩,⟨Z2083,Z7040,Z2083,Z2083⟩,Z2827⟩,⟨⟨(R Z403 u88 88),(R (R Z4827 u26 26) u29 29),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1505,(R Z6268 u16 16),Z1505,Z1505⟩,⟨(R u43 Z2243 43),(R Z7348 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3061⟩,⟨⟨Z616,(R (R (R Z5120 u14 14) u26 26) u78 78),Z616,Z616⟩,⟨Z1771,Z6690,Z1771,Z1771⟩,⟨(R (R Z2458 u16 16) u64 64),Z7613,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z5597 u26 26),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1989,Z6939,Z1989,Z1989⟩,(R u84 Z2670 84)⟩,⟨⟨Z300,(R (R (R Z4148 u14 14) u29 29) u78 78),Z300,Z300⟩,⟨Z1337,Z5957,Z1337,Z1337⟩,⟨Z2101,(R Z7112 u88 88),Z2101,Z2101⟩,Z2856⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4909 u14 14) u78 78),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u87 Z1600 87),Z6328,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R Z2294 u124 124),(R (R Z7391 u16 16) u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R u62 (R u30 Z3176 30) 62)⟩,⟨⟨(R Z749 u16 16),(R (R (R (R Z5138 u14 14) u29 29) u32 32) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1819 107),Z6742,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2496 49),(R (R Z7666 u64 64) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3820,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1105 22),(R Z5646 u26 26),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2047,Z6965,Z2047,Z2047⟩,(R u62 Z2742 62)⟩,⟨⟨(R u87 Z336 87),(R Z4216 u32 32),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1371,(R Z6054 u88 88),Z1371,Z1371⟩,⟨Z2200,(R Z7282 u64 64),Z2200,Z2200⟩,(R Z2889 u88 88)⟩,⟨⟨(R u43 Z531 43),(R Z4983 u26 26),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u87 Z1616 87),Z6426,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2319 109),(R Z7430 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3263⟩,⟨⟨Z813,(R (R (R Z5156 u14 14) u32 32) u78 78),Z813,Z813⟩,⟨Z1861,Z6800,Z1861,Z1861⟩,⟨(R u113 Z2518 113),(R (R Z7686 u64 64) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z923 84),(R (R (R Z5180 u14 14) u78 78) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u109 Z1925 109),Z6871,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2574,Z7833,Z2574,Z2574⟩⟩,⟨⟨(R u84 Z184 84),Z3875,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5755 u32 32),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2067,Z7016,Z2067,Z2067⟩,(R Z2810 u23 23)⟩,⟨⟨(R Z378 u16 16),(R (R Z4756 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u84 Z1441 84),(R Z6234 u16 16),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u107 Z2230 107),(R Z7328 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z2996 u124 124)⟩,⟨⟨Z592,(R (R (R Z5063 u14 14) u32 32) u78 78),Z592,Z592⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6490 u64 64) u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z7570 u88 88),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z980 87),(R Z5270 u32 32),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1975,(R Z6919 u16 16),Z1975,Z1975⟩,Z2628⟩,⟨⟨Z244,(R Z4084 u32 32),Z244,Z244⟩,⟨Z1290,Z5797,Z1290,Z1290⟩,⟨Z2087,(R Z7061 u16 16),Z2087,Z2087⟩,(R u87 Z2832 87)⟩,⟨⟨(R u1 Z414 1),Z4844,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1510,(R Z6278 u16 16),Z1510,Z1510⟩,⟨(R u43 Z2247 43),(R (R Z7361 u16 16) u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u45 Z633 45),(R (R (R (R Z5124 u14 14) u26 26) u78 78) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1776,(R Z6700 u64 64),Z1776,Z1776⟩,⟨Z2477,(R Z7622 u64 64),Z2477,Z2477⟩,Z3399⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,⟨(R u87 Z1082 87),(R (R Z5610 u26 26) u32 32),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1993,Z6943,Z1993,Z1993⟩,(R u49 Z2682 49)⟩,⟨⟨Z315,(R (R (R Z4152 u14 14) u32 32) u78 78),Z315,Z315⟩,⟨Z1347,Z6006,Z1347,Z1347⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7131,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2865 u64 64)⟩,⟨⟨Z499,(R (R Z4913 u14 14) u78 78),Z499,Z499⟩,⟨Z1604,(R Z6348 u64 64),Z1604,Z1604⟩,⟨(R u45 Z2306 45),(R (R Z7397 u16 16) u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z762,(R (R (R Z5142 u14 14) u29 29) u78 78),Z762,Z762⟩,⟨Z1833,(R Z6766 u16 16),Z1833,Z1833⟩,⟨(R u113 Z2506 113),(R (R Z7672 u64 64) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,⟨(R u30 (R u22 Z1109 22) 30),(R Z5658 u29 29),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z2051,(R Z6970 u64 64),Z2051,Z2051⟩,(R u22 Z2750 22)⟩,⟨⟨(R u87 Z345 87),(R Z4568 u32 32),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1386,Z6072,Z1386,Z1386⟩,⟨Z2204,(R Z7300 u16 16),Z2204,Z2204⟩,(R u49 Z2902 49)⟩,⟨⟨(R u107 Z548 107),(R Z4987 u26 26),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1657,Z6442,Z1657,Z1657⟩,⟨(R u109 Z2323 109),Z7449,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3310⟩,⟨⟨Z823,(R (R Z5161 u14 14) u78 78),Z823,Z823⟩,⟨Z1875,Z6813,Z1875,Z1875⟩,⟨(R u49 Z2523 49),Z7744,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,(R (R Z5186 u14 14) u78 78),Z936,Z936⟩,⟨Z1939,(R Z6880 u64 64),Z1939,Z1939⟩,⟨(R u49 Z2586 49),(R Z7839 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z189,Z3881,Z189,Z189⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5765 u32 32) u124 124),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2073,Z7023,Z2073,Z2073⟩,Z2816⟩,⟨⟨Z383,(R (R Z4760 u14 14) u78 78),Z383,Z383⟩,⟨(R u84 Z1447 84),(R Z6244 u16 16),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2235 107),(R (R Z7333 u16 16) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z602,(R (R Z5068 u14 14) u78 78),Z602,Z602⟩,⟨Z1744,Z6554,Z1744,Z1744⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7574 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1023 84),(R Z5289 u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1981,(R Z6927 u16 16),Z1981,Z1981⟩,Z2645⟩,⟨⟨Z277,(R (R (R Z4139 u14 14) u26 26) u78 78),Z277,Z277⟩,⟨Z1299,Z5818,Z1299,Z1299⟩,⟨Z2091,(R Z7070 u88 88),Z2091,Z2091⟩,Z2841⟩,⟨⟨(R u65 Z440 65),Z4868,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1516 u94 94),(R Z6288 u16 16),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2251 43),(R (R Z7382 u16 16) u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨(R u109 Z663 109),(R (R Z5129 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1781,Z6718,Z1781,Z1781⟩,⟨Z2481,(R Z7635 u88 88),Z2481,Z2481⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3771,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u22 Z1096 22),(R Z5617 u26 26),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2008,Z6948,Z2008,Z2008⟩,(R u113 Z2714 113)⟩,⟨⟨Z328,(R (R Z4166 u14 14) u78 78),Z328,Z328⟩,⟨(R Z1354 u94 94),Z6034,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2155,(R (R Z7176 u16 16) u88 88),Z2155,Z2155⟩,Z2869⟩,⟨⟨(R Z506 u78 78),(R (R Z4917 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1608,Z6386,Z1608,Z1608⟩,⟨(R u45 Z2310 45),Z7418,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3241⟩,⟨⟨Z774,(R (R (R Z5147 u14 14) u29 29) u78 78),Z774,Z774⟩,⟨Z1843,(R Z6775 u16 16),Z1843,Z1843⟩,⟨(R u113 Z2510 113),(R Z7676 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3501⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3854,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u30 (R u22 Z1113 22) 30),(R Z5667 u32 32),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z2055,(R Z6975 u88 88),Z2055,Z2055⟩,(R Z2781 u126 126)⟩,⟨⟨Z354,Z4592,Z354,Z354⟩,⟨Z1407,Z6094,Z1407,Z1407⟩,⟨(R u43 Z2213 43),(R Z7305 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u107 Z557 107),(R Z5012 u32 32),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1672 u88 88) u94 94),(R Z6462 u88 88),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u109 Z2327 109),Z7474,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3314 u126 126)⟩,⟨⟨(R Z827 u78 78),(R (R Z5166 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1884,(R Z6824 u88 88),Z1884,Z1884⟩,⟨(R u49 Z2530 49),(R Z7758 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z960 u20 20),(R Z5235 u26 26),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1962,Z6891,Z1962,Z1962⟩,⟨(R u113 Z2603 113),(R Z7847 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3885,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z5773 u32 32),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨Z2079,Z7031,Z2079,Z2079⟩,(R u87 Z2820 87)⟩,⟨⟨Z394,(R (R Z4764 u14 14) u78 78),Z394,Z394⟩,⟨(R u84 Z1456 84),(R Z6252 u16 16),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u107 Z2239 107),(R (R Z7339 u16 16) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z612,(R (R (R (R Z5116 u14 14) u26 26) u29 29) u78 78),Z612,Z612⟩,⟨Z1756,Z6653,Z1756,Z1756⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7591,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1030 84),(R Z5591 u26 26),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1985,Z6933,Z1985,Z1985⟩,(R u84 Z2661 84)⟩,⟨⟨(R Z296 u86 86),(R (R Z4143 u14 14) u78 78),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1305,(R Z5836 u124 124),Z1305,Z1305⟩,⟨Z2095,Z7105,Z2095,Z2095⟩,Z2847⟩,⟨⟨Z463,Z4879,Z463,Z463⟩,⟨Z1591,(R Z6301 u88 88),Z1591,Z1591⟩,⟨(R u107 Z2272 107),(R Z7386 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3147 109)⟩,⟨⟨Z736,(R (R Z5133 u14 14) u78 78),Z736,Z736⟩,⟨(R u43 Z1802 43),(R Z6730 u64 64),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2485,(R Z7647 u88 88),Z2485,Z2485⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u30 (R u22 Z1100 22) 30),(R Z5624 u26 26),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z2021,Z6960,Z2021,Z2021⟩,(R u113 Z2725 113)⟩,⟨⟨(R u87 Z332 87),(R (R Z4176 u14 14) u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1359 u94 94),Z6044,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2178,(R Z7234 u88 88),Z2178,Z2178⟩,Z2878⟩,⟨⟨(R Z511 u78 78),(R Z4979 u26 26),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u87 Z1612 87),Z6406,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2314 109),(R Z7424 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3258⟩,⟨⟨Z809,(R (R (R Z5151 u14 14) u32 32) u78 78),Z809,Z809⟩,⟨Z1853,Z6786,Z1853,Z1853⟩,⟨(R u113 Z2514 113),(R (R Z7681 u64 64) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3861,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 Z1186 87),(R (R Z5710 u29 29) u32 32),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2059,(R Z6979 u88 88),Z2059,Z2059⟩,(R (R Z2785 u86 86) u126 126)⟩,⟨⟨Z360,Z4624,Z360,Z360⟩,⟨Z1411,Z6118,Z1411,Z1411⟩,⟨(R u43 Z2222 43),(R Z7315 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u62 Z2947 62)⟩,⟨⟨Z573,(R (R Z5018 u32 32) u124 124),Z573,Z573⟩,⟨(R Z1676 u88 88),(R Z6470 u88 88),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u45 Z2331 45),Z7484,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5171 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1888,Z6842,Z1888,Z1888⟩,⟨(R u113 Z2551 113),Z7797,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3653,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5177 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1913,(R Z6868 u64 64),Z1913,Z1913⟩,⟨(R u113 Z2556 113),(R Z7826 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3868,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1191 87),(R Z5746 u29 29),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2064,Z6997,Z2064,Z2064⟩,Z2795⟩,⟨⟨Z372,(R Z4738 u26 26),Z372,Z372⟩,⟨(R (R (R Z1435 u20 20) u26 26) u32 32),(R Z6186 u88 88),(R (R (R Z1435 u20 20) u26 26) u32 32),(R (R (R Z1435 u20 20) u26 26) u32 32)⟩,⟨(R u107 Z2227 107),(R Z7325 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z589,(R (R (R Z5060 u14 14) u26 26) u78 78),Z589,Z589⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6480 u88 88),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2356 109),Z7527,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z971 84),(R Z5263 u29 29),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1970,(R Z6905 u88 88),Z1970,Z1970⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z233 65),Z4036,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1284,Z5789,Z1284,Z1284⟩,⟨Z2084,(R Z7041 u88 88),Z2084,Z2084⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z404 u88 88),(R Z4834 u26 26),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1506,(R Z6270 u16 16),Z1506,Z1506⟩,⟨(R u43 Z2244 43),(R Z7354 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3067⟩,⟨⟨Z617,(R (R (R Z5121 u14 14) u26 26) u78 78),Z617,Z617⟩,⟨Z1772,Z6694,Z1772,Z1772⟩,⟨(R (R Z2459 u16 16) u64 64),Z7614,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5599 u26 26) u29 29),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1990,Z6940,Z1990,Z1990⟩,(R u84 Z2673 84)⟩,⟨⟨Z302,(R (R (R Z4149 u14 14) u32 32) u78 78),Z302,Z302⟩,⟨Z1341,Z5978,Z1341,Z1341⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7114 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2859⟩,⟨⟨Z488,(R (R (R Z4910 u14 14) u29 29) u78 78),Z488,Z488⟩,⟨Z1601,Z6334,Z1601,Z1601⟩,⟨(R u45 Z2299 45),(R Z7392 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z752,(R (R (R Z5139 u14 14) u29 29) u78 78),Z752,Z752⟩,⟨(R u107 Z1827 107),(R Z6747 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2497 49),(R Z7667 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 (R u22 Z1106 22) 30),(R Z5649 u26 26),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z2048,Z6966,Z2048,Z2048⟩,Z2746⟩,⟨⟨(R u87 Z340 87),(R Z4448 u26 26),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1383,(R Z6056 u88 88),Z1383,Z1383⟩,⟨Z2201,(R Z7291 u64 64),Z2201,Z2201⟩,(R Z2890 u88 88)⟩,⟨⟨(R u107 Z542 107),(R Z4984 u26 26),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1617,Z6430,Z1617,Z1617⟩,⟨(R u109 Z2320 109),(R Z7431 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3298⟩,⟨⟨Z820,(R (R Z5157 u14 14) u78 78),Z820,Z820⟩,⟨Z1862,(R Z6806 u88 88),Z1862,Z1862⟩,⟨(R u113 Z2519 113),(R (R Z7687 u64 64) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z924 84),(R (R Z5182 u14 14) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u109 Z1930 109),Z6872,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2576 49),Z7834,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z185,Z3876,Z185,Z185⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5756 u32 32),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2068,Z7018,Z2068,Z2068⟩,(R Z2811 u23 23)⟩,⟨⟨(R Z379 u16 16),(R (R (R Z4757 u14 14) u29 29) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1442,(R Z6236 u16 16),Z1442,Z1442⟩,⟨(R u107 Z2232 107),(R Z7329 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z2997 u126 126)⟩,⟨⟨Z593,(R (R Z5064 u14 14) u78 78),Z593,Z593⟩,⟨Z1731,(R (R Z6492 u64 64) u88 88),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7571 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1017 84),(R Z5271 u32 32),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1976,(R (R Z6920 u16 16) u88 88),Z1976,Z1976⟩,Z2633⟩,⟨⟨Z247,(R (R Z4124 u14 14) u78 78),Z247,Z247⟩,⟨Z1292,Z5798,Z1292,Z1292⟩,⟨Z2088,(R Z7062 u16 16),Z2088,Z2088⟩,(R u87 Z2833 87)⟩,⟨⟨(R u1 Z417 1),(R Z4846 u124 124),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1513 u94 94),(R Z6280 u16 16),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2248 43),(R Z7371 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5126 u14 14) u26 26) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1778,(R Z6710 u64 64),Z1778,Z1778⟩,⟨Z2478,Z7623,Z2478,Z2478⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1083 87),(R (R Z5611 u26 26) u32 32),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1994,Z6944,Z1994,Z1994⟩,(R u113 Z2708 113)⟩,⟨⟨Z318,(R (R Z4156 u14 14) u78 78),Z318,Z318⟩,⟨Z1348,Z6008,Z1348,Z1348⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7159,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2866 u64 64)⟩,⟨⟨Z500,(R (R Z4914 u14 14) u78 78),Z500,Z500⟩,⟨Z1605,Z6350,Z1605,Z1605⟩,⟨(R u45 Z2307 45),(R Z7411 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z764,(R (R (R Z5143 u14 14) u29 29) u78 78),Z764,Z764⟩,⟨Z1837,(R (R Z6767 u16 16) u88 88),Z1837,Z1837⟩,⟨(R u113 Z2507 113),(R Z7673 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3496⟩⟩,⟨⟨⟨Z146,Z3829,Z146,Z146⟩,⟨(R u30 (R u22 Z1110 22) 30),(R Z5664 u32 32),(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨Z2052,(R Z6971 u88 88),Z2052,Z2052⟩,(R u62 (R u22 Z2754 22) 62)⟩,⟨⟨(R u87 Z346 87),(R Z4572 u32 32),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1387,Z6074,Z1387,Z1387⟩,⟨Z2205,(R Z7301 u16 16),Z2205,Z2205⟩,(R u113 Z2921 113)⟩,⟨⟨(R u107 Z551 107),(R (R Z4988 u26 26) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1658,(R Z6446 u64 64),Z1658,Z1658⟩,⟨(R u109 Z2324 109),Z7468,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R Z824 u78 78),(R (R (R Z5162 u14 14) u78 78) u124 124),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1876,Z6814,Z1876,Z1876⟩,⟨(R u49 Z2524 49),(R Z7753 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3677,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z957 u20 20) u23 23),(R (R (R Z5187 u14 14) u78 78) u124 124),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1943,(R Z6883 u64 64),Z1943,Z1943⟩,⟨(R u49 Z2587 49),(R Z7841 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z194,Z3882,Z194,Z194⟩,⟨(R u22 Z1217 22),(R Z5767 u32 32),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2076,(R Z7026 u64 64),Z2076,Z2076⟩,(R u87 Z2817 87)⟩,⟨⟨Z384,(R (R Z4761 u14 14) u78 78),Z384,Z384⟩,⟨(R u84 Z1450 84),(R (R Z6245 u16 16) u88 88),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u107 Z2236 107),(R (R Z7336 u16 16) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z603,(R (R Z5069 u14 14) u78 78),Z603,Z603⟩,⟨Z1753,Z6616,Z1753,Z1753⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7575 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1024 84),(R (R Z5588 u26 26) u32 32),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1982,(R Z6928 u16 16),Z1982,Z1982⟩,(R Z2650 u20 20)⟩,⟨⟨Z286,(R (R (R Z4140 u14 14) u26 26) u78 78),Z286,Z286⟩,⟨Z1301,Z5819,Z1301,Z1301⟩,⟨Z2092,Z7076,Z2092,Z2092⟩,Z2843⟩,⟨⟨(R u65 Z449 65),Z4871,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1517 u94 94),(R (R Z6289 u16 16) u64 64),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2252 43),(R Z7383 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨(R u109 Z664 109),(R (R Z5130 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1782,(R Z6719 u88 88),Z1782,Z1782⟩,⟨Z2482,(R Z7639 u88 88),Z2482,Z2482⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u30 (R u22 Z1097 22) 30),(R Z5618 u26 26),(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨Z2017,Z6955,Z2017,Z2017⟩,(R u113 Z2718 113)⟩,⟨⟨(R u87 Z329 87),(R (R Z4168 u14 14) u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1355 u94 94),(R Z6038 u16 16),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2175,(R Z7190 u88 88),Z2175,Z2175⟩,Z2871⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4918 u14 14) u78 78) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u87 Z1609 87),(R Z6401 u88 88),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2311 45),Z7419,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3242⟩,⟨⟨Z775,(R (R (R Z5148 u14 14) u32 32) u78 78),Z775,Z775⟩,⟨Z1847,(R (R Z6778 u16 16) u64 64),Z1847,Z1847⟩,⟨(R u113 Z2511 113),(R (R Z7677 u64 64) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3503⟩⟩,⟨⟨⟨Z172,Z3858,Z172,Z172⟩,⟨(R u22 Z1114 22),(R Z5668 u32 32),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2056,(R Z6976 u88 88),Z2056,Z2056⟩,(R (R Z2782 u86 86) u126 126)⟩,⟨⟨Z356,Z4596,Z356,Z356⟩,⟨Z1408,(R Z6098 u64 64),Z1408,Z1408⟩,⟨(R u43 Z2214 43),(R (R Z7306 u16 16) u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u107 Z558 107),(R Z5013 u32 32),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1673 u88 88) u94 94),(R Z6464 u88 88),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u109 Z2328 109),Z7475,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3315 u124 124)⟩,⟨⟨Z828,(R (R Z5167 u14 14) u78 78),Z828,Z828⟩,⟨Z1885,(R Z6825 u88 88),Z1885,Z1885⟩,⟨(R u49 Z2532 49),Z7759,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3683,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 (R u84 Z967 84) 87),(R Z5242 u26 26),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1964,Z6895,Z1964,Z1964⟩,⟨(R u113 Z2604 113),(R Z7848 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3902 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1276 u26 26) u29 29),(R Z5774 u32 32),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨Z2080,Z7032,Z2080,Z2080⟩,Z2821⟩,⟨⟨Z397,(R (R (R Z4765 u14 14) u78 78) u124 124),Z397,Z397⟩,⟨(R Z1462 u124 124),(R Z6256 u16 16),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u107 Z2240 107),(R (R Z7340 u16 16) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z613,(R (R (R (R Z5117 u14 14) u26 26) u32 32) u78 78),Z613,Z613⟩,⟨Z1768,Z6658,Z1768,Z1768⟩,⟨Z2435,Z7593,Z2435,Z2435⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1031 84),(R Z5593 u26 26),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1986,(R Z6934 u88 88),Z1986,Z1986⟩,(R u84 Z2664 84)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4144 u14 14) u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1306,Z5843,Z1306,Z1306⟩,⟨Z2096,(R Z7106 u64 64),Z2096,Z2096⟩,Z2850⟩,⟨⟨Z474,Z4894,Z474,Z474⟩,⟨(R (R (R Z1593 u23 23) u29 29) u32 32),(R Z6302 u88 88),(R (R (R Z1593 u23 23) u29 29) u32 32),(R (R (R Z1593 u23 23) u29 29) u32 32)⟩,⟨(R u107 Z2273 107),(R (R Z7387 u16 16) u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z746 u16 16),(R (R Z5134 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1807,(R Z6732 u16 16),Z1807,Z1807⟩,⟨Z2486,(R Z7648 u88 88),Z2486,Z2486⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3797,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1102 22),(R Z5633 u26 26),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2043,Z6961,Z2043,Z2043⟩,(R u113 Z2726 113)⟩,⟨⟨Z333,(R (R (R Z4178 u14 14) u78 78) u124 124),Z333,Z333⟩,⟨Z1361,Z6046,Z1361,Z1361⟩,⟨Z2193,(R (R Z7237 u64 64) u88 88),Z2193,Z2193⟩,Z2880⟩,⟨⟨Z512,(R (R Z4980 u26 26) u29 29),Z512,Z512⟩,⟨(R u87 Z1613 87),Z6410,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2315 109),(R Z7427 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3260⟩,⟨⟨Z810,(R (R (R Z5152 u14 14) u32 32) u78 78),Z810,Z810⟩,⟨Z1856,Z6787,Z1856,Z1856⟩,⟨(R u113 Z2515 113),(R Z7682 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3547⟩⟩,⟨⟨⟨Z176,Z3862,Z176,Z176⟩,⟨(R u87 Z1187 87),(R (R Z5711 u29 29) u32 32),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2060,(R Z6980 u88 88),Z2060,Z2060⟩,(R (R Z2786 u86 86) u126 126)⟩,⟨⟨Z363,(R Z4640 u124 124),Z363,Z363⟩,⟨Z1412,(R Z6122 u88 88),Z1412,Z1412⟩,⟨(R u43 Z2223 43),(R Z7316 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u62 Z2957 62)⟩,⟨⟨Z579,(R Z5033 u124 124),Z579,Z579⟩,⟨(R (R Z1677 u88 88) u94 94),(R Z6472 u88 88),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7485 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5172 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1889,Z6856,Z1889,Z1889⟩,⟨(R u113 Z2552 113),Z7798,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3654,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5178 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1918 109),Z6869,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2557 113),Z7828,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z182,Z3873,Z182,Z182⟩,⟨(R u87 Z1192 87),(R (R Z5751 u29 29) u124 124),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2065,(R Z7000 u64 64),Z2065,Z2065⟩,Z2801⟩,⟨⟨(R Z374 u16 16),(R (R Z4751 u14 14) u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R (R Z1439 u20 20) u26 26) u32 32),Z6218,(R (R (R Z1439 u20 20) u26 26) u32 32),(R (R (R Z1439 u20 20) u26 26) u32 32)⟩,⟨(R u107 Z2228 107),(R Z7326 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R Z590 u16 16),(R (R Z5061 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6482 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2357 109),(R Z7567 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3325⟩⟩,⟨⟨⟨Z35,Z3696,Z35,Z35⟩,⟨(R u84 Z972 84),(R Z5268 u32 32),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1972,Z6913,Z1972,Z1972⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z237 65),(R Z4040 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1286,Z5791,Z1286,Z1286⟩,⟨Z2085,(R Z7055 u16 16),Z2085,Z2085⟩,Z2830⟩,⟨⟨(R Z405 u88 88),(R (R Z4835 u26 26) u124 124),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1507,(R Z6272 u16 16),Z1507,Z1507⟩,⟨(R u43 Z2245 43),(R Z7357 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3073 u64 64)⟩,⟨⟨Z618,(R (R (R Z5122 u14 14) u26 26) u78 78),Z618,Z618⟩,⟨Z1774,Z6695,Z1774,Z1774⟩,⟨(R (R Z2460 u16 16) u64 64),Z7618,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z5601 u26 26) u29 29),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1991,Z6941,Z1991,Z1991⟩,(R Z2675 u124 124)⟩,⟨⟨Z305,(R (R (R Z4150 u14 14) u32 32) u78 78),Z305,Z305⟩,⟨Z1342,(R Z5981 u88 88),Z1342,Z1342⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7116 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z2861 u64 64)⟩,⟨⟨Z489,(R (R (R Z4911 u14 14) u32 32) u78 78),Z489,Z489⟩,⟨Z1602,Z6336,Z1602,Z1602⟩,⟨(R u45 Z2300 45),(R Z7393 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3211⟩,⟨⟨Z755,(R (R (R Z5140 u14 14) u29 29) u78 78),Z755,Z755⟩,⟨(R u107 Z1828 107),Z6758,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2498 49),(R Z7668 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3825,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1107 22),(R (R Z5653 u29 29) u32 32),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2049,Z6967,Z2049,Z2049⟩,(R u62 Z2748 62)⟩,⟨⟨(R u87 Z342 87),(R Z4476 u32 32),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1384,Z6058,Z1384,Z1384⟩,⟨Z2202,(R Z7294 u16 16),Z2202,Z2202⟩,(R Z2891 u88 88)⟩,⟨⟨(R u107 Z545 107),(R Z4985 u26 26),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u87 Z1618 87),Z6434,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2321 109),(R Z7432 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3299⟩,⟨⟨Z821,(R (R Z5158 u14 14) u78 78),Z821,Z821⟩,⟨Z1863,Z6811,Z1863,Z1863⟩,⟨(R u113 Z2520 113),Z7693,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,(R (R Z5183 u14 14) u78 78),Z929,Z929⟩,⟨(R u109 Z1931 109),(R Z6873 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2578 49),(R Z7836 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3878,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5757 u32 32),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2069,(R Z7021 u64 64),Z2069,Z2069⟩,(R Z2812 u23 23)⟩,⟨⟨Z380,(R (R (R Z4758 u14 14) u32 32) u78 78),Z380,Z380⟩,⟨(R u84 Z1444 84),(R Z6240 u16 16),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2233 107),(R (R Z7331 u16 16) u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z596,(R (R Z5065 u14 14) u78 78),Z596,Z596⟩,⟨Z1742,Z6518,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7572 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1018 84),(R Z5272 u32 32),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1979,(R Z6922 u16 16),Z1979,Z1979⟩,Z2636⟩,⟨⟨(R u22 Z263 22),(R (R (R Z4137 u14 14) u26 26) u78 78),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1293,Z5807,Z1293,Z1293⟩,⟨Z2089,(R Z7064 u16 16),Z2089,Z2089⟩,Z2834⟩,⟨⟨(R u65 Z434 65),(R (R Z4849 u29 29) u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1514 u94 94),(R Z6284 u16 16),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2249 43),(R Z7379 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3105⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5127 u14 14) u29 29) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1779,Z6713,Z1779,Z1779⟩,⟨Z2479,(R Z7629 u64 64),Z2479,Z2479⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1084 87),(R (R Z5613 u26 26) u32 32),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1995,(R Z6945 u64 64),Z1995,Z1995⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z323 u23 23),(R (R Z4160 u14 14) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1349,Z6014,Z1349,Z1349⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7169 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2867⟩,⟨⟨Z501,(R (R Z4915 u14 14) u78 78),Z501,Z501⟩,⟨(R u87 Z1606 87),(R Z6353 u88 88),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2308 45),Z7413,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3238⟩,⟨⟨Z772,(R (R (R Z5144 u14 14) u29 29) u78 78),Z772,Z772⟩,⟨Z1838,(R Z6773 u16 16),Z1838,Z1838⟩,⟨(R u113 Z2508 113),(R Z7674 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3498⟩⟩,⟨⟨⟨Z152,Z3830,Z152,Z152⟩,⟨(R u22 Z1111 22),(R Z5665 u32 32),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2053,(R Z6972 u88 88),Z2053,Z2053⟩,Z2763⟩,⟨⟨Z348,(R (R Z4580 u32 32) u124 124),Z348,Z348⟩,⟨Z1390,Z6082,Z1390,Z1390⟩,⟨Z2206,(R Z7302 u16 16),Z2206,Z2206⟩,(R u113 Z2924 113)⟩,⟨⟨(R u107 Z554 107),(R (R Z5002 u29 29) u32 32),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1661,(R Z6450 u88 88),Z1661,Z1661⟩,⟨(R u109 Z2325 109),Z7469,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R Z825 u78 78),(R (R Z5164 u14 14) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1878,(R Z6822 u88 88),Z1878,Z1878⟩,⟨(R u49 Z2525 49),Z7754,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3679,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z958 u20 20) u23 23),(R (R Z5189 u14 14) u78 78),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1955,(R Z6885 u16 16),Z1955,Z1955⟩,⟨(R u49 Z2588 49),Z7843,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1226 u20 20) u23 23) u32 32),(R Z5769 u32 32),(R (R (R Z1226 u20 20) u23 23) u32 32),(R (R (R Z1226 u20 20) u23 23) u32 32)⟩,⟨Z2077,Z7027,Z2077,Z2077⟩,Z2818⟩,⟨⟨Z390,(R (R Z4762 u14 14) u78 78),Z390,Z390⟩,⟨Z1451,(R (R Z6246 u16 16) u88 88),Z1451,Z1451⟩,⟨(R u107 Z2237 107),(R (R Z7337 u16 16) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z608,(R (R (R Z5070 u14 14) u78 78) u124 124),Z608,Z608⟩,⟨Z1754,Z6629,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7576 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1025 84),(R Z5589 u26 26),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1983,(R Z6930 u16 16),Z1983,Z1983⟩,(R Z2651 u20 20)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4141 u14 14) u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1302,Z5828,Z1302,Z1302⟩,⟨Z2093,(R Z7095 u88 88),Z2093,Z2093⟩,Z2844⟩,⟨⟨Z455,Z4872,Z455,Z455⟩,⟨Z1518,Z6298,Z1518,Z1518⟩,⟨(R u107 Z2269 107),(R Z7384 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z665 u78 78),(R (R Z5131 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1784,Z6725,Z1784,Z1784⟩,⟨Z2483,(R Z7644 u88 88),Z2483,Z2483⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 Z1098 22),(R Z5620 u26 26),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2018,(R Z6958 u64 64),Z2018,Z2018⟩,(R u113 Z2719 113)⟩,⟨⟨Z330,(R (R Z4172 u14 14) u78 78),Z330,Z330⟩,⟨(R Z1356 u94 94),(R Z6040 u16 16),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2176,(R Z7215 u88 88),Z2176,Z2176⟩,Z2874⟩,⟨⟨(R Z508 u78 78),(R (R Z4920 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1610,(R Z6402 u88 88),Z1610,Z1610⟩,⟨(R u45 Z2312 45),Z7420,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3246⟩,⟨⟨Z776,(R (R (R Z5149 u14 14) u32 32) u78 78),Z776,Z776⟩,⟨Z1849,Z6780,Z1849,Z1849⟩,⟨(R u113 Z2512 113),(R Z7678 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3859,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u30 (R u22 Z1115 22) 30),(R Z5671 u32 32),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z2057,(R Z6977 u88 88),Z2057,Z2057⟩,(R Z2783 u86 86)⟩,⟨⟨Z357,Z4600,Z357,Z357⟩,⟨Z1409,(R Z6100 u64 64),Z1409,Z1409⟩,⟨(R u43 Z2216 43),(R Z7307 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2942⟩,⟨⟨Z559,(R Z5015 u32 32),Z559,Z559⟩,⟨(R Z1674 u94 94),(R Z6466 u88 88),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨Z2329,Z7479,Z2329,Z2329⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R Z829 u78 78),(R (R Z5168 u14 14) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1886,(R (R Z6828 u64 64) u88 88),Z1886,Z1886⟩,⟨(R u113 Z2549 113),(R Z7765 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 (R u84 Z968 84) 87),(R Z5247 u29 29),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1965,Z6897,Z1965,Z1965⟩,⟨(R u113 Z2605 113),(R Z7851 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3980 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z5776 u32 32) u124 124),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2081,(R Z7033 u64 64),Z2081,Z2081⟩,(R u87 Z2822 87)⟩,⟨⟨(R Z400 u88 88),(R (R Z4767 u14 14) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1503,(R Z6264 u16 16),Z1503,Z1503⟩,⟨(R u107 Z2241 107),(R (R Z7341 u16 16) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z614,(R (R (R Z5118 u14 14) u26 26) u78 78),Z614,Z614⟩,⟨Z1769,Z6662,Z1769,Z1769⟩,⟨(R Z2456 u64 64),Z7608,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1035 84),(R Z5594 u26 26),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1987,Z6936,Z1987,Z1987⟩,Z2666⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (R Z4145 u14 14) u29 29) u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1335,(R Z5854 u124 124),Z1335,Z1335⟩,⟨Z2099,(R Z7108 u88 88),Z2099,Z2099⟩,Z2852⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4904 u14 14) u78 78),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R (R Z1594 u23 23) u29 29) u32 32),(R Z6304 u88 88),(R (R (R Z1594 u23 23) u29 29) u32 32),(R (R (R Z1594 u23 23) u29 29) u32 32)⟩,⟨(R u107 Z2275 107),(R Z7388 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5135 u14 14) u78 78) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1815 107),Z6733,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2490 49),(R (R Z7651 u64 64) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u30 (R u22 Z1103 22) 30),(R Z5634 u26 26),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z2044,Z6963,Z2044,Z2044⟩,Z2731⟩,⟨⟨(R u87 Z334 87),(R (R (R Z4180 u14 14) u78 78) u124 124),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1362,Z6050,Z1362,Z1362⟩,⟨Z2197,(R Z7256 u64 64),Z2197,Z2197⟩,Z2883⟩,⟨⟨(R u43 Z519 43),(R (R Z4981 u26 26) u32 32),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1614,Z6420,Z1614,Z1614⟩,⟨(R u109 Z2316 109),(R Z7428 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3261⟩,⟨⟨Z811,(R (R (R Z5153 u14 14) u32 32) u78 78),Z811,Z811⟩,⟨Z1858,Z6788,Z1858,Z1858⟩,⟨(R u113 Z2516 113),(R Z7683 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3863,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 Z1188 87),(R (R (R Z5714 u29 29) u32 32) u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2061,(R (R Z6981 u64 64) u88 88),Z2061,Z2061⟩,Z2787⟩,⟨⟨Z365,(R Z4684 u124 124),Z365,Z365⟩,⟨Z1413,(R Z6170 u16 16),Z1413,Z1413⟩,⟨(R u43 Z2224 43),(R (R Z7320 u16 16) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u62 Z2958 62)⟩,⟨⟨(R Z586 u16 16),Z5042,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1678,(R Z6474 u88 88),Z1678,Z1678⟩,⟨(R u45 Z2334 45),(R Z7500 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3321⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5173 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1890,Z6857,Z1890,Z1890⟩,⟨(R u113 Z2553 113),Z7803,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3656,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z907 u20 20) u26 26),(R (R Z5179 u14 14) u78 78),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u109 Z1924 109),Z6870,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2558 113),(R Z7829 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3874,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u87 Z1193 87),(R Z5754 u32 32),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2066,Z7012,Z2066,Z2066⟩,Z2804⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4755 u14 14) u26 26) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1440,(R Z6230 u64 64),Z1440,Z1440⟩,⟨(R u107 Z2229 107),(R Z7327 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5062 u14 14) u29 29) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6486 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2360 109),(R Z7568 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z979 87),(R Z5269 u32 32),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1973,(R Z6917 u16 16),Z1973,Z1973⟩,Z2626⟩,⟨⟨(R u65 Z239 65),(R (R Z4052 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1287,Z5792,Z1287,Z1287⟩,⟨Z2086,(R (R Z7056 u16 16) u88 88),Z2086,Z2086⟩,(R u87 Z2831 87)⟩,⟨⟨(R u1 Z411 1),(R Z4837 u26 26),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1509,(R Z6274 u16 16),Z1509,Z1509⟩,⟨(R u43 Z2246 43),(R Z7358 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u45 Z631 45),(R (R (R Z5123 u14 14) u26 26) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1775,(R Z6698 u64 64),Z1775,Z1775⟩,⟨Z2476,Z7619,Z2476,Z2476⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z5604 u26 26) u29 29),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1992,Z6942,Z1992,Z1992⟩,Z2681⟩,⟨⟨Z309,(R (R (R Z4151 u14 14) u32 32) u78 78),Z309,Z309⟩,⟨Z1343,(R Z5982 u88 88),Z1343,Z1343⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7117 u64 64) u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z2864 u64 64)⟩,⟨⟨Z495,(R (R Z4912 u14 14) u78 78),Z495,Z495⟩,⟨(R u87 Z1603 87),(R Z6346 u64 64),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2301 45),(R (R Z7394 u16 16) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z758,(R (R (R Z5141 u14 14) u29 29) u78 78),Z758,Z758⟩,⟨(R u107 Z1830 107),(R Z6763 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2505 49),(R Z7669 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3467⟩⟩,⟨⟨⟨Z139,Z3826,Z139,Z139⟩,⟨(R u22 Z1108 22),(R Z5654 u29 29),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2050,Z6969,Z2050,Z2050⟩,(R u62 (R u22 Z2749 22) 62)⟩,⟨⟨(R u87 Z343 87),Z4512,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1385,Z6062,Z1385,Z1385⟩,⟨Z2203,(R (R Z7295 u16 16) u88 88),Z2203,Z2203⟩,(R Z2892 u88 88)⟩,⟨⟨(R u107 Z547 107),(R Z4986 u26 26),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1621,Z6438,Z1621,Z1621⟩,⟨(R u109 Z2322 109),(R (R Z7433 u64 64) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3300⟩,⟨⟨Z822,(R (R Z5159 u14 14) u78 78),Z822,Z822⟩,⟨Z1867,Z6812,Z1867,Z1867⟩,⟨(R u113 Z2521 113),Z7742,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3674,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z934 u86 86),(R (R (R Z5184 u14 14) u78 78) u124 124),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u109 Z1936 109),(R Z6877 u64 64),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2579 49),Z7837,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3880,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5758 u32 32) u124 124),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2072,Z7022,Z2072,Z2072⟩,Z2815⟩,⟨⟨Z381,(R (R Z4759 u14 14) u78 78),Z381,Z381⟩,⟨Z1445,(R Z6242 u16 16),Z1445,Z1445⟩,⟨(R u107 Z2234 107),(R (R Z7332 u16 16) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z597,(R (R Z5067 u14 14) u78 78),Z597,Z597⟩,⟨Z1743,Z6545,Z1743,Z1743⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7573 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1019 84),(R (R Z5274 u32 32) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1980,(R Z6926 u16 16),Z1980,Z1980⟩,Z2639⟩,⟨⟨(R Z269 u14 14),(R (R (R Z4138 u14 14) u26 26) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1296,(R Z5815 u124 124),Z1296,Z1296⟩,⟨Z2090,(R (R Z7067 u16 16) u64 64),Z2090,Z2090⟩,Z2840⟩,⟨⟨(R u65 Z437 65),(R (R Z4865 u32 32) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1515 u94 94),(R Z6286 u16 16),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2250 43),(R Z7381 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5128 u14 14) u32 32) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1780,(R Z6715 u16 16),Z1780,Z1780⟩,⟨Z2480,(R Z7631 u64 64),Z2480,Z2480⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1093 u86 86),(R (R (R Z5614 u26 26) u32 32) u124 124),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2006,(R Z6947 u88 88),Z2006,Z2006⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z324 u23 23),(R (R Z4164 u14 14) u78 78),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1353,Z6030,Z1353,Z1353⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7173 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2868⟩,⟨⟨Z505,(R (R Z4916 u14 14) u78 78),Z505,Z505⟩,⟨(R u87 Z1607 87),(R Z6354 u88 88),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2309 45),Z7417,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3239⟩,⟨⟨Z773,(R (R (R (R Z5145 u14 14) u29 29) u78 78) u124 124),Z773,Z773⟩,⟨Z1840,(R Z6774 u16 16),Z1840,Z1840⟩,⟨(R u113 Z2509 113),(R Z7675 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3500⟩⟩,⟨⟨⟨Z159,Z3831,Z159,Z159⟩,⟨(R u30 (R u22 Z1112 22) 30),(R Z5666 u32 32),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z2054,(R Z6974 u88 88),Z2054,Z2054⟩,Z2772⟩,⟨⟨Z353,(R Z4588 u32 32),Z353,Z353⟩,⟨Z1397,Z6086,Z1397,Z1397⟩,⟨(R u43 Z2212 43),(R Z7303 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u107 Z556 107),(R Z5007 u29 29),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1670,(R Z6454 u88 88),Z1670,Z1670⟩,⟨(R u109 Z2326 109),Z7470,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R Z826 u78 78),(R (R Z5165 u14 14) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1879,(R Z6823 u88 88),Z1879,Z1879⟩,⟨(R u49 Z2528 49),Z7755,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R (R (R Z5191 u14 14) u78 78) u124 124),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1959,(R Z6889 u88 88),Z1959,Z1959⟩,⟨(R u113 Z2602 113),(R Z7845 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,(R Z5770 u32 32),Z1254,Z1254⟩,⟨Z2078,(R Z7030 u64 64),Z2078,Z2078⟩,Z2819⟩,⟨⟨Z392,(R (R Z4763 u14 14) u78 78),Z392,Z392⟩,⟨(R u84 Z1453 84),(R (R Z6248 u16 16) u88 88),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u107 Z2238 107),(R (R Z7338 u16 16) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3041 107)⟩,⟨⟨Z609,(R (R (R Z5115 u14 14) u26 26) u78 78),Z609,Z609⟩,⟨Z1755,(R Z6650 u64 64),Z1755,Z1755⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7577 u64 64) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1029 84),(R Z5590 u26 26),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1984,(R (R Z6931 u16 16) u64 64),Z1984,Z1984⟩,Z2660⟩,⟨⟨(R Z295 u78 78),(R (R Z4142 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1304,(R Z5829 u124 124),Z1304,Z1304⟩,⟨Z2094,Z7100,Z2094,Z2094⟩,Z2846⟩,⟨⟨Z459,Z4878,Z459,Z459⟩,⟨Z1572,Z6300,Z1572,Z1572⟩,⟨(R u107 Z2270 107),(R Z7385 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z724,(R (R Z5132 u14 14) u78 78),Z724,Z724⟩,⟨(R u43 Z1789 43),Z6727,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2484,(R Z7646 u88 88),Z2484,Z2484⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1099 22),(R (R Z5622 u26 26) u124 124),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2020,(R Z6959 u88 88),Z2020,Z2020⟩,(R u113 Z2720 113)⟩,⟨⟨Z331,(R (R Z4174 u14 14) u78 78),Z331,Z331⟩,⟨(R Z1358 u94 94),Z6042,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2177,Z7223,Z2177,Z2177⟩,Z2877⟩,⟨⟨(R Z510 u78 78),(R Z4927 u32 32),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1611,(R Z6404 u88 88),Z1611,Z1611⟩,⟨(R u109 Z2313 109),(R Z7422 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3252⟩,⟨⟨Z808,(R (R (R Z5150 u14 14) u32 32) u78 78),Z808,Z808⟩,⟨Z1850,(R Z6781 u88 88),Z1850,Z1850⟩,⟨(R u113 Z2513 113),(R Z7679 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3506⟩⟩,⟨⟨⟨Z174,Z3860,Z174,Z174⟩,⟨(R u87 Z1185 87),(R (R Z5708 u29 29) u32 32),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2058,(R Z6978 u88 88),Z2058,Z2058⟩,(R (R Z2784 u86 86) u126 126)⟩,⟨⟨Z359,(R Z4612 u124 124),Z359,Z359⟩,⟨Z1410,(R Z6108 u16 16),Z1410,Z1410⟩,⟨(R u43 Z2219 43),(R (R Z7308 u16 16) u88 88),(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z2946⟩,⟨⟨Z565,(R Z5017 u32 32),Z565,Z565⟩,⟨(R (R Z1675 u88 88) u94 94),(R Z6469 u88 88),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u45 Z2330 45),Z7483,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3317⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5169 u14 14) u78 78) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1887,Z6833,Z1887,Z1887⟩,⟨(R u113 Z2550 113),(R Z7768 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3686,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 (R u84 Z969 84) 87),(R Z5248 u32 32),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1967,(R Z6900 u64 64),Z1967,Z1967⟩,⟨(R u113 Z2613 113),(R Z7852 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4016,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1281,(R Z5778 u32 32),Z1281,Z1281⟩,⟨Z2082,(R Z7036 u64 64),Z2082,Z2082⟩,(R u87 Z2823 87)⟩,⟨⟨(R Z402 u88 88),(R Z4826 u26 26),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1504,(R Z6266 u16 16),Z1504,Z1504⟩,⟨Z2242,(R (R (R Z7342 u16 16) u64 64) u88 88),Z2242,Z2242⟩,(R Z3047 u124 124)⟩,⟨⟨Z615,(R (R (R Z5119 u14 14) u26 26) u78 78),Z615,Z615⟩,⟨Z1770,Z6677,Z1770,Z1770⟩,⟨(R Z2457 u16 16),Z7612,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z5595 u26 26) u124 124),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1988,Z6938,Z1988,Z1988⟩,(R u84 Z2667 84)⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (R Z4146 u14 14) u29 29) u78 78),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1336,(R Z5861 u124 124),Z1336,Z1336⟩,⟨Z2100,(R Z7111 u88 88),Z2100,Z2100⟩,Z2853⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (R Z4908 u14 14) u26 26) u78 78),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1599,Z6320,Z1599,Z1599⟩,⟨(R u107 Z2277 107),(R Z7389 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z748 u16 16),(R (R Z5137 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1818 107),(R Z6736 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2495 49),(R Z7663 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u30 (R u22 Z1104 22) 30),(R Z5637 u26 26),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z2046,Z6964,Z2046,Z2046⟩,Z2734⟩,⟨⟨Z335,(R (R Z4188 u14 14) u78 78),Z335,Z335⟩,⟨Z1365,Z6052,Z1365,Z1365⟩,⟨Z2198,Z7279,Z2198,Z2198⟩,(R Z2888 u88 88)⟩,⟨⟨(R u43 Z522 43),(R Z4982 u26 26),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u87 Z1615 87),Z6422,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2317 109),(R Z7429 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3262⟩,⟨⟨Z812,(R (R (R (R Z5154 u14 14) u32 32) u78 78) u124 124),Z812,Z812⟩,⟨Z1859,Z6789,Z1859,Z1859⟩,⟨(R u113 Z2517 113),(R (R Z7684 u64 64) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3555⟩⟩,⟨⟨⟨Z178,Z3864,Z178,Z178⟩,⟨(R u87 Z1189 87),(R (R Z5716 u29 29) u32 32),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2062,Z6988,Z2062,Z2062⟩,Z2790⟩,⟨⟨Z366,Z4692,Z366,Z366⟩,⟨Z1423,(R Z6172 u16 16),Z1423,Z1423⟩,⟨(R u43 Z2225 43),(R Z7321 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2982⟩,⟨⟨(R Z587 u16 16),(R Z5044 u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6476 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7508 u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3322⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5174 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1892 45),Z6858,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2554 113),(R Z7807 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29538 ok29538)
