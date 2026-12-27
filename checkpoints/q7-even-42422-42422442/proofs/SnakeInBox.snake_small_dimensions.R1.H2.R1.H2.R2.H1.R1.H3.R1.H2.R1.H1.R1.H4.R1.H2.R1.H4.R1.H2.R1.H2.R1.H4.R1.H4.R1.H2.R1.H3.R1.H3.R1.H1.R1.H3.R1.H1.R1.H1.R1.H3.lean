import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s31051 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 57349) (lf 57349)) (node (lf 810742502000967812) (lf 139647641436176) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 565315) (lf 112163071557696) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 9003056020057410568204) (lf 15638241477) (lf 15638241477))) (node (node (lf 79791760605869320014209030) (lf 3178813) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 34637770711055) (lf 105557411610652) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772278987) (lf 122605076414478) (lf 15772278987) (lf 15772278987)) (node (lf 15906676941) (lf 936830091722686484) (lf 15906676941) (lf 15906676941))) (node (node (lf 9346855575561) (lf 3195253) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098981675319459988) (lf 9150539910550412492830) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1745107) (lf 1153044112099770418) (lf 1745107) (lf 1745107)) (node (lf 139104933028021) (lf 9445669804630327558180) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12282159239) (lf 13087719478) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 16644407416) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810635) (lf 7674593206973476683784) (lf 1810635) (lf 1810635)) (node (lf 70926889558125) (lf 7674692309255023198258) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1335435) (lf 3391773) (lf 1335435) (lf 1335435)) (node (lf 126456052375714) (lf 1116976278524985368) (lf 126456052375714) (lf 126456052375714)) (node (lf 125908377247941) (lf 116561923440716) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 6936741461720796839950) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033271307) (lf 3408201) (lf 5033271307) (lf 5033271307)) (node (lf 92484965266054652776169490) (lf 927847081589604380) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 130306155323589) (lf 1153037513016737812) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718443) (lf 8781695095570539806740) (lf 17114718443) (lf 17114718443))) (node (node (lf 114908697043081) (lf 3506557) (lf 114908697043081) (lf 114908697043081)) (node (lf 855784546461073558) (lf 12080021544) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8117540287063797563540) (lf 1098981670956720188) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523800631) (lf 1098969576328593446) (lf 8523800631) (lf 8523800631))) (node (node (lf 3959660571) (lf 17046986878) (lf 3959660571) (lf 3959660571)) (node (lf 138551351550124) (lf 927847081589604398) (lf 138551351550124) (lf 138551351550124)) (node (lf 6241820701) (lf 1152996279987929096) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513899808129212) (lf 1071960072789655608) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 9463472261) (lf 3260711) (lf 9463472261) (lf 9463472261)) (node (lf 10920940896786378440712) (lf 1134990677303050264) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1646665) (lf 1004380791356112904) (lf 1646665) (lf 1646665)) (node (lf 16712016103) (lf 9445588727742406836238) (lf 16712016103) (lf 16712016103))) (node (node (lf 9887797105876965343236) (lf 3424597) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538661834773) (lf 864777994169024542) (lf 33538661834773) (lf 33538661834773)) (node (lf 100949364644900102929465358) (lf 950362886608748582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941713) (lf 7231889378995314442276) (lf 1941713) (lf 1941713))) (node (node (lf 46731190542357) (lf 10939924496) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542185) (lf 1117002666804314152) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777863) (lf 1062965524495695952) (lf 1777863) (lf 1777863)) (node (lf 66528305946681) (lf 801734195918815274) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 999903581552459926) (lf 86871082516496) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216705591) (lf 7822284277342989189172) (lf 69823216705591) (lf 69823216705591)) (node (lf 827459) (lf 9445669789237164769288) (lf 827459) (lf 827459)) (node (lf 9445881521099734106334) (lf 8781505966376422457404) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10134560903) (lf 3375413) (lf 10134560903) (lf 10134560903)) (node (lf 11611234445) (lf 1116979577059786780) (lf 11611234445) (lf 11611234445)) (node (lf 128106595131529) (lf 950340894631034892) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 9445480644649884631060) (lf 16846250155) (lf 16846250155))) (node (node (lf 25840603766799) (lf 3211625) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337364) (lf 98966650126366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535523155985) (lf 1004407181917274154) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727597867093) (lf 1044925280483213348) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7822230218758660702340) (lf 10940039198) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638710399019) (lf 864790096044884020) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973385241) (lf 6936642379230459625480) (lf 5973385241) (lf 5973385241)) (node (lf 1121531563521933528) (lf 9445615764733333897258) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 319523) (lf 819734300911386640) (lf 319523) (lf 319523)) (node (lf 1144019871287656606) (lf 9150449851752004452406) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990851) (lf 846753699786588172) (lf 1990851) (lf 1990851)) (node (lf 17249067201) (lf 8781713131959281877052) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 155659) (lf 3244301) (lf 155659) (lf 155659)) (node (lf 8412526040113556504708) (lf 864774695634042904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 9371873836529263165504) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 6124985643284297842702) (lf 15906676901) (lf 15906676901))) (node (node (lf 84122371432581) (lf 3350935) (lf 84122371432581) (lf 84122371432581)) (node (lf 11142112669538808283150) (lf 864790088797028380) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162635) (lf 1004417075643023374) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127590605) (lf 7674692292762348781588) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361898505) (lf 3375481) (lf 44531361898505) (lf 44531361898505)) (node (lf 34638441930791) (lf 139648580960286) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 116011227922488) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 8781713118765142343716) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3825410057) (lf 12886237248) (lf 3825410057) (lf 3825410057)) (node (lf 68723570810909) (lf 864790088797028398) (lf 68723570810909) (lf 68723570810909)) (node (lf 2056415) (lf 6936741458422261956616) (lf 2056415) (lf 2056415)) (node (lf 114852675792889672658288700) (lf 9445579740334361378866) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7158066364012550996100) (lf 3473695) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 11543969816) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 116562057658446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 846754799298215950) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3293515) (lf 11476770955) (lf 11476770955)) (node (lf 133602945179827) (lf 918844280247222300) (lf 133602945179827) (lf 133602945179827)) (node (lf 130305886822541) (lf 122606552809508) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718415) (lf 6272640672762163413028) (lf 17114718415) (lf 17114718415))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 1107989974220062870) (lf 12214255656) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 974937) (lf 1153037515701092412) (lf 974937) (lf 974937)) (node (lf 16712130743) (lf 7674692302657953431590) (lf 16712130743) (lf 16712130743))) (node (node (lf 86871821664394) (lf 83572547584016) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356244535) (lf 1144019866924613678) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 8560136001704948105224) (lf 14832804045) (lf 14832804045)) (node (lf 70927023726655) (lf 1153025966801928248) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 10000375941) (lf 3457321) (lf 10000375941) (lf 10000375941)) (node (lf 10994520702000933650442) (lf 112160387203096) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57729796874249) (lf 122604673761288) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016073) (lf 9445795893325266255886) (lf 16712016073) (lf 16712016073))) (node (node (lf 112709673787531) (lf 3359063) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987412501) (lf 94568603664414) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858267791) (lf 1004410480183771174) (lf 114912858267791) (lf 114912858267791)) (node (lf 2105553) (lf 8781415881189735350308) (lf 2105553) (lf 2105553))) (node (node (lf 83417800140907063963435012) (lf 89620398587928) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279119913) (lf 16643981352) (lf 66524279119913) (lf 66524279119913)) (node (lf 2023635) (lf 1153051261139943532) (lf 2023635) (lf 2023635)) (node (lf 113643749955258445950812216) (lf 846770192461004842) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 2080612377) (lf 927820693310341136) (lf 2080612377) (lf 2080612377)) (node (lf 34638307647519) (lf 9298077846437966217268) (lf 34638307647519) (lf 34638307647519)) (node (lf 106994141370981130044981282) (lf 9445831918823750402056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9408965512754617893054) (lf 8560172059089269456956) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 11208351879) (lf 11208351879)) (node (lf 15906218149) (lf 109955994943516) (lf 15906218149) (lf 15906218149)) (node (lf 7969930299079227113608) (lf 116007872430092) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792478797) (lf 8707628896098669903892) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 81605370723237347941498886) (lf 3178861) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 99517816152213) (lf 9371765731446508404766) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912858317001) (lf 1044957720505810986) (lf 114912858317001) (lf 114912858317001)) (node (lf 68727329169461) (lf 7231970443788607258660) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3691192343) (lf 112161730093132) (lf 3691192343) (lf 3691192343)) (node (lf 34638576115755) (lf 12215222326) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 6272631650169745866760) (lf 16711885013) (lf 16711885013)) (node (lf 8523849851) (lf 8707908131370195288106) (lf 8523849851) (lf 8523849851))) (node (node (lf 1368227) (lf 7527136352371890192400) (lf 1368227) (lf 1368227)) (node (lf 4362592317) (lf 136351656640566) (lf 4362592317) (lf 4362592317)) (node (lf 7315726437) (lf 1062926485121597452) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 9445831947411052724284) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 86871619387416) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412128261) (lf 136352327729216) (lf 46734412128261) (lf 46734412128261)) (node (lf 9003074085041038983332) (lf 6936714440123032567822) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379382255801213173892) (lf 3522881) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417361) (lf 100059450884124) (lf 1417361) (lf 1417361)) (node (lf 44535388872717) (lf 1099000914155307022) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 9445579723841686962196) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 3473785) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407757334) (lf 112161729380392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762089264516544363790356) (lf 129756532932664) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298276040563618513076) (lf 6936741474914936373286) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 84122707067016) (lf 13691805772) (lf 84122707067016) (lf 84122707067016)) (node (lf 11658900736126696718364) (lf 12214255662) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1728667) (lf 6936777487219280986120) (lf 1728667) (lf 1728667)) (node (lf 139105067245757) (lf 9003056040948131495986) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999399) (lf 98966247473176) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198343) (lf 136353669906516) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 7010609502809062080526) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624270987) (lf 3408207) (lf 13624270987) (lf 13624270987)) (node (lf 1089970077883973778) (lf 1135019264605519900) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8707854109071898132620) (lf 1044957720103157796) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248936169) (lf 7231871364596804927524) (lf 17248936169) (lf 17248936169))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 900825483422728232) (lf 31339772813337) (lf 31339772813337)) (node (lf 679959) (lf 1062972120357503038) (lf 679959) (lf 679959)) (node (lf 17114783927) (lf 9002857875967457067046) (lf 17114783927) (lf 17114783927))) (node (node (lf 33537050976269) (lf 864770297587531792) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738356211759) (lf 17046683694) (lf 35738356211759) (lf 35738356211759)) (node (lf 1040479) (lf 9445579717244617195528) (lf 1040479) (lf 1040479)) (node (lf 115457101795695841518534718) (lf 1098992666072973368) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221666949) (lf 3309867) (lf 13221666949) (lf 13221666949)) (node (lf 129204227498123) (lf 138548666662936) (lf 129204227498123) (lf 129204227498123)) (node (lf 128106595147973) (lf 950373879711924232) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742763) (lf 7010501419716539875348) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552835717) (lf 3391835) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638464533) (lf 1144008873956327454) (lf 31339638464533) (lf 31339638464533)) (node (lf 131405532684431) (lf 1062972118746890278) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 6936777502612443775012) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190675) (lf 13087473688) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524816023577) (lf 1144050653250650152) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826967) (lf 7674476113383164837896) (lf 1826967) (lf 1826967)) (node (lf 141303956300021) (lf 7010609518202224869418) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 4362330137) (lf 1143993478645350416) (lf 4362330137) (lf 4362330137)) (node (lf 96111964126363120197550110) (lf 139650057355316) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876163) (lf 9445399575458545303564) (lf 1876163) (lf 1876163)) (node (lf 70927023808577) (lf 8560226102284798001212) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1122313) (lf 3506487) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 138546786926620) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443753096) (lf 1004407179904008204) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429788191944845590604) (lf 6936777493816350752788) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 113810124955787) (lf 3342701) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702859460773) (lf 10603675678) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448465) (lf 1098994318964588586) (lf 14027448465) (lf 14027448465)) (node (lf 112434676557187076642734132) (lf 8781496945983028166692) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10268893331) (lf 1597612) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 12886310976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711884953) (lf 7010501413119470108680) (lf 16711884953) (lf 16711884953)) (node (lf 8255332411) (lf 846774590507515954) (lf 8255332411) (lf 8255332411))) (node (node (lf 10773132748219717271556) (lf 9298023783451228373008) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8657575997) (lf 12885426234) (lf 8657575997) (lf 8657575997)) (node (lf 7852630117) (lf 7674692288364302270476) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 9445804930211334963268) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3227925) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 864774695634141208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 112163608428616) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 6936723447322287325198) (lf 7449927719) (lf 7449927719))) (node (node (lf 900803498022609028) (lf 3227973) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 32439284441139) (lf 105557411708956) (lf 32439284441139) (lf 32439284441139)) (node (lf 100344827939109294114947140) (lf 1004407180440879124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503584176538450182190) (lf 8707800032884510294036) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 9731956873) (lf 3375485) (lf 9731956873) (lf 9731956873)) (node (lf 135802505322675) (lf 109955994992680) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704738771093) (lf 1004407183125233724) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298276040562678857908) (lf 846767993437749286) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 118757524684936) (lf 16644333688) (lf 118757524684936) (lf 118757524684936)) (node (lf 139100905971885) (lf 475182) (lf 139100905971885) (lf 139100905971885)) (node (lf 9224371956932425629850) (lf 855758700152291336) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104664395965) (lf 882808885621522488) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 100065759117336) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503843527) (lf 139654620758136) (lf 15503843527) (lf 15503843527)) (node (lf 13282196222757368004648) (lf 8707709957593427836942) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1155085) (lf 3211601) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 16643981340) (lf 31339638579237) (lf 31339638579237)) (node (lf 61028331806735) (lf 950352991003951142) (lf 61028331806735) (lf 61028331806735)) (node (lf 1958097) (lf 9445480653445977653284) (lf 1958097) (lf 1958097))) (node (node (lf 12013756563) (lf 878285499884830736) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 1116998268757737512) (lf 66524816023607) (lf 66524816023607)) (node (lf 974871) (lf 950373883738456132) (lf 974871) (lf 974871)) (node (lf 66528440393785) (lf 8707800042780114944038) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 86441664369572064459407374) (lf 9663905808) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956079) (lf 9150404814656219037748) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826975) (lf 8560226073697495678984) (lf 1826975) (lf 1826975)) (node (lf 141304358887615) (lf 1099008059235991608) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1006706695) (lf 3457327) (lf 1006706695) (lf 1006706695)) (node (lf 1053936882281627786) (lf 86865311154204) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119311039013061) (lf 1062972116733624328) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726059) (lf 6272640663966070390804) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891648401546) (lf 3514795) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64325524299813) (lf 10603577374) (lf 64325524299813) (lf 64325524299813)) (node (lf 8781650092566125265038) (lf 116009885696042) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880243) (lf 9445534696641506197540) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136316053) (lf 1335324) (lf 117110136316053) (lf 117110136316053)) (node (lf 94300641436780481776877592) (lf 113261241024558) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 9076798002143725928598) (lf 8559928836122088685576) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641238745) (lf 8707709972986590625834) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 4362313745) (lf 864770297587679248) (lf 4362313745) (lf 4362313745)) (node (lf 140200551833759) (lf 1116992771199549494) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892515) (lf 9445480640251838119948) (lf 1892515) (lf 1892515)) (node (lf 17249067261) (lf 9445669817824467091516) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 40134926082057) (lf 3391803) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049810471) (lf 116559775957020) (lf 61026049810471) (lf 61026049810471)) (node (lf 99740291179273090748661770) (lf 1004392886386851854) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726061) (lf 9445534687845413175316) (lf 15906726061) (lf 15906726061))) (node (node (lf 927828394321764490) (lf 3285391) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1098981675319574692) (lf 9371810767442782191646) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14027399313) (lf 950363986925699122) (lf 14027399313) (lf 14027399313)) (node (lf 139104664576213) (lf 8781532974780047196196) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671546515) (lf 12080930868) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026781) (lf 13825835086) (lf 35738222026781) (lf 35738222026781)) (node (lf 1007643) (lf 9002749773083725561864) (lf 1007643) (lf 1007643)) (node (lf 16980599019) (lf 1062947375842525234) (lf 16980599019) (lf 16980599019))) (node (node (lf 10773348927598900822020) (lf 113259361976336) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197744829) (lf 16643981370) (lf 141300197744829) (lf 141300197744829)) (node (lf 7852564517) (lf 9445579719443640451084) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 9445804936808404729936) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3326217) (lf 90117) (lf 90117)) (node (lf 1026919682631049378) (lf 83565568294936) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 614467) (lf 9298077853035035983936) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 9445777877827245113356) (lf 15638241445) (lf 15638241445))) (node (node (lf 79791760605869320014209028) (lf 3195197) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 61027123585063) (lf 113254932529180) (lf 61027123585063) (lf 61027123585063)) (node (lf 13893197963) (lf 950362884998135822) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 1044916484390191124) (lf 16980484301) (lf 16980484301))) (node (node (lf 1140973581) (lf 3228021) (lf 1140973581) (lf 1140973581)) (node (lf 1499191) (lf 9298113863140357341214) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 103359663538232) (lf 1728707) (lf 1728707)) (node (lf 136905641205973) (lf 8781695104366632828964) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1253401) (lf 1335354) (lf 1253401) (lf 1253401)) (node (lf 35738221977629) (lf 16912842876) (lf 35738221977629) (lf 35738221977629)) (node (lf 2056413) (lf 8560036922513145774088) (lf 2056413) (lf 2056413)) (node (lf 70926889558077) (lf 8707709977384637136946) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1597579) (lf 3490077) (lf 1597579) (lf 1597579)) (node (lf 126455045701766) (lf 810742501127651352) (lf 126455045701766) (lf 126455045701766)) (node (lf 117111747289221) (lf 136353133035596) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257863) (lf 801718802756026382) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885804043) (lf 3424585) (lf 2885804043) (lf 2885804043)) (node (lf 92487031319406406334308386) (lf 12885426204) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912724033677) (lf 1004393987374891044) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943823) (lf 8781713109969049321492) (lf 16040943823) (lf 16040943823))) (node (node (lf 14026940557) (lf 3539325) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974220161190) (lf 1116991671687872552) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003002018649834406036) (lf 1098994320172548156) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130803) (lf 1153012772662345766) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959676955) (lf 17047249022) (lf 3959676955) (lf 3959676955)) (node (lf 138551150149804) (lf 12885426222) (lf 138551150149804) (lf 138551150149804)) (node (lf 8389369933) (lf 7010609499510527197192) (lf 8389369933) (lf 8389369933)) (node (lf 9335178535360133824700) (lf 1098981670956531768) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 105563317338136) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 1004392885984198664) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 9445669792535699652622) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887797112474236461066) (lf 3473749) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 64325524299827) (lf 10603528222) (lf 64325524299827) (lf 64325524299827)) (node (lf 100949364644900102929432590) (lf 1004406082137194534) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248886993) (lf 7674611236765148987428) (lf 17248886993) (lf 17248886993))) (node (node (lf 29139004465157) (lf 9664225296) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953542169) (lf 13690830888) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023641) (lf 1153037517043269712) (lf 2023641) (lf 2023641)) (node (lf 70926621024313) (lf 6936777505910978658346) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 999903581552459918) (lf 79167924535312) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 34638576082975) (lf 105565196386356) (lf 34638576082975) (lf 34638576082975)) (node (lf 876647) (lf 9445777875628221857800) (lf 876647) (lf 876647)) (node (lf 9445881521099733975230) (lf 9002866895261339729980) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208302727) (lf 3391797) (lf 11208302727) (lf 11208302727)) (node (lf 15906218155) (lf 100059182333980) (lf 15906218155) (lf 15906218155)) (node (lf 119311039013001) (lf 950350790235832332) (lf 119311039013001) (lf 119311039013001)) (node (lf 15772246187) (lf 7231889370199221420052) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789811215) (lf 3228009) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915996995749) (lf 819741997492781086) (lf 103915996995749) (lf 103915996995749)) (node (lf 44535523123217) (lf 950367284923760682) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727597867061) (lf 1062939679261130788) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 954862087049461892) (lf 13087522846) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 33539064487979) (lf 918833291573428276) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901705) (lf 7674512142180183867400) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410315186392) (lf 8707800044979138199594) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 352291) (lf 100065222246416) (lf 352291) (lf 352291)) (node (lf 139650796011678) (lf 9298023804341949300790) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990819) (lf 882782497342423052) (lf 1990819) (lf 1990819)) (node (lf 17249050873) (lf 9003074060844199149628) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260685) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 900803493189877784) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 116561118134336) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 666610813934665742) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187370117) (lf 3375425) (lf 110511187370117) (lf 110511187370117)) (node (lf 11142328850567594819598) (lf 12080021532) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 42336231399437) (lf 1044957718626762766) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590573) (lf 8560136008302017871892) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5435957263) (lf 3408249) (lf 5435957263) (lf 5435957263)) (node (lf 93694038668630720082395158) (lf 9298275992726942973982) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610181) (lf 122608297689144) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461493) (lf 9003074047650059616292) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 84628054252196339615170568) (lf 12885450816) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11658630518499585720348) (lf 12080021550) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1826971) (lf 7674611221371986198536) (lf 1826971) (lf 1826971)) (node (lf 114852675792889672121417788) (lf 7674701316454277955634) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1089541) (lf 3490079) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 864774695634190360) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 136353267253326) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 1044913185855307790) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3375437) (lf 13624254603) (lf 13624254603)) (node (lf 819754100241744018) (lf 13422362652) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8707854109071898132676) (lf 1004406082002976804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144045712696983758) (lf 747687701855387684) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3422724115) (lf 3441023) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 1116992771199516712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729111) (lf 1153044112770859068) (lf 729111) (lf 729111)) (node (lf 17114783987) (lf 8560136018197622521894) (lf 17114783987) (lf 17114783987))) (node (node (lf 1946329101) (lf 9150269686876188377104) (lf 1946329101) (lf 1946329101)) (node (lf 35738356244527) (lf 14227767342) (lf 35738356244527) (lf 35738356244527)) (node (lf 16980353237) (lf 8707709954294892953608) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634616894) (lf 1062957271447273528) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11074117765) (lf 3162411) (lf 11074117765) (lf 11074117765)) (node (lf 10994736881380318601250) (lf 113259898847256) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 99135754527527676485877828) (lf 950362884595482632) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1117020816129425608) (lf 6567779561946705330196) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112711552835723) (lf 3424599) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538930286629) (lf 11544018974) (lf 33538930286629) (lf 33538930286629)) (node (lf 131405666967695) (lf 1004417077253636134) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153052362330144976) (lf 9002776810074652622884) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 83418980840614172431630340) (lf 819744752580083736) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279119897) (lf 16912449576) (lf 66524279119897) (lf 66524279119897)) (node (lf 1728663) (lf 1153052361456877678) (lf 1728663) (lf 1728663)) (node (lf 113643491687329514818043960) (lf 1044928579018096682) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2080612369) (lf 954842291477217296) (lf 2080612369) (lf 2080612369)) (node (lf 69823216672815) (lf 116560312827956) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892581) (lf 6936615359831718608908) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 8707746011679214305340) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 13355835527) (lf 13355835527)) (node (lf 12684992653) (lf 112155286634524) (lf 12684992653) (lf 12684992653)) (node (lf 8560226109437932765320) (lf 122604942196748) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1639378441399517284) (lf 8781415872393642328084) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 87420906365067) (lf 3195245) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322573477) (lf 864777994169171998) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027448525) (lf 1062965521945559082) (lf 14027448525) (lf 14027448525)) (node (lf 112434676557187077582389300) (lf 7674692301558441803812) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3691175955) (lf 1409059) (lf 3691175955) (lf 3691175955)) (node (lf 94902964506261946789871642) (lf 1409082) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564368537) (lf 6567779555349635563528) (lf 14564368537) (lf 14564368537)) (node (lf 8389615675) (lf 8781713122063677227050) (lf 8389615675) (lf 8389615675))) (node (node (lf 1400995) (lf 7600923328666862616592) (lf 1400995) (lf 1400995)) (node (lf 4362592313) (lf 138550679928886) (lf 4362592313) (lf 4362592313)) (node (lf 7852597349) (lf 1098955282677432332) (lf 7852597349) (lf 7852597349)) (node (lf 1157564759124410560) (lf 9445669822222513602628) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 83565971046424) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 138551351017536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 8781388847497343172622) (lf 1892455) (lf 1892455))) (node (node (lf 900799099506311300) (lf 3547567) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1581201) (lf 864791188308672540) (lf 1581201) (lf 1581201)) (node (lf 59928820162573) (lf 1153044109683851278) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438324271) (lf 9002866873271107174420) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5435957257) (lf 3539321) (lf 5435957257) (lf 5435957257)) (node (lf 93696104730988573316399126) (lf 1409064) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726248130400632852) (lf 129757338239032) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298276040563618382004) (lf 801731996895559718) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 972861642219094152) (lf 13826023502) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115557138605) (lf 1116992771199516718) (lf 106115557138605) (lf 106115557138605)) (node (lf 2056395) (lf 7674647250169005228040) (lf 2056395) (lf 2056395)) (node (lf 141304224719037) (lf 9445777898717966041138) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 9150395792063801491480) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 138552693194836) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 7231970431693979353102) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3440975) (lf 11476885643) (lf 11476885643)) (node (lf 1089971177395601554) (lf 13825064988) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8707854107422429315212) (lf 1062972118612672548) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958121) (lf 7674593222366639472676) (lf 1958121) (lf 1958121))) (node (node (lf 10403094675) (lf 3178881) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 918839882200645672) (lf 66524279136309) (lf 66524279136309)) (node (lf 778263) (lf 1071979319612260414) (lf 778263) (lf 778263)) (node (lf 16577781943) (lf 9445579733737291612198) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663780156267462668) (lf 900799095143366672) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738356211743) (lf 819754092120686644) (lf 35738356211743) (lf 35738356211743)) (node (lf 778271) (lf 7674701293364533772296) (lf 778271) (lf 778271)) (node (lf 141304358985975) (lf 1153035862406725688) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 13221798021) (lf 3326251) (lf 13221798021) (lf 13221798021)) (node (lf 94569476931722) (lf 139648178307096) (lf 94569476931722) (lf 94569476931722)) (node (lf 110514274869385) (lf 1004417075240370184) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960491) (lf 7674584206371291693076) (lf 7449960491) (lf 7449960491))) (node (node (lf 774698310208405636) (lf 3440987) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325255864357) (lf 819741997224280094) (lf 64325255864357) (lf 64325255864357)) (node (lf 8781650092566125297862) (lf 1071979318001647654) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846332147) (lf 7010564478907416199204) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108257235091) (lf 100060054863900) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524279021593) (lf 98967589650478) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023623) (lf 9445363544462503018504) (lf 2023623) (lf 2023623)) (node (lf 136905775554793) (lf 7231970447087142141994) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 4362330129) (lf 94567664042000) (lf 4362330129) (lf 4362330129)) (node (lf 106115691372703) (lf 864791188308705334) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925351) (lf 6936714439023520940044) (lf 1925351) (lf 1925351)) (node (lf 70926889590849) (lf 8707800054874742849596) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 22541666230281) (lf 3211577) (lf 22541666230281) (lf 22541666230281)) (node (lf 8707709974640019669132) (lf 11543101468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 950367282910494732) (lf 1663051) (lf 1663051)) (node (lf 1639378441399468108) (lf 7010564470111323176980) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 113810124955783) (lf 3162479) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702859460757) (lf 1116979577060016158) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027432137) (lf 1153037514493132842) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028083) (lf 9002857874867945439268) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671562903) (lf 1335342) (lf 10671562903) (lf 10671562903)) (node (lf 94905178124557991190806554) (lf 1116998272247857216) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1007709) (lf 7674584199774221926408) (lf 1007709) (lf 1007709)) (node (lf 8255266875) (lf 855781789896474674) (lf 8255266875) (lf 8255266875))) (node (node (lf 10773348927599102173218) (lf 7527172381168909221904) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8657575993) (lf 1135012667535654970) (lf 8657575993) (lf 8657575993)) (node (lf 7315693637) (lf 8560136003903971360780) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 9445777915210640457808) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 927825091356852248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713432342661) (lf 136352864600136) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798631) (lf 8707610878401625505806) (lf 7986798631) (lf 7986798631))) (node (node (lf 1138699) (lf 3293509) (lf 1138699) (lf 1138699)) (node (lf 63225878454323) (lf 475164) (lf 63225878454323) (lf 63225878454323)) (node (lf 100344237589254090412032012) (lf 950367283447365652) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503516619794991923246) (lf 8781587009179482718228) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 114908697059465) (lf 3391869) (lf 114908697059465) (lf 114908697059465)) (node (lf 100617327796375) (lf 376872) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330671253) (lf 950367286131720252) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 855775192826708006) (lf 2023543) (lf 2023543))) (node (node (lf 118757524668552) (lf 16644595832) (lf 118757524668552) (lf 118757524668552)) (node (lf 105565801316524) (lf 136347495383086) (lf 105565801316524) (lf 105565801316524)) (node (lf 1810525) (lf 936823494652919816) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 936852081955274808) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999369) (lf 9150404799263056248856) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893165191) (lf 139654889193596) (lf 13893165191) (lf 13893165191)) (node (lf 13282128667113555558440) (lf 8781496933888400261134) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42333143965709) (lf 3293521) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579221) (lf 16912449564) (lf 31339638579221) (lf 31339638579221)) (node (lf 43435743043599) (lf 1004396186532397094) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248919785) (lf 6567806592340562624548) (lf 17248919785) (lf 17248919785))) (node (node (lf 7748434236364146507923) (lf 107212047613968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 1135012667535654952) (lf 31339772715033) (lf 31339772715033)) (node (lf 103367511432038938879508502) (lf 1062965523690389572) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 70926621122665) (lf 9445669805729839185958) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 105014032031887) (lf 1134986279256293392) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823350956063) (lf 864790088797077556) (lf 69823350956063) (lf 69823350956063)) (node (lf 843877) (lf 8707800026287440527368) (lf 843877) (lf 843877)) (node (lf 140204578889919) (lf 1153051255569743928) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 2617319431) (lf 3506479) (lf 2617319431) (lf 2617319431)) (node (lf 128654337392778) (lf 864777994168942620) (lf 128654337392778) (lf 128654337392778)) (node (lf 128107132035269) (lf 1071979315988381704) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846282987) (lf 6936723450620822208532) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891447050372) (lf 3162467) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325524299797) (lf 1116979577059917854) (lf 64325524299797) (lf 64325524299797)) (node (lf 8781650092016033906830) (lf 122606955462698) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 846766893926121508) (lf 16846315699) (lf 16846315699))) (node (node (lf 810731505810817156) (lf 548892) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94300641405253634983526424) (lf 1409070) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1777753) (lf 9445372551661757775880) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 8781496949281563050026) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 4362280977) (lf 900799095143514128) (lf 4362280977) (lf 4362280977)) (node (lf 105565935550622) (lf 1135007169977466934) (lf 105565935550622) (lf 105565935550622)) (node (lf 1990891) (lf 9445498654650347634700) (lf 1990891) (lf 1990891)) (node (lf 141304359002305) (lf 8707908141265799938108) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 79790579942186610048679940) (lf 3440955) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 34637770743823) (lf 1409052) (lf 34637770743823) (lf 34637770743823)) (node (lf 13893214411) (lf 1004393985898496014) (lf 13893214411) (lf 13893214411)) (node (lf 139104127639757) (lf 846758097833099284) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 927828394321764486) (lf 3342703) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1098981675319574676) (lf 109961766567966) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 941365585509941392) (lf 1004407182454145074) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 139104664576181) (lf 8560226089090658467876) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282159251) (lf 13087703092) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 1117005968829251662) (lf 68723839311931) (lf 68723839311931)) (node (lf 104576584825608356753915930) (lf 9445471630853560107016) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816755) (lf 1098976173398360114) (lf 17114816755) (lf 17114816755))) (node (node (lf 99517413499013) (lf 116557896908816) (lf 99517413499013) (lf 99517413499013)) (node (lf 17248559295) (lf 16912449594) (lf 17248559295) (lf 17248559295)) (node (lf 6778560549) (lf 9445588726642895208460) (lf 6778560549) (lf 6778560549)) (node (lf 3514795) (lf 9445831958406169002064) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3178765) (lf 90119) (lf 90119)) (node (lf 1026915284114751620) (lf 94568200765464) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 113262583201856) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 9445795892225754628108) (lf 16443613413) (lf 16443613413))) (node (node (lf 84122371432583) (lf 3244349) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026049777679) (lf 376860) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 1004406080526581774) (lf 15772246155) (lf 15772246155)) (node (lf 16980484269) (lf 1098959680723943444) (lf 16980484269) (lf 16980484269))) (node (node (lf 44531361898509) (lf 3277173) (lf 44531361898509) (lf 44531361898509)) (node (lf 34638441930803) (lf 136350046027806) (lf 34638441930803) (lf 34638441930803)) (node (lf 1990867) (lf 116011093688376) (lf 1990867) (lf 1990867)) (node (lf 136905641205941) (lf 9003056033251550101540) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3825410069) (lf 1597498) (lf 3825410069) (lf 3825410069)) (node (lf 68723839311925) (lf 17047060606) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810587) (lf 8707610875103090622472) (lf 1810587) (lf 1810587)) (node (lf 70926889492541) (lf 8781496953679609561138) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1335443) (lf 3522845) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 94568201011224) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172896167502018) (lf 138552156323916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 6936777490517815869454) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 3457353) (lf 9597722763) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 1116998268757737500) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306960629957) (lf 950352990869733412) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 9445804903823055896596) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940553) (lf 3359103) (lf 14026940553) (lf 14026940553)) (node (lf 1107989974220161174) (lf 100059450884136) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9002984002601856041108) (lf 1098981670956818492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114800375) (lf 7010609516003201613862) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671579283) (lf 684626310076760080) (lf 10671579283) (lf 10671579283)) (node (lf 1135012671898681516) (lf 1116998268757737518) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6241755165) (lf 7231970428395444469768) (lf 6241755165) (lf 6241755165)) (node (lf 9445872510601273245884) (lf 1153024867290284088) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 11074084997) (lf 11074084997)) (node (lf 32438747488267) (lf 9150449835259330035736) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535120437257) (lf 950352988990685192) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016101) (lf 9445777878926756741134) (lf 16712016101) (lf 16712016101))) (node (node (lf 9887797112474035109892) (lf 3490133) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 29140480991253) (lf 1144001175226744862) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644899552838074382) (lf 1004407181648838694) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2105577) (lf 8560054952304818077732) (lf 2105577) (lf 2105577))) (node (node (lf 46731190509573) (lf 13087408144) (lf 46731190509573) (lf 46731190509573)) (node (lf 66524816023605) (lf 1144027563506122792) (lf 66524816023605) (lf 66524816023605)) (node (lf 1777815) (lf 1071984269629177960) (lf 1777815) (lf 1777815)) (node (lf 113643749955258445950943320) (lf 9002812842170206535722) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 999903581552427150) (lf 864770297587630096) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823216705583) (lf 9150449850652492824628) (lf 69823216705583) (lf 69823216705583)) (node (lf 942183) (lf 9003074032256896827400) (lf 942183) (lf 942183)) (node (lf 9445881521099197104318) (lf 9445588753031174275132) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13355786375) (lf 3424565) (lf 13355786375) (lf 13355786375)) (node (lf 12684992677) (lf 3892641820) (lf 12684992677) (lf 12684992677)) (node (lf 128107132035209) (lf 950352989259120652) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 7674611227969055965204) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43433863553039) (lf 3309929) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915996995733) (lf 7084369466302363254814) (lf 103915996995733) (lf 103915996995733)) (node (lf 44535388905489) (lf 950373881993625642) (lf 44535388905489) (lf 44535388905489)) (node (lf 66528306044981) (lf 1098968476816965668) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 954862087250813060) (lf 1335336) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 33539064487963) (lf 12081004596) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901657) (lf 8781316786604770230280) (lf 8120901657) (lf 8120901657)) (node (lf 1153058410180968664) (lf 8781587021274110623786) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 417827) (lf 9664151568) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 9298077847537477845046) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 936825693676175372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224751809) (lf 9445795918614033694780) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 10200776728) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 9150539929242110165056) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 6125057700878335901710) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 3408193) (lf 110511187435657) (lf 110511187435657)) (node (lf 12953428113) (lf 1116991671687872540) (lf 12953428113) (lf 12953428113)) (node (lf 59928551710733) (lf 1062972117136277518) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127393965) (lf 8707709960891962720276) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1140957193) (lf 3424633) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855654) (lf 11543101480) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 116011630624824) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664330421) (lf 9445804912619148918820) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84122774184073) (lf 13087801408) (lf 84122774184073) (lf 84122774184073)) (node (lf 11658900736126696767540) (lf 100059450884142) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1728715) (lf 9445498652451324379144) (lf 1728715) (lf 1728715)) (node (lf 114852565098911132447113276) (lf 9445588747533616136242) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 872488965) (lf 3293473) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 900803493190025240) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 138552290541646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 1071934784022183950) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403045515) (lf 3457357) (lf 10403045515) (lf 10403045515)) (node (lf 1089971177462849698) (lf 13690830876) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 8117504253868195217548) (lf 950363985986175012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960233) (lf 6936723459416915230756) (lf 16040960233) (lf 16040960233))) (node (node (lf 3422740499) (lf 3473791) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558581) (lf 475176) (lf 35737953558581) (lf 35737953558581)) (node (lf 680007) (lf 1004417078864248894) (lf 680007) (lf 680007)) (node (lf 16577880247) (lf 8707709970787567370278) (lf 16577880247) (lf 16577880247))) (node (node (lf 4093878293) (lf 79167521783824) (lf 4093878293) (lf 4093878293)) (node (lf 35738356244511) (lf 16643981358) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980353229) (lf 8781496930589865377800) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186097745982) (lf 1153029265336860728) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13221601413) (lf 3195179) (lf 13221601413) (lf 13221601413)) (node (lf 10994736874783047434250) (lf 116558433779736) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99135754527527676485877768) (lf 1004406080123928584) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925227) (lf 738671706507608084) (lf 1925227) (lf 1925227))) (node (node (lf 112709673787525) (lf 3490135) (lf 112709673787525) (lf 112709673787525)) (node (lf 33538930286613) (lf 1116987276192055326) (lf 33538930286613) (lf 33538930286613)) (node (lf 131405532717255) (lf 1044957720237375526) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 9445498667844487168036) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840616371454885892) (lf 878307490654584856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953443865) (lf 17046683688) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827015) (lf 1153055659186454644) (lf 1827015) (lf 1827015)) (node (lf 113643749955258445145505848) (lf 1098971775351849002) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 4362330141) (lf 9664004112) (lf 4362330141) (lf 4362330141)) (node (lf 69823216672799) (lf 136351522422836) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925349) (lf 9445372553860781031436) (lf 1925349) (lf 1925349)) (node (lf 70927023841401) (lf 8781532987974186729532) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 11208417415) (lf 11208417415)) (node (lf 15906349229) (lf 327708) (lf 15906349229) (lf 15906349229)) (node (lf 8560262138234951729288) (lf 950362884863918092) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1639370194860933196) (lf 9445498659048394145812) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 87420906365063) (lf 3244397) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322573461) (lf 927828389891883038) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027448521) (lf 1071972721200316458) (lf 14027448521) (lf 14027448521)) (node (lf 112434528969722038816768052) (lf 8560136017098110894116) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3691241495) (lf 1409187) (lf 3691241495) (lf 3691241495)) (node (lf 94905178124558541550665770) (lf 136350985551930) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885001) (lf 738665109437841416) (lf 16711885001) (lf 16711885001)) (node (lf 8523833459) (lf 9445795908718429044778) (lf 8523833459) (lf 8523833459))) (node (node (lf 1466531) (lf 105562780467216) (lf 1466531) (lf 1466531)) (node (lf 4362575929) (lf 139650191573046) (lf 4362575929) (lf 4362575929)) (node (lf 7047258181) (lf 1152998479011184652) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 9445777908613570691140) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553314) (lf 810731499300388888) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115943859833552900) (lf 139650862661696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 9445471634152094990350) (lf 7449944167) (lf 7449944167))) (node (node (lf 900803497552822404) (lf 3178821) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12886311056) (lf 12214255644) (lf 12886311056) (lf 12886311056)) (node (lf 51132458639373) (lf 950352989795991572) (lf 51132458639373) (lf 51132458639373)) (node (lf 69826438094895) (lf 8781532965983954173972) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 79724190736521) (lf 3187075) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015642841255) (lf 3892690984) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704738771141) (lf 130856849883192) (lf 134704738771141) (lf 134704738771141)) (node (lf 9150688575524852891828) (lf 6936777503711955402790) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 118757524684948) (lf 14228414548) (lf 118757524684948) (lf 118757524684948)) (node (lf 139101174472885) (lf 105557411708974) (lf 139101174472885) (lf 139101174472885)) (node (lf 1663131) (lf 9002812823478508863496) (lf 1663131) (lf 1663131)) (node (lf 141304224653501) (lf 9445831941913494585394) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 819738698957897752) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503794375) (lf 139652204838996) (lf 15503794375) (lf 15503794375)) (node (lf 66527500754985) (lf 7674692289463813898254) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624500363) (lf 3457359) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 14227767324) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898083468) (lf 1071979317867429924) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248936145) (lf 8560036937906308562980) (lf 17248936145) (lf 17248936145))) (node (node (lf 12013707411) (lf 3244417) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 927847081589604392) (lf 35737953558569) (lf 35737953558569)) (node (lf 974919) (lf 1153037515835310142) (lf 974919) (lf 974919)) (node (lf 9372063017957968363702) (lf 9445588740936546369574) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1302559) (lf 918813493921284112) (lf 1302559) (lf 1302559)) (node (lf 69823350956087) (lf 7084369478396991160372) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827023) (lf 9445588724443871952904) (lf 1827023) (lf 1827023)) (node (lf 141304358985967) (lf 1099005860212703288) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 7231862348606289805445) (lf 3408175) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128654404575394) (lf 86864505847836) (lf 128654404575394) (lf 128654404575394)) (node (lf 114912455614601) (lf 1044957718224109576) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 9002749779680795328532) (lf 16040960235) (lf 16040960235))) (node (node (lf 918813498284261508) (lf 3490139) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325255864341) (lf 86865311285278) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191291231262545068174) (lf 1153044111294464038) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662515) (lf 7674647265562168016932) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190661) (lf 107215269134364) (lf 99516071190661) (lf 99516071190661)) (node (lf 94298575369917379513745432) (lf 11543199790) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1630359) (lf 6936615357632695353352) (lf 1630359) (lf 1630359)) (node (lf 141303956283625) (lf 7674692304856976687146) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1946361873) (lf 11543904272) (lf 1946361873) (lf 1946361873)) (node (lf 140200686117047) (lf 918834384642457654) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990887) (lf 9445471633052583362572) (lf 1990887) (lf 1990887)) (node (lf 1729453183732744256) (lf 8781587031169715273788) (lf 1729453183732744256) (lf 1729453183732744256)))) (node (node (node (lf 40133852274697) (lf 3277113) (lf 40133852274697) (lf 40133852274697)) (node (lf 34637770743847) (lf 105564659515420) (lf 34637770743847) (lf 34637770743847)) (node (lf 5302231115) (lf 1062965519932293132) (lf 5302231115) (lf 5302231115)) (node (lf 16980484331) (lf 7674647256766074994708) (lf 16980484331) (lf 16980484331))) (node (node (lf 711647915559436422) (lf 3211631) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702322458773) (lf 1144001175226892318) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912724066449) (lf 1153044111562899498) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905641320661) (lf 9445579732637779984420) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10268893319) (lf 1597486) (lf 10268893319) (lf 10268893319)) (node (lf 1548349) (lf 13423181896) (lf 1548349) (lf 1548349)) (node (lf 761883) (lf 8560027915313891016712) (lf 761883) (lf 761883)) (node (lf 17114833147) (lf 936846584397103154) (lf 17114833147) (lf 17114833147))) (node (node (lf 10773348921001831055364) (lf 109960827043856) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 11806492703664705601592) (lf 1144019866924613690) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693605) (lf 8707709956493916209164) (lf 7315693605) (lf 7315693605)) (node (lf 3252619) (lf 8781713142954398154832) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597575) (lf 3293461) (lf 1597575) (lf 1597575)) (node (lf 127005875298439) (lf 954846689523728408) (lf 127005875298439) (lf 127005875298439)) (node (lf 125908377215173) (lf 138551887888456) (lf 125908377215173) (lf 125908377215173)) (node (lf 6912794663) (lf 8781397854696597929998) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 3342661) (lf 1006739467) (lf 1006739467)) (node (lf 32439284424723) (lf 136347495383068) (lf 32439284424723) (lf 32439284424723)) (node (lf 100344827939109294114947084) (lf 1062965520469164052) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584176538449985582) (lf 9002947938064399990804) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14026940559) (lf 3416479) (lf 14026940559) (lf 14026940559)) (node (lf 105015642742935) (lf 139646432821288) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 1062965523153518652) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523817079) (lf 936839987327336486) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 16912769148) (lf 1269787) (lf 1269787)) (node (lf 1135012671898681516) (lf 139646432919598) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6241820749) (lf 1044909887320424456) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345131196) (lf 1044938474622779448) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 4630683653) (lf 4630683653)) (node (lf 10920724715757726105608) (lf 10201022488) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15503777927) (lf 116009886015530) (lf 15503777927) (lf 15503777927)) (node (lf 13282196222757367775272) (lf 9445579720543152078862) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 9887580933094851559428) (lf 3375445) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325255864371) (lf 17046683676) (lf 64325255864371) (lf 64325255864371)) (node (lf 100949364644900102929465414) (lf 91265035599910) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941737) (lf 765702100364902436) (lf 1941737) (lf 1941737))) (node (node (lf 1220629) (lf 878307490117713936) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 1144019866924613672) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777875) (lf 1098994320709419076) (lf 1777875) (lf 1777875)) (node (lf 70926621122617) (lf 9445777892120896274470) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 105014031999119) (lf 1143993478645252112) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576148527) (lf 12080070708) (lf 34638576148527) (lf 34638576148527)) (node (lf 876645) (lf 8781587002582412951560) (lf 876645) (lf 876645)) (node (lf 140204578824383) (lf 1099009158747635768) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2617368583) (lf 3162419) (lf 2617368583) (lf 2617368583)) (node (lf 11611234469) (lf 927828389891653660) (lf 11611234469) (lf 11611234469)) (node (lf 114912455598217) (lf 1153044109281198088) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 7674593213570546450452) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891648401540) (lf 3309923) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64324987297813) (lf 1144001175226794014) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 950362886877184042) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 855774093315080228) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954846693886673028) (lf 1597468) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94300641436780481642561560) (lf 138550008840238) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 5973385289) (lf 6124985639985762959368) (lf 5973385289) (lf 5973385289)) (node (lf 1153058410315284712) (lf 9445579735936314867754) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1297071879068254224) (lf 9664053264) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 139650863194294) (lf 7527136373262611120182) (lf 139650863194294) (lf 139650863194294)) (node (lf 1925315) (lf 801717703244398604) (lf 1925315) (lf 1925315)) (node (lf 17249067257) (lf 8781695117560772362300) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 79791760605864921497911300) (lf 3506491) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61027123585067) (lf 100059182383132) (lf 61027123585067) (lf 61027123585067)) (node (lf 15772262603) (lf 950352989393338382) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 855765297222058004) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 927828394254614662) (lf 3482023) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098977826827436180) (lf 113260301500446) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728595) (lf 950367285460631602) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 8781587017975575740452) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10671546503) (lf 864791194952532022) (lf 10671546503) (lf 10671546503)) (node (lf 33539064504349) (lf 1135020367338766414) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827037) (lf 747672308692598792) (lf 1827037) (lf 1827037)) (node (lf 17114816747) (lf 1153019369732112434) (lf 17114816747) (lf 17114816747))) (node (node (lf 125906229502117) (lf 136349106503696) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248559293) (lf 17046683706) (lf 17248559293) (lf 17248559293)) (node (lf 15906709733) (lf 9445615748240659480588) (lf 15906709733) (lf 15906709733)) (node (lf 3178761) (lf 8781713156148537688168) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155655) (lf 3195149) (lf 155655) (lf 155655)) (node (lf 1026919682161262724) (lf 810731499300290584) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 9150512907644345892928) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 9445831921022773657612) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370119) (lf 3211583) (lf 110511187370119) (lf 110511187370119)) (node (lf 61027123585039) (lf 98959939239964) (lf 61027123585039) (lf 61027123585039)) (node (lf 1679437) (lf 1004407180038225934) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 1153002877057695764) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140973577) (lf 3252619) (lf 1140973577) (lf 1140973577)) (node (lf 31339772796967) (lf 138549069316126) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728659) (lf 122608163455032) (lf 1728659) (lf 1728659)) (node (lf 136905641074869) (lf 9445777891021384646692) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 31337759285257) (lf 12885426211) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311901) (lf 1144050656337707128) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827019) (lf 9445480638052814864392) (lf 1827019) (lf 1827019)) (node (lf 68727329366077) (lf 9002857882564526833714) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1597587) (lf 3359007) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 864785696656195608) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7822338331541218279556) (lf 139651667968076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 8781451897892126474254) (lf 16577847527) (lf 16577847527))) (node (node (lf 10403029131) (lf 3162443) (lf 10403029131) (lf 10403029131)) (node (lf 100617462112403) (lf 1135012667535654940) (lf 100617462112403) (lf 100617462112403)) (node (lf 121509793800333) (lf 1004396186398179364) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 9445831925420820168724) (lf 16040911055) (lf 16040911055))) (node (node (lf 936828446616682632) (lf 3383707) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107986125593821334) (lf 864791188308672552) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9003002017000365523092) (lf 1153024867290472508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130791) (lf 7231970444888118886438) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671579275) (lf 684626311284719632) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 1135012667535654958) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 7674692286165279014920) (lf 8389369885) (lf 8389369885)) (node (lf 2089087) (lf 1044939574134423608) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221568645) (lf 3424553) (lf 13221568645) (lf 13221568645)) (node (lf 58827831894059) (lf 109961363914776) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259970569) (lf 1004396184519131144) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 8781713106670514438158) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887797112474236461060) (lf 3539285) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 64324987412517) (lf 94568603566110) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858300559) (lf 950367284655325222) (lf 114912858300559) (lf 114912858300559)) (node (lf 1908945) (lf 8707628904894762926116) (lf 1908945) (lf 1908945))) (node (node (lf 46732801187861) (lf 89620398538776) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638497305) (lf 1117009263874179112) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728711) (lf 1099008065611399276) (lf 1728711) (lf 1728711)) (node (lf 113643749955258445950943288) (lf 9445534699940041080874) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8191210140077751713934) (lf 918813493921382416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216705567) (lf 9298023803242437673012) (lf 69823216705567) (lf 69823216705567)) (node (lf 942187) (lf 9445795890026731372552) (lf 942187) (lf 942187)) (node (lf 9445881518900173848766) (lf 7674728343549600366652) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 10134610055) (lf 3506485) (lf 10134610055) (lf 10134610055)) (node (lf 11611185293) (lf 105557411561500) (lf 11611185293) (lf 11611185293)) (node (lf 8560262142083443769540) (lf 950357387305697292) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 8560054943508725055508) (lf 1941613) (lf 1941613))) (node (node (lf 43433863667727) (lf 3342697) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702859460787) (lf 100066161770526) (lf 134702859460787) (lf 134702859460787)) (node (lf 12396576851988690042896) (lf 1044951123436044330) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 66528305913909) (lf 1153011673150717988) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237015) (lf 1597480) (lf 1237015) (lf 1237015)) (node (lf 67624059232307) (lf 100067101327414) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564368585) (lf 6125057697579801018376) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 9445669807928862441514) (lf 2056315) (lf 2056315))) (node (node (lf 1351843) (lf 7379562399781945344016) (lf 1351843) (lf 1351843)) (node (lf 35738356260921) (lf 116560447045686) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876069) (lf 1044912086343680012) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 9445804925813288452156) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 1138821) (lf 1138821)) (node (lf 30239724199943) (lf 711652306692849688) (lf 30239724199943) (lf 30239724199943)) (node (lf 55531042086981) (lf 9298113881832055013440) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 6272631653468280750094) (lf 15369543845) (lf 15369543845))) (node (node (lf 684626317392527492) (lf 3440961) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1581229) (lf 1135006070465789980) (lf 1581229) (lf 1581229)) (node (lf 59928820162629) (lf 1071979316391034894) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 9002857866071852417044) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44531361882121) (lf 3449251) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 11543199784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 127558314950712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298276040563618513108) (lf 9445831934216913190948) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 119307280490633) (lf 13423370312) (lf 119307280490633) (lf 119307280490633)) (node (lf 95509714830349899919687708) (lf 864791188308672558) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 2056403) (lf 801715504221143048) (lf 2056403) (lf 2056403)) (node (lf 141304224768245) (lf 9445669812326908952626) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 10200924184) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 139651802185806) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1152999578522812430) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3359055) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 1117004865827602460) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707800064226900869260) (lf 1004407181514620964) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958125) (lf 7010510435711887654948) (lf 1958125) (lf 1958125))) (node (node (lf 3422773267) (lf 3506559) (lf 3422773267) (lf 3422773267)) (node (lf 31339772813353) (lf 139646432919592) (lf 31339772813353) (lf 31339772813353)) (node (lf 974931) (lf 1044957721847988286) (lf 974931) (lf 974931)) (node (lf 17114783975) (lf 8781496947082539794470) (lf 17114783975) (lf 17114783975))) (node (node (lf 4093878285) (lf 79167924437008) (lf 4093878285) (lf 4093878285)) (node (lf 69823350956091) (lf 16912449582) (lf 69823350956091) (lf 69823350956091)) (node (lf 778319) (lf 9002857859474782650376) (lf 778319) (lf 778319)) (node (lf 115457138711701987074490430) (lf 1044949469739221048) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 11074183301) (lf 3244331) (lf 11074183301) (lf 11074183301)) (node (lf 10994736881380117200906) (lf 136349643374616) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135754527527676485861384) (lf 1004407179635572744) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449976939) (lf 6936714443421567451156) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552868493) (lf 3359067) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325524332597) (lf 1135001674701570078) (lf 64325524332597) (lf 64325524332597)) (node (lf 113813078204559) (lf 1062965521677123622) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 801730897383931940) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980840616371656237060) (lf 10939990040) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524816023593) (lf 1135043453861691432) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023647) (lf 6936606350433440595976) (lf 2023647) (lf 2023647)) (node (lf 113643749955257345633878072) (lf 1153014971685601322) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 2080579601) (lf 1134986279256391696) (lf 2080579601) (lf 2080579601)) (node (lf 69823216607263) (lf 138550545711156) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990885) (lf 666609714423037964) (lf 1990885) (lf 1990885)) (node (lf 70927023841345) (lf 9445615774628938547260) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13356032135) (lf 3473719) (lf 13356032135) (lf 13356032135)) (node (lf 15906218125) (lf 136347495235612) (lf 15906218125) (lf 15906218125)) (node (lf 8560262142083443769480) (lf 950363984375562252) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1639378441399517260) (lf 801722101290909716) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 113810124972175) (lf 3309933) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915996881045) (lf 954849988058759198) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912858284177) (lf 1071979318270083114) (lf 114912858284177) (lf 114912858284177)) (node (lf 112434676543674628493180980) (lf 8707709969688055742500) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3691175943) (lf 1409091) (lf 3691175943) (lf 3691175943)) (node (lf 94905178124558541550665754) (lf 139649520484410) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564270233) (lf 6936714436824497684488) (lf 14564270233) (lf 14564270233)) (node (lf 8523833403) (lf 9445804915917683802154) (lf 8523833403) (lf 8523833403))) (node (node (lf 1351717) (lf 9150449830861283524624) (lf 1351717) (lf 1351717)) (node (lf 70922862567481) (lf 9372062982216054931510) (lf 70922862567481) (lf 70922862567481)) (node (lf 7047258149) (lf 7231970430594467725324) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 9445795923012080205892) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3195157) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 819738698689347608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747322053) (lf 9298276011418640646208) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 747675607227482126) (lf 7047274535) (lf 7047274535))) (node (node (lf 900803498022609030) (lf 3195205) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1466419) (lf 1116992771199516700) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 950362885400789012) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584176538450182222) (lf 9445615752638705991700) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9731956877) (lf 3219847) (lf 9731956877) (lf 9731956877)) (node (lf 105015642841239) (lf 105557411610664) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307415701) (lf 140752454680632) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298262528114529304756) (lf 7010564480006927826982) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 972861642219094152) (lf 14228676692) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 139101174472877) (lf 113254932627502) (lf 139101174472877) (lf 139101174472877)) (node (lf 2056347) (lf 846751500763332616) (lf 2056347) (lf 2056347)) (node (lf 139104664527037) (lf 855787287454646328) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 7084369463003828371480) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512007) (lf 138555109113976) (lf 13490512007) (lf 13490512007)) (node (lf 66527500509225) (lf 8560136005003482988558) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7453250302387237781643) (lf 3490127) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286643) (lf 1135023662652096540) (lf 33538930286643) (lf 33538930286643)) (node (lf 1695823) (lf 1153044111160246308) (lf 1695823) (lf 1695823)) (node (lf 2105583) (lf 8781397866791225835556) (lf 2105583) (lf 2105583))) (node (node (lf 12013723795) (lf 3309953) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 12885426216) (lf 35737953558553) (lf 35737953558553)) (node (lf 581655) (lf 1153044112905076798) (lf 581655) (lf 581655)) (node (lf 2039929) (lf 8560226090190170095654) (lf 2039929) (lf 2039929))) (node (node (lf 4228112399) (lf 927820693310242832) (lf 4228112399) (lf 4228112399)) (node (lf 35738356146207) (lf 100067638165556) (lf 35738356146207) (lf 35738356146207)) (node (lf 2089183) (lf 7674728314962298044424) (lf 2089183) (lf 2089183)) (node (lf 141304358985919) (lf 1153049056546455608) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1105927) (lf 3440943) (lf 1105927) (lf 1105927)) (node (lf 1053936882281627786) (lf 810734797835190300) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595147913) (lf 1062965519663857672) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 9445471637450629873684) (lf 16846266603) (lf 16846266603))) (node (node (lf 7527046280383705464964) (lf 3318163) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538661720085) (lf 864777994169073694) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125297806) (lf 950357389318963242) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846348531) (lf 9002812838871671652388) (lf 16846348531) (lf 16846348531))) (node (node (lf 117108257235077) (lf 286748) (lf 117108257235077) (lf 117108257235077)) (node (lf 94300641436780481776877608) (lf 112161729380398) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 2023575) (lf 7674485120582419595272) (lf 2023575) (lf 2023575)) (node (lf 141303956283609) (lf 8560136020396645777450) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 4362313753) (lf 79168729890832) (lf 4362313753) (lf 4362313753)) (node (lf 140200686117023) (lf 12214288438) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892547) (lf 6936723446222775697420) (lf 1892547) (lf 1892547)) (node (lf 141304359002361) (lf 9002947960054632546364) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 40134926016521) (lf 3359035) (lf 40134926016521) (lf 40134926016521)) (node (lf 25841409253391) (lf 112161729380380) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302214667) (lf 1098994316951322636) (lf 5302214667) (lf 5302214667)) (node (lf 15906726093) (lf 9002812830075578630164) (lf 15906726093) (lf 15906726093))) (node (node (lf 927820697673220230) (lf 3244399) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 846776247694688404) (lf 105563719991326) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14027432081) (lf 950362887414054962) (lf 14027432081) (lf 14027432081)) (node (lf 136905641320629) (lf 9445588739837034741796) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282175639) (lf 98966985719860) (lf 12282175639) (lf 12282175639)) (node (lf 35738222026805) (lf 13691617356) (lf 35738222026805) (lf 35738222026805)) (node (lf 1007691) (lf 8781388844198808289288) (lf 1007691) (lf 1007691)) (node (lf 16980599027) (lf 1044932977064607794) (lf 16980599027) (lf 16980599027))) (node (node (lf 88255274414891845003001860) (lf 112159850332176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575613) (lf 13422362682) (lf 12953575613) (lf 12953575613)) (node (lf 7852564549) (lf 8781496932788888633356) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 9445795929609149972560) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3490073) (lf 1204363) (lf 1204363)) (node (lf 100066766635142) (lf 10200875032) (lf 100066766635142) (lf 100066766635142)) (node (lf 117111478853765) (lf 139651399532616) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 9445480641351349747726) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885787659) (lf 3375433) (lf 2885787659) (lf 2885787659)) (node (lf 63225878470707) (lf 138546787074076) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510062301381) (lf 1098994317488193556) (lf 121510062301381) (lf 121510062301381)) (node (lf 13503584176538181550126) (lf 9445669795834234535956) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9731940489) (lf 3441021) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322663) (lf 864790088797028392) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406084) (lf 1062972120223285308) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 1044926379994841126) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080612379) (lf 16913031292) (lf 2080612379) (lf 2080612379)) (node (lf 138551351550132) (lf 900825483422728238) (lf 138551351550132) (lf 138551351550132)) (node (lf 8389369941) (lf 1098953083654176776) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345000124) (lf 1062952873400696888) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630814725) (lf 3227943) (lf 4630814725) (lf 4630814725)) (node (lf 89464347826474012186542088) (lf 1116976278525132824) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 8486430125394151096454) (lf 1004379691844468744) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757233557544) (lf 9002866869972572291086) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 81000833945388945089052676) (lf 3391829) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538661834789) (lf 86865311236126) (lf 33538661834789) (lf 33538661834789)) (node (lf 100948774286038799349235726) (lf 122606687027238) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2105581) (lf 6936741473815424745508) (lf 2105581) (lf 2105581))) (node (node (lf 29139004497941) (lf 9663963152) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136281) (lf 13422362664) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827033) (lf 1153037516237963332) (lf 1827033) (lf 1827033)) (node (lf 66528306077753) (lf 9445795906519405789222) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 999886538786652302) (lf 7084261372214724771856) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638576148511) (lf 1135006070465839156) (lf 34638576148511) (lf 34638576148511)) (node (lf 942181) (lf 9002947931467330224136) (lf 942181) (lf 942181)) (node (lf 140204310388927) (lf 1153055653616320568) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 9597689991) (lf 3227955) (lf 9597689991) (lf 9597689991)) (node (lf 12684992683) (lf 10603446300) (lf 12684992683) (lf 12684992683)) (node (lf 119310502109321) (lf 1004380791624548364) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943787) (lf 8781397857995132813332) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3178857) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 810734798238023710) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535523156041) (lf 950363986388828202) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007157) (lf 936838887815708708) (lf 2007157) (lf 2007157))) (node (node (lf 954862087250813074) (lf 819744752982736926) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638710399027) (lf 139649520484398) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901717) (lf 6272559592575707807752) (lf 8120901717) (lf 8120901717)) (node (lf 1153058410315284696) (lf 9445588743135569625130) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 303139) (lf 98965710602256) (lf 303139) (lf 303139)) (node (lf 139650863194270) (lf 105565330604086) (lf 139650863194270) (lf 139650863194270)) (node (lf 1925283) (lf 9445534683447366664204) (lf 1925283) (lf 1925283)) (node (lf 141304358969537) (lf 9445777904215524180028) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 79791760605869319544422404) (lf 3522875) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026049810447) (lf 3892690972) (lf 61026049810447) (lf 61026049810447)) (node (lf 13758980235) (lf 1004396184921784334) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 882786895388934164) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187857) (lf 3178869) (lf 1187857) (lf 1187857)) (node (lf 9002857884217955877012) (lf 116558836432926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 696403) (lf 1062965522482430002) (lf 696403) (lf 696403)) (node (lf 139104933028053) (lf 9002947946860493013028) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282224791) (lf 12215148598) (lf 12282224791) (lf 12282224791)) (node (lf 68723570860085) (lf 14228488276) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810643) (lf 6936723444023752441864) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 7010609522600271380530) (lf 2072701) (lf 2072701))) (node (node (lf 125906229436549) (lf 138548129792016) (lf 125906229436549) (lf 125906229436549)) (node (lf 140750441922748) (lf 109964048269376) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443580645) (lf 9445669791436188024844) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 9445804952201567518828) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p31051 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36fc306896983ce012c1024797a0be22021d2c4711b7e36040f08b111ac640fc6cd83a51b761e5c6d389691b16288c015804b00a635446db84af0362027c2f9849716c6416c0628d93100a04ac18383630fde21741504a2388e236fc1d287971b4e36ec4b48d8b0ca218346c081e11622358c81f8d9b03ce08241758d9302560c1c1b182a110be1fd4427904f049d25a62388dbf074a18346c0903f03ce08146dd81e7001e012c02982571aa236dc257865f092e25a46de47979b76183481f81e705e2082402580531aa236dc257849716c50e962388dbf207e288c6d382f10f2e0fdc1d25041a00e0522511d03f03ce17ac6c588178cb209522f5c4711b7e2c4481f90070322288c1758d9306c62892238cd81162240fc0f390411b2611c418188171b4e17ac6dc860320a2081402586bd14ed17ae81f90411b260c0c6cd83091b66205c6d38b110bd61e0c6e083fb144f366c803819107da289a40bc1e705c628da2f5cd9b0e7e17ac1188617102e18e2838c40500a6183c214506fa00e053a82ac5090a1a36dc441c40500a6183c2154817a07e366c39f85eb2082364c5888d6303ce23843f8888311d6240437886eb0a1214342e38db7080a014c307842d0412121c17188170ce236ea40bcda7095235440d883910d7e40da238cd811622358c81f8d9b20a236dc2fb803d0a1a41546dc873f0c2e08c4238883b0fde237c31c44719b3608c430b81e11ac611c4003863911c21fc440b906da00e052a835c7830d7e370282acb111ac640fc82890411b26079c30182050406012c1718d511b4e06c482a4a779aa2358c0d88a771b6d417e48a884aa0ab35446db86bd14ef36ec257849714ed41060f08b111ac640fc6cd812b0d9e0c1c152885d0fde23fc8288db70bee1434376873f0e7a36e43628dc0962340fc0f3804f162236ec30482049623013c81f8d9b03ce2c446a8905f056a0bbc17482f51b4e364c6df878703ca1b3c2f882050b9617343018db90e7e1bac47f87ef1076217482a8d8120c20a8c1b190411b1541861818220a0ab0794118830720a9417e027903f20bb079c10050418152095a588d0411b16013c81f905116214156238800705492c4605c8667207e079c6db84af092e081481f8d9b03ce172c2e686031b722c441188d810446005c12b5041813e410482e82ef1b4d410605c8667009e40fc6cd81e70412173c307860d1b6e36fc24b84af20822d8a25ac545065112be25a8581095d40fe0f3826904ca099c12e8dbb1b4e35446c59055207e36dc3078207207e36dc30782691b7609946d382671aa209746c59055013e194415a905d1ac6417c6c982eb1b7e17c46df87871ac600d40d8809f0ca2314483090698ce2419e062906591de418e46b880ca0c306c42028487085210b42b385230b562aea82fc0350362101404f81e306c604ac127884b0fde201440a80c5029a121c284842ca0bb0ad432881e305d20bd46cd8d931b7e0d8c2f887870d9e093c425884f0fde1fd444088ff10be0e343758339054540fe1338d5104ba362c04f82691b7619440f182651b4e17cc24b8039207e416c6c98363049e212c3f7880511d2031433881b10f0e358c17a8dbea0b700e420082e905d6358c6df81b10a1a031420a90599012415e4838898a07f099c6a8803904d236ec24b85f3080209946d3825d1b16415404f865103c6079c10385cf0c1a36fc3c3867111d223b43f787f510962264127841506c614346c9903f1ac5415604f865103c6079c008802b00a607ec0278db71ac610042f984970362031440288090fde1fd44258899049e10541b1850d1b26414e8228dbe83ff013c6b1804b1aa200ac007840103ce17342f386090c1a07fc6dd8dbf092e143420a88990fea202447682571b16194404f80c50ce206c43bf83a31b4d41460f380530c1e0812827c0a31aae027c6a88117013641361338b578096034a4b4cb5712d209e41428d8b1aae02bc129504b91da41264838832a08f17d401d81f8a08b1b54158504385760b546c98dbf0c1a1b5415880110411410615e8d93207f04d4158503d9aae36f4057865f04ad40ee3369039909624544744a3785560ab400885cf0411209e0f1805d04ee085a07dc927104d03e607c801701f5285e36a82eb0e290d461a7833906a2285a1a9c33d06a628da81bcda71b820fbc6cd503580b6185c10b5033816a1662818c0af0cb2096a817c62b0caa1aaa816c90d121e223a815c911114b23f4452501d8b6a4072814c0a904c2034a637cc6f18e21562813c2b30bb6096a807d00f038e40960d3802888e3185c10c446b88e21504235465d880a1474305842c8cb7197432d8598a04715bc0cc463f923a22fa31ec63f0b7618f224dc475093522de2db85590f7616623fdc7fb116d40860ac8196a03f16d4219847b09d2135280ec43309b1406e23d84aaa0331b6c15850178cbe096a80ac5710331066e0d0837d06dd06460cd8545032122e644b89171171404e328866aa0231854329869aa01f05e40d281c68cf719ec34485e48d1729ec1bc8b6a8cfb19f434585e4a01b0cb41d4900b85320c3a804c29906ee0b825dccc11160a074c4fe4a3394662ee45f08331178928ce5228a3b065a28ca5dcc343066e2ee2803cd63030a366a053c0a701561662802c1e304fa0d841255003826a0aba800c1df03e9) (ReplayFast.packedGroup 6 0x1564312861f062e36046de90bb1b6541e618182611aa2097c6d38d630362366c0ff8d7303be098c6dd85f5006e0b2c0fc882f122a20ec41a88f9103620c448b887303da096c80b864d1b7a42e43c28dc1208236cc1f39079046e1b146dc5079a0f2366a820c3031ac607fc6b980371b36077c18a8d810452186410c8007208142e60ff8d7303be17d401b8d9b1b4e0b2c0fc8833120e23b433550b79b3607fc6b981df04c636ec2fa82611aa200dc12f8da7059607e4419890711da07b485b82ed1b7e1e1c85c90bca04f07b418a82b3204e175400b8226a17b1e1c09a81ff1ae6077c2fa80371b360b2c0fc883511f22414419890711da057428486ef0b8e19aa85dc1df04520a0c10a50b983fe35cc2fa800f00a236dc24b86710c9a096a85bc13504be369c1318dbb04c235440ff8d7303be17d401b8d9b059607e441a88f9120a07b415890450bb61b346df87870dde14240b0800f04b542d60578256a13f20ec425909ea16701440b143d1836e0f42858d05f105d226e46b889aa15f17e46df50ad907e20ba40ec81d03f2235c41b50ab886a11ba854c1ad0291429e1168d80a14b194404f830520be0932851c135214301240ad46598152196412c509f84ea0d8412582490b86001410d509d8ca219c284dc6210bc942663dc8dbc8fe314343f8425984c20962849c1ff1ae617e435b86bf2125425e21b8028a12b027c06250939b7a36ec3c38678a12307b42e985db044e0064159508f9b7a36cc802c6532009423600b801f044e41fe2ea82b2a0c304d482ac1ed0561288e30281ff1ae600ac01f803b006e36dc6b18d51080a147482a485f83be17e416c81f28feb15ec435891d11a11fc66db804d20c119e6327866a860b027c0ff8d731b66077c182824d049219441b08dbb04da369a182c84f0fea217c1828d81109a1fc441e882f03fe35cc01b8db303fe35cc0ef8679200216ec10a83091b3519e60ff8d730452366a2f3c5670ab10c1641781ff1ae600dc6d981e920fe36e431283051b2616fc2f386791b6e288c845c6bd1b7519e615a81ff1ae619e46df8d9b05a2358c844c135210f014428e81628cf307fc33c8d72a10b36fc33cc2d31b35179e15a81ff1ae6179c2fa85f90bf636ec6df8db70daa101433e87170a3a366c1688d628b7f18940f481ff1ae6077c0fc85e70bea17e42fd8dbb1b7e36dc36a84050cf21792182c82f03fe35cc01b81df06d2420c0fc85bf05460c146cd508383fe35cc15c8d9aa10319442fa866aa0ff20bc0ff8d73006e17bc80082371b351d9603782248cbb014432e475d8eba150c3b248e3920e238a83ec1e31076212c10b80050499201e48b8806a0f7213c2688826a0f3401c1aa47ed8fda002a83bc1e1060e0a8a83ac6d51b7d41ce0de80f4a0db19842cc506b920e23b2830c5090a1a36dc82dc40520ab12a4216485d922a2172827c7b907b9410e2c984b0a07f121c81f47a58c9e185433585c911d2245446d479d8f3a160c3d2503f8a12143481ec42d1b6d40ee202842c96c701bc2ac4b1191f22412511c65103c6027c24b8a2294ef01a41114a73843e088400b85d304b528de3128db8944740ec12649018c5636f247fc01902c523c60f38a368ff31fe4478483f922a20ea378c1e700a6183c10345f791d219b2268c7f5107d11c6203806b09a218a421f43a58bca00a410e85e500521ccc0c0832886b3007c15842e38daa1c420ffc1e7207e366c5888d6303fe0ad48214201922e21320ffcb111ac640fc6cd81e7074a41446db81ff08e20e3c6c582e31b660804102800d0446087c3128303062a36e46c985ed02560d641b18da705e236fc286873f0d9e23fc1524359a07e0e941c78d8b05c636cc0f38201040a0034111862b1b7a194c10f83151b26012c6a8809f060611c45888d631446217c3fa884f049d0b8e1d2847103fe0b8c1ac42019622358c3068dbf207e0e94828860308d641546cd8db90e7e179c2e5838f1b1611c40ff8db7007a10040f382210446015c0348d57014617dc1008db3062a364c09586cf00161bb437887ec8bef0c0c5888d630c1a36fc81f83a520a2180c23590551b3636e439f85e708e207fc1ac8db3062a24021c7c1e7071d11c681f81e703c6362c1c7c38b040a173412a438b801a003c11185d304ad0b8e0ff903f03ce08046c5825504a61734007820484030d841b482e283ff40fc8288db703ce080c0ff820085c7364c1718da686b32c446b1903f20a236dc1c58dbf0a1a17dc6cd81e7071e012c10286030c1236e46dd873f08e20d646d382e31203364c3678a2311ff1bb442e86f1922a23fa1accd630a1a17dc6cd83e70f0e1bc448087f110e6401c1ac44718b960e940f39060871f2c4481f83a520a2366c0f3838f06060c146c982e31b4e29dc3048205001a087a1c7cd511622358c81f90511b6e0e2c6df850d0bee366c23882e31b4e0f9c53b81b120d60e3c44287f512061bc439f87ef8d7a36e2238cd631b7e143401e8d930256288c42e87ef102a41b21c5cb111ac640fc6cd81e70c1a0814101804b05d60bc46a88d931b4e06c4095835f060a0f9c150885d0fde22041c543a5a07e079c2388dbf0c1a0e946d382f10405288e09582a08bd709d45b18d8a874b40fc6c083a50bd6362c5888d63144635440d881e71b6629cc5b1c283050240f2511d03f08e2)) (q (ReplayFast.packedGroup 6 0x7b41f78785072206c46b18135110240f46df48818e7a1baa2dfc65320090c166d38d9b03fe35cc16583051b0208a442f8831122e21cc0a681830b7e09e46de904103fe35cc16583ef06ba1d0c85445bf9b4e366c0ff8d73059608a442f882f122a16fc802907d1b7a185c85445bf8ca2194c6dd842d8d5e36f2182cd9b03fe35cc6d382cb03da077c21682371b721894852881d1aae36cc051827b07ce0d84124884f1096241c48a883311020c142df838d1aa200fc01d877f04de36dc6b18dbb0c021e143c38dc11b7e1d5436a82ed0e2110b66cd81ff1ae60b2c0a6818310be20c448b8873085a07b451b8221003241fa326c65304fe028c126442d9b3607fc6b982cb06060c541aa83e71b6505362168d8b0c9a36040a68069216241d42168d8b04d6427c04f8d50a16328dc6d350af80d228da847c1ed056528de51b8d9b03fe35cc165885f105e245442581ed0446087c3158315211d42963128a76946f366c0f681ff1ae608dc51b8222a0eb10b46c5864d1b0205340f690751b6609f46de862b14ed41d63268d81029a01a40f68315043d05363268d81085a362c6ab814d04f609fc8528db2829b10b46c580a30c9a36046cd81ff1ae6077c84f8da70596053483a885f105e2454425824d0ca642966de862b1039217e0ff8d7303be217a83ac1ff1ae6077c6d983610492213c4258907122a20cc18281f31aa217d41378dba829b366c0ff8d73213e369c165864d1b0205342168d8b03da077c11b8db90c4a20746d983e706c20924427884b120e24544198881060a16fc1c68d51007e09bc6db8dbb080a18043c390750bc9427e3268d81085a362c6cd81ff1ae6077c136826b145636ec6a8831507ee17d43288037049a213c483883303f207d41a0832f171d41e615a82d105a6358c6df90538daa41825c4c05d04ee077c5c482170b76170c0f990b120dd2e260ef883b107a245448b882f109a07cc2de906e944707fc6b9822903be36cc13a83091456369c165909f122a20bc42fc1f310be07c42fa8dbf144636ea515c1ff1ae6077c136826b1b7642946a8464d9b3607fc6b98229085a362c0f681df051e28ac5c48dbd0d6e3704326826d04d636ec6a885f5006e07d4418891710e641e41f9900706ae04d417282d320a519366e08d9b03fe35cc6d3903705961934854c6b31b712e266cd81ff1ae608a40ef865304f218648028215122a20f44178917109a0934001809f0b7e3544165826b1b4d28ae14790a914561adc6de4a2b9b3607fc6b98229085a362c0ef865304f2401448a882f171228ac1f6832d1b4e07cc13685f51b752e266cd81ff1ae6077c1988337200e07cc5c482ed215d42a66e0828f0606366c0ff8d73045241e4198833f200e424609a81ed03fe35cc15982ab0d9a1b541728dbf1b4e17e442f8783106a2c4437550799b360fcc52143579b3607b41ab83550e7a401c6df903f826a40f617690448c9b077c2f7874303e60d5c418891710e505362168d8b1b3607fc6b9814d1aa209bc1358dbb1b4e19346c08229207a0c0c2ed903ea0df028c13b824ca07f07fc6b981df0bea366c16581f31066241c4768831122e21cc0f683ed06aa401c09a82b105da36fc3c39012a07b19346c0814d1aa209bc6dd826b2079401613c9004a07b07fc6b981df1b36369c2fa82cb045207cc41a88f91036176c0f682b3025204d432a50058c3241f232ac1ff1ae6358c01d8d9b0596401c854464d9b3607fc6b9814d1aa209ac6d382cb04de36ec2fa864d0ba610b46c581df0caa07e4823802b0006358c09a881d1b660f9c1b0824f10962454440838d0f0e36fc176815a903b07b418a82208cab09ac6d3882f122a212c32a85d303da028c53b8d568cab19340ff8d7303be093c1b0881d1b650536326842d1b16366c0ff8d7303be00dc04f814d1b7609b432a8da71b7a0b2c2df882f122a212c126900504f236cc6c0881d862a42422dfcd9b03fe35cc0ef81f903e217bc1148db90b7e3602406cd5714ee36020a6c42d03fe02e43338273029a20742ed81ed05620b94406481d826a20360d58d62829b07fc05c842d0cce09cc6b985f5006e176c6cd81ed03be2034284903d056204a409a8d6305a220740a6503d8a1207fc6b9803703be0ad417281f91ac620d447c881b20dd20360ff80b9085a199c1398d730bea362c04f80370c9a17742ed85cd1b3607b40ef880d092e40f46db801100a2358c16881f9105e20cc41a8915120e23e441d884b11da206c12682b105660b9c81f8dbd202636fc3c090418d6e370281fcd9b03fe35cc6b182d104fa41046d9480d83fe35cc2fa80370c9a176c2e681df018a2024406890711ae20cc47781f90ce20ad4169877f0e2e36fa216cd9b03da07fc6b981df04be098c1308da71b76354416585f5006e07e44198835120e23e4476881b216e358c0d8842d04a20acc00f8011004e04a412d814d0b9a1934284866d207b121c24b903c885b06c40ff8d7303be17d401b8d9b059607e441a88f9120a20cc483880903da173c2ed85e10d9a1b5412d8dbf001e026c3c386ef207e0312128c30304c2354412f8da71ac606c40ff8d7303be098c6dd85f5006e366c16581f91066241c404882f122a20ec0f68c5118a641e40078023013609441ac80c50602121c24b8db70c1610b421485e50a2a184c399843508de) (ReplayFast.packedGroup 6 0x366c112873d1b7e1b5481f82b302521952112c2491b4e0d6442f882f122a20c448b883b029a362c06e8dc110e64244158414d86b208940a681ed03fe35cc0ef825304aa007c05785db0cbe0acc8138d571b7a0c0c6c0828500ba084a06ec22507f60d641248da710be20cc48388ed105e245442580dd1aa205340ff8d7303be027c84986b7060a36fc6de903f0ca6358c12781b106f629d2182c1ff1ae61afc8408dba849308940a683f704920b941cd424983fe35cc0ef8d63060a37041ae8dbb208e20c448b88e1044a0fdc1ac814d0d8a36e41ad824886bb08941fb814d0bd50c1611283f7029a0e6c1ac8d9b05ce0c146df88310e7a245c43982b19b36401c1f9835c81bb07b40a682250b7e362c128835903fe35cc06e8dbd07a202946ab8b891b020c5415840dd844a07b40a685bf1b1603746d383f704a20d640ff8d7307ce36045c48d57085b045c14a43e7844a07b40a685bf1b1603746d383f704a20d640ff8d7303be0c54511862b07ba36e411387b90bde0d6c00c8dc103e6424415988351ac6173c36686d511f236fc48286eb0dda1e043f88dba87a307b40a685bf1b1603746d3825106b207fc6b981df07a2355c326827f109e2d4c483883306090f460a6811707a2003406943d1844a07b40a685bf1b1603746d383f7022e194c128835903fe35cc0ef80f7096e0f446dd85f503e620bc48a88f3200a360418a83dd0f4e1a5c309822687a308941fb814d1b361afc35e8dc11b720fcc3a18b6116e60b9c3ae40dd81ba36ec1ac825110be20bc48a83d10d5e36f43299005215e36021e8c0dd1b760d64128885f105e245442581ff1ae6077c6ab864d08590ac60f6908c81bb0d64128885f105e2454425822503da07fc6b981df0ca2037400b809b014a0ac412640dd829a037432881ff1ae617d41ac825110be20cc48388ed044a053424386710f0a1e1c6e08dbf07f640fc5134359844a366c0ff8d73045208dc6c08a231b710ac66ab827f04ee36f46c0862b062a089a06ec0db0092358c8038191035a281206cc0d9001e0372143c571032d09260ff8d730bde1adc31c86151b7908961128db3029a366c0f681ff1ae6077c1438229046e0d646c08db91b1642946ab827b01460ac46d383e706c22894124833b109a245c44383d08563366c0ff8d73046e36e4158908a8bd71e541d042879b660a1c6c5814d03da20342f5827d0fde24046c0480d829a2c323f7c5eb04f62032143c2871b650c160ff8d7303be0b9c1728dbf1ac617e401d81f6850f05340f68b0d04a609542f580170ba6088c6c0422584a236cc1828da7044a362c1438359829a366c0f681ff06b235ca112c1ed1b360f9c0a681ff1ae6077c6288c5306c22c3c11482371b0236e431290a51aae09ec0518249109a245c443822506060f42112cb0f03da2d9c112833d003201bc0368b6d056615c436c8558850f217c418891710e60a1a1acc22904aa36042e98a2a860b366c0ff8d73060a36ec1ac82370fdd0d666cd814d06b2370412881ed032204d4172903f055636fc0bb90150e7a2c8a1acc3fd0f2a0e741728190860b09446d981ff1ae6077c2fa83051b720ac41ac887511f220d40f942b183fe35cc2fa866704a205346cd81ed03be08a46c08625214a355c5158d8b0ca2028c13d824d109e241c41981f9208e00ac01f8d631b6e04d4172903f0562058c1cd83a30db6146c1fe879a9457094c00b822286b30c146dc818304a236cc6cd81ed14560c0c18483591b010a1e0c182511b6605346cd81ed18a6094c12a8017001e007c01180af0bb6197c1598d571b7a0c0c0bb828706aa403c5aa83ad158d28ae1f583548b7f02a412943059b3607fc6b982370bea060c12881df03e620c448b8873060a06421adcd9b0e861cfc6e08dbf05ce1e4c1ce43059b3607fc6b9823704a207b409a82e5207e0aac6df83030e7e0d6a128cd9b03fe41e46b9414d9b3607fc6b981df029a060c128825f04da09ac6c58dbb1aa217d43288037013e0c146dc823703ea20bc4188915122e212c439824d049e16fc6d983bd075641e41aa45bf84a2097c6c5826b1aa207fc6b981df04da36ec01b85f51b360c146dc823703ea20cc48388ed07ee16fc809877f073d16fe0a6825104be362c1358d5103fe35cc0ef826d1b7600dc2fa8d9b060a36e411b81f507ee20cc48388ed1062245c470887303060ad41738dbf0e7e0d6c18190130c720f743c0861521323702182c25104be362c1358d5103fe35cc01b826d1b7617d46cd81df060a288c6c0822903ea20bc48a85bf0d6636f2511c1ed062a0d663128220860b094412f8d8b1b3607b46d98a231456360413d8a3684a3366c0ff8d7303be369c16583051b16098c1308dbb1aa217d401b81f91066241c47683591b7a193c128903d1b7d094636a81ff1ae6077c6cd8da705960c146c582631b7617d41308d51006e07e441a88f9103605340c181ed207e358c12881b1029204a4159503f83da40fa51bd0a51aad0d661828d8b04c636ec1308d510cbe28dc82083591b7d41d63058710a08307fc6b981df1b36369c16585f5006e07e4419890711da40f63c3866a946f0c146c58da704c636ec1308d510b8e28dc82043598daa0c146c581ed04b6007c1ac82b305da094251bc1ff1ae6077c6cd82cb0bea00dc0fc883511f224144198907110a))) (q (q (ReplayFast.packedGroup 6 0x54c8584a378b7228da22bc4570ab121ce3748872a0d719b444cd06b1131449e0468173204521ce27f85a7071221ca892c8c5124121ce3c4814710e5448e392911b8ebe1d8c37b880ca22b42dc3a540eb81d603b401450bb8aca169c85d510f867a1c7c3a4510d92161d1286fc159218140b681683f4a18f1b341fa48a38ef21ddc2f2439b8b0a165c3d1408596e20e6c042857121c5227e48788a28d5b1f8c356875c810b2dc41cd808521c625b44b8911a810b2dc48718b7107362dac3f181d9115e27545c2876f075e25c44b6911516f22e140b98b1316b61a5444f8729202a1d8c3af8a75010a190481f90c6913f2d6c5c285b10b720f745b481c50e42083406f90d50f61156e38090de87372dc41cd910f16262dc41cd910d21c61f643ba85430a7e1f0435486910ab615ac5ba8b8112da25c45bf8b790c6e16bc218912316ee137c23a840d097a227c22551238fb21dd42d6912aa21b4434887c56f21c520964498824a21b448c5ba439b96e2438c5b888af16e20e6c0b981d921722752457c1cd15950e6e5ba91250fb21dd42db8b1316e207340ec8acb13aa2e040b98305115e0d3c31b8b7907362ddc26f91270e5e443c886439b8fb21dd42d6868314461e6c1cd82f30329443e0b9897112da04740df81a5034e443a886cb6912da2c4c8868b5aa24f1f645bc8775060a2da44b8896d0b6e2c4c3e086a516b6088410691270d7244a426f8b7722571a0c511879b07361bec3858b52a2531acc79b51278afe16142ac81bf00d610fa892cb7516262dc4891cb6b17022e1431b85630fa20d3c890c71d0ede0ebc492c74d1212249c2d889250f55447e394911d8e021d7a43cc76f0b620f0439087aa905720ac43c511b8fc615c43928b610ebd44663948762a22f1dbc1e09078a22b05cc2dc80ef037e06940d390b12029444e19e871f0e99444631b8077081a113a887d0b1033141062b59040860b16e41ec8304a21b08841068f1c915f16e435480ef0f82154c813489f915e227a066c0cd0051144627f8510a21710c42264db78ad236da884c1e705f1441e3b186230ab144163eb91038e4a1d7a86fc7e321bd43ee17c90fb05f51fde00588d70fed410638690408a4714042d58522a203414423546ad8d5a1e7287fc23b1af543f627f813d0a2543ee02782049b3710cc6cd48c591b22312457c927115d43e61e590d8a1ef1d6c6b1880ca1eb0c44434888a9b6f14046db50f389fe157c0a386e70b42144a628c50118a10d662808358a1e318dc2b180770862138c22650ef841a2d6a876c5450aae1d7a875c5ad0d061e6a874c7270c821d6a873c5ad0f35147e20e851ea1cb16dc3eb87250f85437e3ce90df0ebd36de37f8db6a1c7075c51450e19e5a124c6eb50418a0216ac82050db82e616e40df8199032a03ac86d50df8cfe19d46d950dd8b5a1e8286dc151216143661068310a1af13b480e50d5851624b442cc8fd10b1434e280904092371d24191c32312354346443888ca19f42dc3a450bb89fe050485d50cd8b561e8a865c47b0b3143262ca84b2a18f088c1934323923a242a190c3210aae0c8a862c76b0dc6430e1bf8788a0fb1cc483e50c182ee42fe2b58194a0fb16dc3ed907ca17b13fc85dc6e10a25132e26580f8961b16142be8b0ca173023481150b78c7e242a858c089010a00a26dfc199032a010c6df50af8e3a20ca854c56f0329427e187909986de424e4359091923a21e2846c4ff081a143a434c92710d1422e5128908919310c449388c90a75420e395872f0bc9148e2b585229123224c4485081925a22d647e88b4a0ff13dc258507d8eea1f0a805c71f0666402a83cc299033541060ac8522a07b029c01450378eee1e7a813c4f109b1403e394875ea00f19142f290058cea1de43cd4dbf8b720f4c6df805f038936fe2dc83d3161e0d6c0d280289b6f16ac291486d921e21b26d9c7270e461792366c6cd1249240e48389029b371aa42694d8b8b6e0f5c3e18597038136063be877b0bc9358e282877b0db9355e28085a90a45314e280852298a3105c28f4b898a02147a04cc1350555025e04b800d01312036322880c96e71bdc38285e496c31f7439285b70de61bf43ba8b6096db1dac1bd878896cf0a647bf4b618f822d4e35086a50bc92c8e2b88194961f16e41e98b0d82fe070253ac5710fe128de0d380eb037d17ae1c285ea945704f417b4a278ada19243b148bf905622fa512c9271249288e2d686830f4124161c385ea920316c439083b50f552306219846e910f247448d4873923e20ec289485f85320b82426c8bf123a2282425c571104120ee48788c0906716c43b487cf0bd61eac48d882b923a24a2410c1730329207e30f87c0901b1c942db86410bca1df435087c08fe305dc0ca47ef8a021c0c32d85e48f731bcc37e85e48f2b23644154765923a2082366c927111519560bb8731064917ae3e785df8ed21e221f3c72507a31c1c1aec5690ebd0d6e0d381c083eb00fc0fa43598b52105c29043578c5e18b42ac43058e621f0a159c1e90c5e1d92158c5df0ba6018c111425191b2207a124c0dd2106364a112c11701a5053618486192175037612883590492369c42f882f1062245448b883b10e605346c580dd1b8240dc112830306ad08961ac81ed0492369c42f882f122a20ec0a68d8b01ba370441a88f91036) (ReplayFast.packedGroup 6 0x16dc1f151dba24a177a71fc0e11c7d43163b4908b0f55424e38e871f17d9219e462886690bf0dfc42f491b92364312187c29907821c8488b9093061d476621984ed08dd475e0bb9022a3ab1c2c3ce51d38d0617da0b2c5ad0d0612aa0afc1650022057a8e8c6e10e91450e39287c322861f1a8e7c4190d0212aa8e6c0af0051472e2fe879c90e71da443948299052130a8e4c76f078a1eaa8e3c4eb09ad44e60319138a38b10242cc51c38d52134a861c6e92185470639487df23720f543b187c30f8e1c1430f8d80a37f36043e051bd809608228ddc71d0e9146e63ef9102a1871dac86151b7913a20e28dac1a701e206fa8d9c43f0ab146c60a38e90a16f42dc3a251af8baa1c42491c60b084921fe1b7887f124546b63698710a35705d404951978b561bfc8cb51a9814a034a8d3c43309a546960bb8198a34728dc48346758cfe19d28d0c4751195467e0268426a33b1654258519b809a4666305842aa32f15c48a35195886212f28c9c42b0c0e12c28a3c7e3228d46460348226a03718dc88945f789d6406a2e4c5c90bed463e3ee87250ec52436392890c8faf1f5c3ba918d8e4a1f028c5c72122a54626307903aa30f155c0cc518582e606628c1c3d9038146062c987a2a19f433c2895165a2ca24b28b0c4ed22c145fe0bf873107b20c928bec593096502460238090a2f71cc41ec87c8a2f3017c04851778032056a414c8b5105143f636f90fca2eb14e43a451738aa61d8a8b8c047008212ba154c72d05521b728b7c5e522db120435184d2a2d724a4443906ea2d3193c2f4863b22cf19b446bc8d711c1459645a84c0a2c71754387444f889e2136426850ea2c310cc26a50e9a1d2228c3cf515f88fe12b248ac18112294576434900aa2b7130c84087aca2b304cc0df515782f200a28aac71d22a71da43d5515191a618e289ac60b085144ae85b850e8e3311ec26947138e32173c38951298bde4002891c17902750d9e1b388ca919f1dd43e247f78fee233a88dc76f0f55444639887c2a1f31804214506f8b4e1dac1c08788a06b40d43a2504780a6183c10450358a6a112a813c6a920131dd43e05007a26a1f0225ec4750979366e394876094e710cc23349278086011c290491d8302245e0328558922b05ec014490f8c82401a3f7c6f50fdd24363ee911a920f15ac89449058ae2448a47ec55d222123ee39090f8901b1f7440648f9865a4022479c2db225523ae2768d9a91cf16d481341f58bf607d246ec5a71209236e0f58a728cf317a433c45bf84c216fa40bc1eb102d09660f5825891b307848374353869e0d4a449c23320690e2e0f5838a84ab07a412a441383be411a152c56b2041084e0f0821283cb079415242a383ca0a8a150c1e50541085e0f082168437078410d421583c20852126c1e30499093e0f1824e8497078c12544018802104a20ac401082907ce0ef81f283f3077c0fc44bf8b5e12fa289c4ff0a25143e27f850e8f5716c43d541b98b6606e23d6c5b10f591ec62d887b0898b16bc26244c38b5e130a25ec5af097913062d784c083ef077c0fb41f183be07c243fc89310fd233646c88cc914f2364453482391b2208a005c907001520664838818912f245c44b4831922e20c246bc91711d522b647e88ac909323f4424453b921e14ea423c90f108d2356487890c90cb243c43248a9923a22a2431c91d10c5232e49388ca90ef249c43b4889911223ea469c88911cd2276444889c8fe7235c3f948bb91ae22ea416c8d71059204646b88109003235c400487591f221d240dc8f91035172648a85c888f3245423c47ed922a1fb2468c91511e5172646d85c8919f23742e4457b91a615ea466c8d50af5232e467857a915323442bd453b919614ea453c8cd0a7511e645384788fe722a423c400b8fe6002a8a7c6170433078410c514d803e4152628c5670b5231428a5c17303811ebe2d887ae8a3f16ac28f481f8b6e207a88cc57122310d6e2dc835a813307b404c464d83c6193285ac1eb216929de0f48a76a06307ac8184a178c1a285a822c1ed208940660f69018a02f07ac80b420983ce0822103c1e7040d109620284248857101421546dd8a0a1b7209dc5070275080e0f38202840b079c102422783d2089a129c1eb04a5088e0f48222844307a4110421f83d2087a293c5010a4d148628085208a4b14042924427880a109a214c405085113562da84d4887f101c21f425b83d6096a6c9c1eb04a9095e0f5825689af16d426b44d38b6a134a26cc5b509b1136e2da84da8f9316dc3e447c18b6e1f023e2c5b70f8935ce0ff8d7281bb03746c942af83da0aba155c1ed05550ab60f682aca00707b4801514982ee40520e2c5b9038906fe2dc81be838316e40e047c38b6e1f0a3e3c5b70f8d43963ba90e4a0fb0f5483e4d638e56358a32cc1eb0cb142960f490a4871f09741c7511189ca44428a3c75f0eba43a43919006a28b15b43248760a2871df43bd86a5101a45065b9875c838f16e40e34fab9f7214347d5513f886a1562277c43309de11ba89ec47b096144ee324875a838716e40e1508ba1161d2289cc041011d2c361ec8b0ca26f05a4188451f8a021c2428f481f8e5e207a89ac7090df22d4a33ac675210544ce310864aa263155c0ca512f8b6a10cc2ac512d8f961da43c486490dbe1d82895c2d505ba3b6a894c1950332)) (q (ReplayFast.packedGroup 6 0x32bc3cbc237046a34bc9468c4e87c30a3c1b385b70b720f841c689bf07d3342c6578229046e08d4947438d851e0fa412e826704d226fc68c8d0b19c20fb42a7853f0a9a1544637809f1a62194468c82b5175233ec1b1838d0f2e093a5d4c54f0a7e15342a88c6f1a3216242be82eb05d21e8c64c81b1154d26fe2db85b9077626fc93c8ba898f318ac1104c5b9a2a08dc11a8d45251a316a620cc8118f208dc11a8c8b251a310263dcc7b050a09e463f4c7b98f609fc65d4af58a9e15441944add80d2087a4dfc9bf07772bd41dd49bf8b6e16e45d48aeb079e2fd21f4c9bf06ce16d42a785510b720a3c14880f9190a0fa464687870f0a324464986c51916320411d82370462310463c8c7b00c60bac10f926106490fa62dc85b5052203e4642828f04c61abc9308c7f190e4a041f48ba8937f0a3c696926315ba346414885b50b7226fc1bd8ad71742038c4ec4d2da4c62b7468c85b50b6e34b4670827f04ee34cc662902f0d6e49946984d2d9a320ad42a6854f0aa214fc12e826304c232bc6988c6f0bea1e1401b8d3703f21b2435b88391a5a34cc3fc8493173b193c3364add95ba0a3c2dc8b9d077230261e283cf15d52e762db85b9173a2bd457c4b9d8b6a16dc1db80e718112b761dd828f17510eee2db85b915ba2e741dd8ad495bb16dc2dc83ad075e2b72808c4b920214a3e9478cc4a52b2b645d181cd15094a4e3e78bb098ab1f345d64c43988608ec11a8cb09887315411b8c42a523010c049527f8c4a49fa655ccab196d316662c8c4c99ab018c1114cb399aa341a655ccab0f0a32ca947c221043e18940318c5498bb018c10f4c5998b21e1462e528d80c6344e312822299ab344c3c28d169987330c66a878519a14a2e2c4857d23cd4a263e68b4886cf0a3c1b352878202016403d528184fa09ec6474367a5022cda1b2c36506cd4a160ec89c0a507074c0e689b8a50316e493d8ac2a4ff088c00e85e4a4fb00a410e8326a4f707345364ba98b6e16e45ca8ad7078e2ea293cc3c3078a2be293bc06324eb18ac11152738b6a16e408c80f8a4e309ec051824c95eb16dc2dc83b9076e0eac57a526f80b60862936c7d3187549ae02f80f6a4d3185431d526781fe035292bc05d050a495a932c7851a6d498e1479260a4bb193c92e52618b6e16e41ef525f80c600a292ec7850cd5496e08b80f8a4b3062403d52578c32085a5cbc3df064926fe2da85b915aa2e5c07189d6936326fc0e489b0a4ab02bc80b52538ec61d7c3208b72a4571c1c915525191a62112927cac3143e073c4e6524d830a280a925c62b14ed492601b81f081fb16d42dc80af00d203f2923c5710ec52fbe16682d11de52b261e283cf15910c360a38bee86170c3429c830a812b15b42b88094817f00e42009059017d49160189000a48717d491f9241a09619b291fc037200139be91f8e6f05ae3b3a91fc2c1057e393291ec7e5223948ee34a87ac9ceb39d47408edf058a3dd2908c041022a484273ad23b1cea0b4476a523b85720aec72952399d3e3c041688fb2a46f15a42d586ff171148d6353843909a545563e69154a46711843008047085548ae2b881591aae48ac29240ad826602b401447a58bd21e92918c71f0c6e1d2a917c56b0112055c0c9522d8d9e41da915c72902ee1d840cb9229808e18042308428a3eb08341e58f1a9b3b2c148fa8ab89b0718dc5894d759b063b8475a822f1ae9360e6ce8229046a360a6cecd9d04563c7a913c5ab0b5a40ea912c6070c161e72911c01101a948860218094a43f0c0490ec135211d486e08b812309a948363048204840718341014e238fb60ffc1cb8b6b1c460e5c1ca907d16d20a645b25191979a2fe414c8be89c471f6c1cb87750f8a388c872c65f1b25388e711839721ca2e027c9c01f02c5388e83e83950fb648341cb87750f8a3e4c71140a7814e40940694e239ee63d045ad827504f63c4c8c88e229f272d941998b689f233e447c98ed705aa392a7c9c2d305a239da7c8cf7b1cde0b747674f779eee3df47ca873f1f253dde90d8f910e7a3dda90dc7430e763dea88ac6e7222948660248162a42f004c00a9082a32318ac8c8511b8e3a446a90ac0f301e200a2909c04d2423029406a520f809e014c29050078f42401c3cf520d855a1b6c36c87c2a417228c8d65209801a0352903c48300510d662b38358a04b0124026852081d747e407550078eea19d480340eb81d605f68fc81c5038605f48125205a1061f1a901c76b0f11480605280f6a3ff18ec8fec8d3107147ee2c984aaa3f306940bc81c0a36f46dc2005123834a448a8fbc1a306fe1dac5ec51f58392293a8f9c5ad23e31a343d051efa1e6051c1be829905c147b631d807d23d72004472482ba22e20ac43c51e9834a1662260c4750981479e34287a0a2af05f48ab4bd985320efc84c8bd8a3cb0f5c3e148c98b5e232288ac55f222a144a5ecc16d17b13a4e14c83bf06fe3dfa414c0e7105206e25f7c6e91d252f661df900a90cf144c170c86705c12f2e824880892371b8c48d4b9b8dc61b845e54b938baa1c52104c04f0c1a0822311c623079e0f14571462395a60f1c5c643cd8c460f041e68ad495b72b6c5ec8bef078a2e4a56dc62317360efc56d462387920ef41e58af48c43188c3108558a3c7228c8e5c5ff2395478614c89e2a3bf03bc0df51dd8b72) (ReplayFast.packedGroup 6 0x4a5e0278206a43f487c17c528f814a03d287cc21f044201b41ab40b5816a096a22dc45b21f142f62af90bc898f131c2cc528180be023a93fc3d5222149e6306826712d149ce0c28e8ca4c70c84194817b20a9496e305804d20750c5e18c83170ab148c639887c6a45b1834103520da41a0f1c1e78b98a41b2ff41e18bb0a40f10ec26d51838c6e2cb289cc5b50866179a674c6370b3a103467444b58a8612d288dc3c7223544c635487750f8219d43d0512b80c6024a82dc92703253fb619187469f1f0e14371878897833e3c37186e117813e3e5e386e7181d3c2e20385030ab133a62af8ce89dc74a0c52f413b82e204ea6a5c53d0a9606526a2c543226134ce20686371fd934be0f681e9064d34662a4850520aa0c9a68ac05f0082024a687cf671f1e0d8c7ec4d0799861dbc1bb8299109b24a4848836e8e9f13fc2ce88a88107158c2d1840d0dc2213422540818102000404147478e8e14a43a74cf58e3a168c3718385106533be3d79081098133a6895874e99c30c0417b86d5211d336e0ba80870325334e0ed89b899a328440e989a8999707a493f4bef867a48c25ecc1a317b124163ee89048f2f07343cb47f3857a48b20bcc179037d188e16a8bee879b188c3d383cc8807100c3f94479880611e2661c7d11985328e2db8ca2991f0e5464745798c1615e21b6c76906d93326022905c998b05fc8c148eb8b6e23aa0fac1df03e9205e131881684130bd4104451f8ace147a661c76f075e32d638e87aa89b3136426b843b240d32ce397872b1b022d4c3e245e78a02179a655c06508a610fa653c173033228dc8584ca38a06101c2b887250ab1324e7cf8de1092e3e62647c7e5191b1c043ce4c8b9916323416782d91dc532367cf8fe305a63bba645cfb91e160b2c7f14c879252221c2ef4c858e4a1f7c9234c81880a17842e8856b0a422e240ac871098f715c48dc4c71831a1562635cf911d0a0ae472a4c5f8b2e1e8262dc28d12e105964ae81cb1289034e00a802301a6036c27b816498b325440ea895c96f71cc45bd4c4f89d60596202840902c9311e2788c3e9887101420485ad0d0612ca61fc409080e470a603c68507321e725d4c4f9011d2e1e2b4852096fb15c428184070e522dee0bb855896df05fc1944b5f83ae25725accd0f12b909661068f12815302a412c4a738fba4632480c4ed14e515e628e842a86db1f3c480436b86da15e41b54b558b6a16e45658b7901ce2d6a57ac1cb14f52b3651481c914f52b26006801701ad2816026860720b50fa64f68c0106cf13945ff40fd87d203f41b38a05241a2b2489c8acd0d5e323c35e8c93190216d42a785b70a7e322c3b18743175a30e434a8c2a959b324c64285890afa1e84646878517052b261b385510a7e2bd45648c5f18d649cc5668c3e95eb154429f8c851a0e49cc6268acd833206245144ac986ce06bc53d4a058aa214fc68c8d0b190e49cc89c8c4f18e206640d78a0493a70a4c4ff40fd81fa22bc1b38b7113a60fec5ad80df0b6a153c2db853f15922b3413f8c7b19b633d457a876319d21d0c5bd8695170d2bd63128ad104462c4c6538063046a311a566ccef04ee334c5668ad1196a316c5894ad18c4a180c102800d04452b3668a8d4b0b6a153c2dc853f1a8a1d8c3a18b7b01ce2b32564c6af0d721acc5898ad1159209dc66d823119d12b46651927718852b262be85890f4241445648cd11986332c5d48cc8959316d42db8ad093a70d9c4578b7101fa16d42db8ce1159232bc4e9827f04ee34cc6628ad18c56088c355800d1a5d274e2da85b913a52b261b388af16e216d42dc81ef1592274e5ac8ac701c60a4c4e94ac986ce16d42db827f04ee34cc662862b0d661aac58982b118850fa61b385b70b720fa45638b5f078e2d521f4c3670b6e16e41f48ac915a10fa61b385b7079e0f0c5b740fd81fa0d9c1f48af504a6364c00b85d304450fa607e8367180e2c4c5be83e8980f0d9c5674b7d8b6e16e45b48b5b07920f2c5684b5d8d2a301a567c2531b26003c69740fd915e0d9c92d80fd07f62dc207ed263071e0d9c2c4857d0f4203f46558b13196608d462c82b11b2503f6931838f01fa0d9c2da85b916262d745678b7d01ce3102932c0af04a5498e1b39263001e094a931c57d241a162492d87a106ce2c4c9318b83196632ac1148cc2a4c70d9c10285cd1b25496e1b38816a41b16dc2dc83fb07bd44e62da85b924b528160c48a048b7f07ac2df502f8cca1792687c1cd12c5224e0f08892999b047c89c4cbf80c6023a658c5d304ad32a68fe8638994732a46518cb104523332651c231046e328a654ccbf1a1e08b46544d3180964832697c5cd040934b630189689977075c50848af86ce16e44578a7a993318941104c918c06312602282049887310c6248ca898ff20dc400807a9893312411c8d0e98df01f4400883698131b143b04ba98b0e15f426e848f0956309257cc46501251e5e0e48a4287c3189411343bb8c4a018c113438d8ca209321b3c3670a9e16dc2a885b9071a0e4c1ef83bb07c2342c13283e9195e1e5c19443bb8b7216dc1c6839307be0ad42a6854f0aa214fc5d183bb04be0994135826d19c232bc6378d31013e194401b824d109e41242fa81f887c316e41dd8c090b6e16e457c83c317e90e36147926107c20a3c1b3854f0aa20e3419489bf1a16)))) (q (q (q (ReplayFast.packedGroup 6 0x4c06b535585da400a388c5ff0ea61c429a9c019003e03da9a8c2ab013204dc0c9534f826606a29a6c0af04b54d2e05681c09b1705cc3ef87251b154d266c593478a8602b29a2c571015b06640ca805f008602b29a1c0450c06081a29bc53706214d06283850102c5416e2b5815720b54cfe36a82ac8347068c0b683bf03714cf63ba87d906094a5e17a9296a6770164016810100f94ce62f48617089218ea99bc5ed1126100444b883ca66b1b843a550d38ad6434a7bdd3351dae3e1c1658f7aa66b4cd477982b91f454cd615b82bf1dc94cce197820d05323c4a998c3d307fd4bbe39387230bca1ee4977532f8d521f5a996c5710ebd2e1e38b8b870e214cae01a81b101794ca604e80c09c9b39341648ee4a64f0d5c8d953258cc2364a646c39919194c8e2d587750f353a9e7538fbf05a23c3a990c5010a0a1c5a98fc3dd262d436638f833d21b14c7639887c8a6371cc412d86610f814c662aa81bea62f05cc0e25315805a17a424b9313888e1002988ce7b1d0a0b64726530f8ae205dc986d14914ea1ca488c900f207e4a3419350dba1b6069465348338a5220ca985ccd503314c2635987c092fb25f4983c1770e5234ba68ac7e3144d334e0eb8cd297df158c5f74cdb822a3452331c56f19b505e60d28178816b198c05a40a78a02029a487c7e3121d450e3ee9142889f1574227530588fa1992980c56926014c0e36a8716a6031f9437f900ea2e715048b952ff8d524b1297ed233008e10ac30587608d771d8436186bb095d4bee34384f309614be621a846686870d0c1988be2a5ef1da43c552f58a0e141415751038fba440a979c7690f59481e23d9206a5e32c5c0738b34a25b289c2b6912c9aaf15a46ab52ef8c8a1d72962c5b508f613ac96287188dcb1b943fb52ed8c8e4bb26dac1011b692f4e1e18bd2a5db190c2f252eb8d0e12c4257847d016a1bc413944ef89de1bec2f2870b09dd471628191c4a5d31aa48e352e78d0613cc25552e588f6135a971c68d0f45460625784b10a3a4602970c5070a0a423a96fc47b09d612c28e3c47b238d432e2da90ca8847108c29052dd9fb21e1c7fb52db912e2382226c077089913a623d84e9234d470e39883d50f8d3cde23d84eb23853bee23d88ea9b7336e477d822b1e6d42de85b8512a57312ec964503d8a9605d481e527b887215628e8c63706921d328c3c17102a2064a683c7750fb2288a674c1410a2532ce65987c2925f181c81d4925809e058a2bcc5f503e50ede028857887670ecc1db48458a86461a33dc889108912ee93d81cd0cf60d3c25d86370ac62af44928a9a8cf707348e8834f097618dc22087370fb219ec5458ce9125e3eda674c5ab0b5a2ad455686e719d124be3ec8775103e192c33f85ff0f3519ee8e887d9069e12ec31b87371f6e1f643ba8441103e192c8e5853b873229ea277c2a90cf61e8a02ac56f02ae0152195c1ed03d20caa25dd2db23a216cc96e808d0ade4b7c0d183ad2572073455e871d0ede330c494892b125e23543ca92d7152a05b419c8d0703722a2c8208ab509fe157c29d874d085e18cc277846f156613d425d874f15594ae696d92dd036a4b5c8e890b90aae4ae296fc1cd15354b760e68aaaa5b707443cb8a0c9437284c0738a1aa5b3489481d50cd8e1a4332875c7d90eea43aa96bc17721714b5605c81b2a3a3474496450d982da0f2486c52d380920572967c16d03714b261488b708e8f0d243a352bd80be00a28e8c7f12579406e2af91d08fe31fc40e68a9507660ce40e6901b07ea43461bd8a9aa0370734536816d07660ce438f888b10d20c441068a8496db158c80d47f1a1a24b1c86f81cd16da1fc42b78ab515561b845368a9b069e18dc1d6837b25912db69678ab51076167c370891f16da2a6a968c03103ed464e8c984aca59f04f485e8ab4a59b1b845b652cb89ee12ba832c0c1171b419433643b7876e2e32960c8cd10f9483e2aa8198883f01a407a4055883e249c812920f00a9465626f9194a17b167c85e47478c6e1d1a868d2c1039a434455d52c58a8e1662868d0d125894b268168746a58b1cdc38983850dc60d141f2839f1f45434696383850dc60d1486892c5250613dc0e68a9b14da0eb481687470c6618dc5558417011a11aa963c1d1039a2832962c1cd15594b0e38985930b0646b4210860509552a7e1c18a9ea2eb14ac8ba50d1a58207341a28a9b15760eb41bd876b0b4641d68688f8e98a7148483a8c52a583073454552ad8a564ab295fc1d1141942a609e90a8a57b073455d52b1881a157c2ce850e97374ac45cd8bcea27f1ccc89f52bb869e0ce459450358ac640d295cc7750fb20f6c3e150d1a1a20fd295bc63717fd4ad63b78bd8a5670d3c1fa52b1856a2e6c3738c32915b1c2c37d85e4893322b424c50358a1e230c31f88a5121640d224dc4e109354abe29888a8a55b23548ba52ab9f8e125c6f852a984c23d2284bc407212d272e4e586e1139d4a9e39887c097eb1da43b58bf48e931c7c19c8748a54b11d43a752a38dc21e228f3c7750fb2479a950c04b245946be2e591aea53f3e8c16b8ee49cdf39bc76d8f71058a39ea1f1c3e307fd433e2af90ce8d6b136c35a84d4a53b029494e4be7a3ee2f9a94ec05f01e94a6e19483210e5a41528c4c05323114a6631b80771b8515ee29d857a924b1c743b783c71249) (ReplayFast.packedGroup 6 0x1d721cec5690ec50d1e4b8896d0e4a1dfc3e583470b9617541ce87170ad220343b1439da7f628a49f0897112da450c1eb8acb27f62b321a3c97112da1f2ca008b1316b61f2c5b28203068e2dc45b5839d07fe0f545b4822111e10e763bf83a2868f2c4c9fd8a2916ca0d1c4b8896d0e4a1dfc3e583e5070a289c5ba8079073a3b6c9d58f9d045a3c6466a8d96a8031c1437b8d8116a646329ffd3111afd4fee9fd87250f96491c9fec97112da4eaa798c303041a0cbc14c8f311e254fee9f48b710f9625b44b8934515964fec57acaf513a94fee9f4829316e14e3e392938f248d3cc62db8c7921f2163c8c648f1841a0a641bf8f15055a026447886d51cb63ab416e8f30a7e708349f953f9810a29ea874d2370dfe16ac91290e8a7ef27540ea8a7aa56b0dd41ca92b4a1334264185472f844231e43979008a56b2e145b592b516c9070e0e281c30aae165c8f253f584422b7410f85d7001a05f29f9c3bd1e2d471643d886d061506a60118027035247129f8c5d50c9544560a39114a73b16749ce53ef83aa275288ac5a122294fb6249924296cf0ea45b353eb97022e143e68b82a00f16ac3ba9006a7d31f4c5c053e797061f3c5c253e58dea2d4a9f0d3e116e14f8e51493e183ae29ea9efcb850fa22e0231ec059088e01f48f5863ca6f30af49bc53dd8946116a017c187005e01fa413c617104d494630a863b11be20fc13c8892904f18ec92888269027186425c80e90d36222440953db8ad62e228d4c041023e46a2112c0a504494b6e96d863ca7b3414429253d78ace025a9eacbc125214f4e0eb8a8aa7a333142cb917aa79f455c2ac53cd8e620ca2261c43109c6130a8adc69522b54f2e3b787aca1ef1c9487b423d841a08f2862c6e10e3a4312288c777055105060a08510897b420425e51b98ad21c1c8dc4ce98b4233a29e4c7071aad4f1e00b80d48937169405d849aa78b15c486d53c382e645640ca53c18c021d6a597c3c50d2a1dbc3d84ac58ada11ba55fcabf07860f145624abf957e0f3c59752978c1a4a5a190c1ed03d20c82989c5ed26254efe2e28218a77b043492c536f8c32194c13c936ea7773d5c79582771c6d4ee69dc8eb3046636e29dcc1ef047236e29dbc7d10e3a1eba721cf3b050a390a9dac5a9082e12aa9d9d38f0d954ec67f38f5d04f23cca867c6e7219d42be2cf86e1215d1fc63bf87f08ebf1ca42b891190ebe17fc981532582e2054459152d18036008407b52ad8ca241ea8aec50520a941660319290961740ac878491b82e606fa2bac76b0dc60e141a282990e3e2c2c2ba8f8f12362464295915c96171c7c1b7909f255a21ea581c0b101ed2c065818b0b0dd22c02581c6e30dce2c0a569c3b320b22b8c1d58ad2a0b30ea41d88ad4981b41640624b7b8b6e2dea5e0c175122d0ece1d683b2972b2f0460b8c0d0dd22f125c7c5f925a12b5e5ca8ad7077e2e3a81ec17702e60f6a263c171207906ee0dd84c6a1cb4c9487287c0a75f045c0df51258dc241bc89290bca75b3e9477a82291e6545660b98199194e04648ac53ab8d664e3a351c2f50d454c4611a822f1d594a7e79482291dd523ce98888f3253d4ea616c8ecea74f0b0c7bd53a5a74a0af41698ed0a74b3b6c1638f70a747072451753a1851e2d6a9cfc3d50e62195480c87c2a73b13948eac40d089d1a8e0c8828f189119fe33f91d484371a8c8d34005800a091410d539b806249bc85690009993099466453998bea48fa9cbc72906494d2653a91490086058a414c43110514d161eb817322964d240e24f35a68a0712426c299109a21e233ac6750d5e40222adc3950ab534d669a90f91e694e563b5838103420dba9c9c3f707fa3ea22adc5710ab5323634287e3191914b618285971989131645488b50a5a13129a5c6df05f94c5e9a59316a72301bc111538f901a1dec539538d8a0a156243fc76b10fe1e229c5c175010e408a340c6810bc917f62fe875ca713032c0688028a70f05fc0e0507ba0f623629c2c7250f8d40be28185050b1a163c81753838c0210aa9c0c03b05ae3bca9b3c1770ade44fa779c5f51de54a1634384aea4bb0acc113806d0ab13bce92e8ee3a09607e276bc46126cd39de5d78bad0fa62e8a1b3c36713d9296e5ff84e318091fc63e987f085b70b6c9418aa3039627b216dc2db250a2bda16dcee314b50b2600b800f01250b06160938127060b6415f8e7685834e141608ef305923b42160c2c105b63b5a9c2ce4b1c9e0b0c72a5383a70239c41638e8ea7030b7416b82c51f0d4dfe50087cd13fd4df600b800f011d3a5e01f803b1d2d4dee08f804120514de636781e4a6ef17e416e803b03ed4dd6051864d01d2204442853738bde07da9b8c22903ed4dbe10b800504994db6909921108d14dae0bf931d038f165c0e353698f9e4bda8dfc6a9210646fa9b3c6010c95425e2b790970052021c234536580a212b29b1c3d71c454d8602f9200815b0f4c0bf914b034a02b494d854314ee0c942ea9054a2bf05d407681be80ab02342b785a9082e0d6427a805508d2054c84b80c922bd46ae0ca91ab03214d7e4d481d914854d764ef81d9178539e673c82d1058a3df273cce87057239e29adc12b029147864f291e113bd33466688a42a6b34d649ad8e5705823b629adc2d7057e39e29accef51d220b147c453579b62111c7e740d78042)) (q (ReplayFast.packedGroup 6 0x263c4b3863700ee03dc4ba80e51ab13166279868727692536370901b064641ba49ec94d127925561ec936a929b25340ea89548f131e24443910c904705fc0e241c787b20c140bf81c68bbb03fc4c985dd0046175c00e93a101ca1a5435580f7044e3872069c82318b2034a62dcc6b1f220af41638e4c81a7034c4c68b5985262512411c823128a316c8628d8b004e17845ac8303211e208c4c985dd0046175c00e93a1044e03dc35580e51c3a1a544d14e1d9c4e38b41838e1ca18b208c0b2c16512c540a604991849e173dec78593a927493c2e7bd82cf2749316e069898c9887008c00e817301ee07125accb5913012d7e3ef938496b3178401385d7003a05dc5be872914ea088c193905505ca03f2466c7e90ae21ca453a930b2052403a411c0d318b626323a7c5970f35034e0698b58861f04f49a540d396be264c884895121d2268c3b785b916fa26042b881731e161c6c2d7895d0342034c4c884750b4a1d3c4bd9117065a21f4187853111991d3e51589970e9e24a43d5836d133e323405040d392ba06841bc876f080a208c4bd8a2b1646265c09e85a101a6267c3e7836d12521d9444381b30f16076405c866725962512069cc8d01a6310a411c1a106f2445c415887d0f9e208c4cf90c5188616840a392d4a2130ebc4d190e912a143ee19a83f4a1d305cc65150c5880a267c91b8996a17f1c1c3cac56b0f2931ae7c88c6b05760b1477250ad8b1e16242ac4f1f8c9e17d462fc66b2096491234fc58518bd1a765d883ab17f9170e34e85c30d3d30e678f8c389e97478c3d04f1fa4da3052715c5ab171137ae6f587431c012de644488529027193c4094b77809e0bbc82e4081822611240404b6384ba312258cc15906b112762d7847511961272516c0a524124802509ca2d142601d458c4a2d80e601dc5164af58f9a4554370916a9457056485f493786663e9249ac935080a48da49ac56921d124ce88490fa923b1f34862482d8b5a432a3eac91d124e023a288c6fb0a211ec62ca84aa8f2b0564292474b82b24f2224ec8ab09391a8e0b9855b87ba070223cc7210f5d0f8e8569244868f0f6491843139e3e38ac13b8f4a85c32d8c99341dd8a0e47a20d1c0770c664e720b6c6e705c102b657a8aca814302845c090ef068e02b45b48b770f9605b456592b507c505b653d87cb21de23c45ad80ad16d20d1c5c28b6b07821dbc0508b810e4225b45bb816d16ca0e54820867f16fe157c2d08b13067a08340d187b1125224ac31f886d03ba0a5c18541a3815a2da43e590ef11e22d6c5bb8347170a02845c0817302da2d94589820d067a41045bf85a10abe0e5433f8b6b03420f043b7896d0d221a545bc81a3212218fc0ee829706de0c2c4378849062606540c8856f00e22dd431b8240862702b45b480a1170243bc589833d0b42157c5bb82930f9604f481f85130f3a1cec0d786830d7a03646f341dd945643ea0d1c0ad16d202845c090ef16ee1f2c4788b13067a41045bf855f072a19fc1a38b850e4225b4485886b06160a5c87d86df0d462fbc3a582f716ea18cc2b7890109d219720b6cb6916d60f041998299222e21ec436830b041a2c4a050d0ef07ca0d1c5c280ad16d21c842d8897112da2ddc3bf88f103061cdc8a3855b0faa29ec5bf8b65126a24cc49b85a1028e13fc268882d16d61dbc1e0907903420df443e90911046233449481b30f6202840b681dd01762d6c597869308f105b63b783c10e4241e484889290f6221f43ca887b10da0a640b681a3061e0c4c1979256a1df4fe45bb40ad91e205dc1a387cb015a2dc49ef8571261928ae36f86a31456144a056d3e114f602b40e58aca815b23c40bb897112da2ddc3e583d307fe07141ca80aca1b716b48e94b779626501c1a388f127d615c43e5940916ee4cb480787231a8a21145b48c9121b62d94801832f21de3c867908eab058e3c4a86dc8f1068e4fac3e58b77265a35144228043281232449f38b710ae2403c39190ed0c9225c44b6940d1596436c90e809305f2017ca07c3f7038950361a38a7b27ce4d569f48b70a61f072c4ea51f589d612ba5bbc34727d623c49f38b7116ee2c8c0b98acb05262bd25bbcb77281140a60bb903f064d2dde1a393eb170a19241db820916ea18cc58994070f9623c42b8940527ce2dc414986c70d7a1acc9878b5b13aa2da403b8b7716ca47d436a935496ef275436f897112da1c1c5b9815516fe4e745bb84af08fa40a4255940b8b061992a04cb13280e2e0c1a38b8527ce2dc49f588f10f96491c88c875d0e4635145b4820926aa2d6c10691f516ca0bcc53d940916d60e0475682371e5550265b48b1316b6083478c838116d547d6106832f23ea3aac78983f7057e3c62a03c7cb068e4fac4788571280a501c985c1772615501ea0487cb068e4fac4788571280a501aa04c7cb068e4fac4788571280a491c88c8557044e018c0cc5407844e0eec0ba8198a80b1c9c3208762a8070bc410153e3841a0f2c34a80e5051523c647893e316e15006434900ca7fb17543999055064923c64788a28a28f16ac2b486ff228d47be373833323dd0b86879837d028e0b829fdc3f71c450d1e1a38b8327f64d8c9fc531380664c4a9fdcacb068e2e0c53d808527d3072c9f0c29313a92b363508664868f4fec1a38a2927d22dc4478c29327ed0d1e3e5834727fa) (ReplayFast.packedGroup 6 0x20bc42e883f005608a41848007025a335c0a783030a020fb40978355192a060c02191d0829f08a4015814d105e20fc42e883700fe338c01f8309106a206c5888007025a4b8466b412f87da263a096c1af060e082c2a4854b052e0c9c5314007913633740038cf10996335c0968c95030a06ac9ad412d80860bcc9a0400799ba0e9c1058c3d09fa15242a5814f192a16ec1938cd7060e4de436787f3025a001c09782190c32187420a861b19da142c453887d06e21dac4408cf307f2413a20ac4150916125437786ed0ed61ce43a0857a8b77141428382e520a9053e0c281ab0a1a053a265c5050a0e0b9c82a4309829a01fc671803f106e200411484cb18890856220863a80ff20dc400807f18ca0c2441c88d30452140410a85bb188a48cc22e8ce72332185c678873f0c7116ee01b82290997016c9de4309808e01446228c9500b6043491b421580fe319401b822919ca08540238051188a325402d810f246d08566728c651072234c41b88010b1a14042bf821519ce185c31d84412326109a10ac50124664e0c622844100b6474a03fc83911a620dc40082290a02013410a8ce724664e0c62284410062016c0c4807e842b140402686170c7618e4220873f233233c20a6c22903e608a42808214805708a410585010a92152c19481e5029a20f4418802b042b17ec2fa8ce319d628149248c64805705344208875107a20c42a4854b04160ca40f28cdf061208a4280850726e200ac01d8c9507d60d540c1815c829b15242a5820b0652079466f8309045214040a6885d105e08548a7821919ce16ec9b8803f0062338c9198c44842b08a4280800100b64dc49b98c450bf6084e673923319c5079615a82b925ea335a0a6ccdf029a33b418485490a96082c19482290b22163c2c6857f03ca08549378281188a31f408c8b592216132c6328ce50222278a0f2d26d19ba337c18485490a96082c19482290b22163c2c6857f0b8a4a1466b81e520ee001c10983c507560f0c94383fd0f862d6457452878b22152c0e08ae4a50b15242a5820b06524b82936ccdf061215242a5820b065208a428285070596423c66b835f05420a8c00393bea4bb01042818507014a4af291bc22b00620b440c38c7f26e122e620088b909cd204e0828812a43b16a425851ff8c32495c33d869a908712e492b8843102203a2846c615006208e422491ff200134e624b8d389fdf124c69d4c398e6e30e207ac01d004603d261ccc391d1e1f346094f7b8aba42326fec5530f7e134a6f4cde91bfa3fac2498fee899f16d42a384cf0b313a3e61c87d10f9e30da6f4cde91fee12447024de9891e125c6ff4de5815e03d26f1cde51bc637a272acc250fa63002479c3db254e0f7a311c8f31caa188c72782d31d1d3c2e78593a51ef548260bb83269bc7123c6f151e98032007c07a4f0ba74e3c2a72ac8f30c460b2c1678e54a3c71fe433851dd8c324e6a125c65304f2092a8e9c10f00f9204e02e8285013a204a84dc72d2135474609a815ca36f334c521919593da07545514cd399a64d7c5064425884a248c9e051818dc24ac246bc5e90c2a19e446b863a8ceb1f6433a516b84fe4dd256bcad315ad15d63e98574a26300cc99b51218abe4cd2726c03f1c99445e016928682cb169c0b249358fc624d2566c77d1599070e1eb81c28ac305dc9e641418ac20502872c73121c944362fa909c9a33141c68c510b822a4a72674c56119d1442616b84128437120410d47118da21c42813c7d9204d34c61338d2c84e309c46984c3f987e020a623cc470105313e6278082a16b29dc2e990b489df16b427743a586420e92862c5ab230142de2af90b6a1871f6489850818ac6474268cc54b1a313e3e3e98f8e9f2316b49734ee58b3e430a770d08109853aae8ee925c912b1c9c3129246873b0e7438b40eb82e648bc075480f8ca2027c44a889b113a417c477880f049e19c41c080c49c9b17ec8db81f49c5b13943364e278bea400270ecd8b17964e626c5c037092604140604cbb85ce04e609c904499033b9c770873b1dc931ae77082331d55310e4ff81d51575108e2d4842296b316e42cc854b03812c362fa92449327022c0c9499182fe4a6a4c7c18506a91e5e4c78797257e2a8a4c7ca5f19762bda49dc7750fb21f1249cc571230922ce5d78f311695178695c82da8107020c4c245dd8d2a0ee43d745d19272075c49d4165870e4da2041c08302ca25744a881d516b10596041829301061784013894502ca22cc4d185d1211e17744c045d182ca174404148b3804600743f088b292cf0f5c8a548b387ae03dc0e145d187a6310a25dc4bb2599034e37087888107263404180d312ba075c4a881cd224e258a25dc3232035112e2b78b7a880b1c340ad4083931e1014041899101a625c427b80cf2509034e225898c8107034c4c98c6b131a020c225c94503b22572041c99b0ac6175c2e8864b12ce0d3c31b84bb12c6112c8ca8691010644844d140839336259c31b84df0ac610c404193d1132e26045b68911114a442c038807912a215ac8c2444b933618dc26f8563086222cc45a88d5113e24b4889910b0896330c4c08079081a268c586933d12a232044cb4d338a06101c2b58b7a810718dc2028d3301061f644cf4c6b81a631ac4a28d5985220282635c99b002a007407f80930ba2175c32589930046))) (q (q (ReplayFast.packedGroup 6 0x23c6a58007194a0114005805f0232024c0f3925d18ca33642c7857f252e33c406b826504d233743d18ceb059e1e1c1f681af268217c41c889bb05d222140888cd712063394367846501021baa06bc007194a002c94b8cf103ce49746328cd90b1a15242bf853d189232448288b770c12339c3b08ce309663374675873f092e06bc557400b99b2001c652858f0a9215fc29e800b252e33c406b8c4919222ddc2e5860919ce1d8466e87a319d61cfc3c38b4f0462335465c40d7800e3294005929719e2336402281e70b22163c2c685030a02141c2bf826704ca09a405b8cdd0f4633ac01482cf0f0e018c0c28cb919d6319466c8007194a16342a4854b0afe338c259849717920ba41938cd7060e2f92005cc7d19b2001c652804503ce16442c685030a02141c2a4854b192a035c133826504d2319405b8cdd19d6027401a81b10052015c0318cb903c206dc91682eb064e335c183812b14c6254c00582311012339c0629233092e338a0dbcceb19ba163c280857f19e21e8c3c38a71156e08c4286821281af325466c8007194a011428085490a7a312464890510c1a339c6718cf10ec2143439f8b47046232e46a580d6830b4624441845d0961053e023892e829b0274995412f8d7a1acc8174007800e336206bc5030a0e07a403180290b221634666808f023202da03dcc391d1e3042015c4472261001e0038cb9005633b493b8c45046a01ec66e858f0afe035c67983ef0d5e33ac3d080a10f0a0a3c59d40d780561adc67640818e7e339a015c007197216342a38691005606d404080d7214a29dc6738613046e1b2426980f90232053206bc0d700561a4403d8cdd000e32e42c6854718fa136c0a78ce70c4a33546228235025d053e2a3858d0d22136c63e80d7005601ec66e8237025f0fb497840d7810200ac34880071972163c2a483fb19be1f240db8c7d214a339c11b81b5157e2c741e38b14810300ac3488007197216342a3854b0a7a0204852928d18fa136c6228199046a062450d40818a7a33cc2a4812e80571a440038cb90b1e16342a385490a7a035c01584db214a339c11b808119e61f043b1814e8103151c2c68691010200ae06b802b030a1b146734185830a311411a80d7005618540a6418581ae00ac348807b19ba001c65c858f0a92018c66a8c5d0c4a339c11b81850f9245ec1fd83ed158106160f78b450d921afc67284b9162631f4148920104e500ae34880071972163c2a4853d19e61f040158cd50c4a339c3b18237029f1d0c5a8402b80f6337467983ef0d22163c2a487c10056151c29e8c45006208d47798b3d168a33ac14986c10d7a2744672846f09c62cfa0a6c02b188a00c49b9883911a617bc31d84490d92339206bc0d70d2216342a3814d19e6020406b814d19e601ec66e86c519ce08dc0a783ed162d053e3628ce70c2a1a5434982370bde00ac36486bf19ca33ac58981f3052220e44e487f911a638b431d414d80f633740038cb907de05340a7862519aa311411a8b170d2a2cd20a7c7cb0a9214f467387630e862d745d2414d80f633741f787cb0d22001c65c858d0a8e152429e84db214a339c3b1812d8e86304206bc691000e32e42c685470a9214f406b8cdf07f633cc09684db214a04be6738763046e1d0c5a4412d800e32e42c8854b025a06fc5878adc825b4e8434a8afc81af16442a583a70f5233cc0e080d7078a0a3c56340d78d2216342a38ad50d2a2bb4040c6c909a501ee06b85010a0e0204024815d04d6089403d82f319e20b942c8858f0a92152c09683fd07ee06fc679932d19be1f0c192873d15b504b604080d7009209ac280850702ba0a542a5853d023e066206bc081000e32e42c8854b192a352c0c28ccd188a08d406b812d275e1e5a096c007197202046a58c95030a3334622823501ae09ac14a40d78b22152c1fb81c1249e16342a38117243631f450d8a0e810301ec015854b0a7a319401b80d7188a08d40968ce726e620dc400812f192a065c0c38c65222e31f464a81ab021a02040a689a4825f339c62285490a9614f41798cf10ec21cfc0978c7d033204340c480811356053608e8ce4825b035c622823518ca00dc03d802b000e32e48528c7d00b20274096812f8312445a096c1df0ffa1ffc41881f7171e170467887ed05ce0bcc66b812b1929035e0038cb900c6035c0038cb900f6018c0f485910b1a140c283812d05e6010c014812f214a02da097ccf10a9214f467387610e7e2d22096cc65192a352c0d5924c80ff111c5a0407b80f632540c2807b1a96001c65c807f188a018c0158a1501af08dc6898ce680ff01ec64a802b0a9614f40388235030e065c50a407b8a02057c2a5853d0a0e058c02181988057141415a82d1057232548308cd6800f082c00382b51a320792003c2290a02053441b8801000e17ec2fa85f90bde338c6758cf119ce28149198c65188a00dc02d810d00fa01ec2208187076e3252003c5050a0e001c1818307211e335a003c00718ca0534417883f005608a403f8cdd01ae04b4622926f0c321acc676412d87ee09ac08f829481af16442c785490a9615fc6738617229e49bc02b805d188a31f4052925d022a03dc69783f704d60f7497f80d680ff001c632814d106a21d411485010a0e0fb40978355192a060c9694007829a01fc671803f106e20d458888751036) (ReplayFast.packedGroup 6 0x20348c743438e4a1dec3ba85b7055a1d7c281938e86630cc40c243258032088a0f2c1e505cf0a3c53d41e5830e2a8a0cdccc51b39059e8f483c31c7d04763ba8abb0b2e059c192896702ce0c940b9859705ce07940c3877517e60df41cf8167064a05cc08e877b0efa1d9c2c785b7068e0ab45f182991f0a0d0c1d387bb03362e9c109887b1e2a21b41d9830b0ae20ccc60b4343864a0fb40b3432582ce04740f281870eea304c3bd87750ece160c1a187b30f6e1f7c61b849502ee0c9483083fb18661c4c5cd81471d0a0d245a543438ef61dd43b391c3055a12545f58bfb0ae222ca0e1c6010bfe2e220b3c16703861dd40e48b0682cf070c0f281870eea059c1cf8bf306fa1dd45f9877b0b2e33141568be3068606120b3c1e5023a070c3ba85970ece0f5c5af8bfb186e0df40d0834b198a07045d78beb02ce0ef414c871f213d070e3ba8a50823b1dd408e81c314a1140e2cb85830ad20d743b1861f0fdd070e0e1850b0a0515ee1688ed28a171acc64245038ece1dd40f287bd0386165c8a587b5099612565fd8b07186e12545f544cb8ac24e7c32a813524ee064224ac37d17b1070e0c384ca823b1dd45fd87b50f7a07940c3877b0eea165c24a8c13188607245838cc503862ebc1568beb05320ef408e8f8a892b1dd43548c2d030e1254271877513a6304a24ac4dd030e1dd4265849509c2274a24acc3f0ef61dd42c98583133a309424a8c1c89971dd46094495a39e2d4a1e3c5530f8d080e008809283cb1dd45e741878eea061c5e781871716142c24a818703be1dd41f2839f03ca080c2658597229605cc28183c707ca1df42cb87b7037e4d749a6915f043e4ec2101c187151507963e987cb030e1254281850b0ef60ab40ef877507ca0e7c2cb858f0b6e2a2c4bd8bb712f22f34406857121f22c8487b820d1e4a3cac1ed903d26ba06fc08c82911afe080c0f2450b830e28c40c393d28a070eac1d88bb2892b165c6628495030e140c54687f114ad140e0c384cb839a2b8224ac50307ca165c66284950f7a132c3cb44958b2e1252281c3e50b2e1edc24accc507221e5a1d9c3571d550eb64a3877b101908263068d80830f0eb410483850eea0f941cf81870fa60d142818f96830f1dd41f2839f04120eb41d984950a161dec2cb8cc5055a2a740c38a968a171dec2cb8cc5055a0e143be87670a1615ec8a587bd175a2fe45f49191065a41e47c28213238915ee1f28a331ee2075c51f82991475142e1c285a70ece142a281c7b71f4912561d68209070a1d9c24a85a70a06142e3e9834520e9140e1d9849509fb073458244958766082455c84138fe2297a1d9c209070a1dd41f2839f0ef60ecc24a8a9b0f2e104c1c882ad16ce2a52209c95d12b20f942098796892b0ecc54d877b0b2e331415683b304121dd41f2839f030e2a521d9c2090eea0f941cf84fd036a0ecc24a44fd839a0ecc57844cb8b6e4c1c5be938e892b075c2cb8cc5070a163c2db8bd7147a0cb42b890f9165a2e641068f188917079479543b384120e143ba83e5073e1dec2cb83b3198a0ab40eb848b16ce452c51c448b83ae1dec2cb8cc5055a0e143db848b1f120fcc7b8448b8f7a1edc2cb8cc5053225fc51c8981271d10568588192876708243ba83e5073e1e5c4b0896307660e44209c7b70f7a4e3a1d9c38507ca1dec1568ae707b62d9a1d6c597076633141d683f987ca1e5a1d6c3b3074e08241d6839107f21fc40e68a9c87f30e9c1d98391075a165c662820914b2169c2cb8cc502ee1cc43bd87750ece160c5798f8f124223148798aef07f60fae8308324875b165c1d98cc504120e143ba83e5073e1dec2c183ad07f2418453a83fb0e262c041f58fa287f715ac62943f987660e9c32a43ef8de22e221d9c3a707660eac3ba83e5073e08241c2877b055a2d9c5c843b387660ec45cc43b387660e9c5488ae307da075c51a43ed8b2e452a1c8c77b0ae205dc32a8219a0c20652104c20904320e421e3c7bd0f6a3f121c8c77506110d5613b827f1e5d0c260e68b06843308643ba8bfa843308243bd8597198a0ab43ba81e107ca0e7c10c829917d508662cb8cc50eea08645f542e78f6e070210cc77d0eea1d9c19683a920f23dfc43d87bd10da3e141858baf04270a1413c8e25269a3d0a104c7751575079611c8eac83c30ddc54f41df870e0dec54341b78a0e45720d7d0c72315061e196837b030b0a647b8414d82be46c203fc07f1a723502097c5f51dc619b2095c5f52482104a06bc76b03424b041b84081993a351c2868d3a80ff12447f7400b90324d6a003c007194a01fc1348ceb04ca33741338c65001631142c7857f19b2020467887a30f0e035c08689cf051a0fb459d40d7800e329466c800b188a079c117823b1972339c3128603025d020666c800b188a001c652807f04ce3194016826519ba152c29e9297192a065c16681b1030e281c50182eb045e08ec66b8cb919ce4d6c852881b18fa202c080814c80ff002c6228007194a152c29e807f04123254a01927919ba31940d88cd9032e061c0408a0280ff002c67880d7000e32940278cf1188a151c2a4853d20a208146718cd90c06339c3b0846d0e7e08ec03f40d799b2002c64a854b0a7a065c0058c45030e001c652850120a2338c2868a1d010308bc11d8cb915a2339a005c00b00be001c65280450232)) (q (ReplayFast.packedGroup 6 0x18f6019863c89ab102426a489b880e10242698082910b2dac1be8a7a91030a647be487f8b3a3dea3cfc5ab0eee1be43cf44d5880e1354041483d907a483456c83c5161121f62d792a490f7164c91a88a289ab13c426a4875802600940b148658ae250143dc92ef2659217e0c7934118e1210600c800d02c520f69068af0907720a49a7483188f648d21a1ce790686395a310c6210c9520a60078f928fff06dc3ff48259d4e209416982d51cad209674382dd1dcd15ee412857b1ce5209615c82bb1ca120662b8900e8afb15f42c4879a90173de41638fb88fff32ec2cc47fd8b96458a3f9c28f162515861ea85608fe305fc19493d1249607123f7c15903211fb602f80f901ee069c8a5937c8f930d5c66a47bd803e488a3ddc5f900761fda3dbc5970b0a47c23dac769190e32d23d9c5ad25c51d063a08ac28f53068443f477da3f205fc0e2899127fa29da3afc72501ce1f0a3a0ca6d0396273239cc0e522b517262f885c88e2705cc79a914a8ddf42449ca452588521492376c2ad267e1b6499646eb8fb2301a170c2e1064d1b3e2f98503113219c22e0c2b9057a3c3a0e7ccd10b821b3c0e78af68d9f33440ed85c08d7f057c8e882f887932b4c56b86bf077a0f2457546bf97a62b9232ac4c106a21952349ca4f03ae2ae232ac34d066a28ea30fc689096518762b687250fba44ea30dc5712239170666889b103a22702285c2eb2459140e2f980390801132e05780f68983130450c8351144113062608b27067e2ce2260c33706a22caa24ac7c90d6e1f0a1ffc5ef047240021fdc65304f209321f6c5ad09610fae08b920087671ca41ee43ad8ad215621b4c5a92279019e0339072866337fc0868dc083cb1e842d680d48303188c8308f0a82cf36bc6d887811b5504fe7e283691f11039e0c387750fc2039c1eb84cb07fd04763bd877d16a64812073c16703ca06041f5813f0ad2164c07a80e702ce079408e850b070206841d683eb027e0fec3bd80e7055a079408e850b0702072419885690b2603d43bd895f07d904fe1fd877b01ce0ab40b381e5023a142c1c0815f0766125409f8e71053207245734495870206843b38a39145e0e4450f43eb87f6039c0b381e50a1604743bd818107d6072457383eb055a0e0419843fb830e1dd426543eb942236748fb8a388767059c51881e503922b821d6d18f0ef61d9c40683ad1292252c1c8c32f061b0a64109418187f62b82073c731030e0f543bd80e703021f848e186a50446498a0cdc00d22ed039e1c881670a16079407383c32745039e3ba81870fc2470c35483b307221254186869102ce07940e4819b01ce4b0c27b81cb1351039e08e81e5039216cc0b3850b0342169c3b38a4b145e291c52480e709be130423a8829255e22c20cdc18707aa059c08e859707d61b8c0cd43eb830e079408e850b07021dd42658fc2861b061c1ea873102ce0794285811d0ef61dd42c183eb02be1c4c0e48a4d061a0f0c51743eb8ace0fac629449582ce07941fdc1c914610da61b48f5c8767061c3f091c30ef61a941ea8731272e406419292628723061c0b381e5052628440ea89c084270ef4106909882cf084c0c387e10b06165c4b3850b03ca04743bd8775092a04f40a3850307660fec389839118620f54149939f0dc62eac0b389fa87671f842cb89670ef6164c6428571076603d440681ed12e63cc44b245038b06165c4b3877b0eea258c4b08aff0a060fea24ac1870b2e259c28581e5023a1dec2e0896312c2140c3f0859712ce2c1430d849515cd186e371859712ce1d9c199885f10c221dc83c85c5877a2b622e0c18703ca047428583810ece17045ec83bf039641e443d88650b8a0a4c4fe45c58b2e259c3bd859318f6321407a86df101a217c19789648b83061c3f08495030e07940e5829313c516ee7f6906e8767165c4b3877b0b26321407a880d260e25fa1c8cc3117ce2bfa1a1cee705763b62109c1e5030e165c4b38ae10396277c1468b64830f079408e850b0ef61dd41cf85bb0b82084c0c38303055a1edc1c082991efe0ef4181859722962b5a0c3c3b304261edc2dd818707222f7a109c3b30b76061c109897d06862f7a109c5c1076616ec3ba839f03ca04742858381030e1dec18182ad0b8a15c439281730606165c8a5877d0b1e16dc3de82128b8b0474285877b06060ab43ba839f0b82061c57b83db1d250d0e2db8b7d0685122e2458d7e86870d0c9c787bd0ca916ee2e281870b2e16ea2e2c77b06060ab40f2811d0a161dd41cf85c1030e0e041988a428767061c5e185c50766061c3bd8597055a0c0c2dd45c587661dd41cf81e5023a142c1c081870b2e16ec14c83311ee20ccc52245bb8f2e33145ef43b38b76160c3ba877b07f641842b585c1073e079408e850b030e0ecc96482da87670e043be85970b1e16dc0b98cc522961ef43dd821387662f7c5d182991f0a084c78a45bb8b821dd41cf81e5023a142c1c081a1030e1dec2cb85930ece160c5ca87131a4a34842e28cc5055a16ec7c345c585b6304457b85a72572302c0a390f3117a231c41d88cb104a247c0d9878d0172199c246907f1ca917060c38bc28b770a645ef450b830e2fc40f2850b052607544f2450b947a165c4b38af10526072c4f240f5880e020c62380f50d52136a281c80d1909132e14783a2892b0f5426591c287db) (q (ReplayFast.packedGroup 6 0xa5c5cb46e995c22bc45258b0687f32b0c1fc83e515c22bc4573808903421dbc14c821325291aee2d08ae115f6051c1c183410aba219a30dc08d09f22b12184ca8f0d761ca430d81cd0611186e3f1861a86130f940138a8f0d7605dc39482df0ae2168418482db14ea42e445887cf027a2bec2ae8a330dbe302440c46bb839a009c54788af0ae21dc20d1c6df03450ed60aa81fb05ed0b7e0e680f5004e2c220d7cdb324a503be51f83288173037c26b402781ea2a3c05c81d9004d02265108b2906822eda013c027011203bc3f181730ae216e428481af019a1ca440c8d150dbe248c2d089df14b227dc4fa89cd028e1574206834110ce34340d9c29714c506be1f283b50dda0f748f089e313be0cb47b9402781de142401340898ae228044d189a12785009e0b98571032a46140448163004e20ca077c7e30ae2447c07740b9951e03d405c81d90a1206bc4cf883313fd06be28481b3153a1ba44bd897913be0b840d741b38a12268c4d08bb114020b8454340b983b22a3c05c899f133a4f144ff40b985be2a3c4c2876f03422a7445881730ae216e407a85a10a121f3c9928b23230a04f40aa80ef0e524c1c1928b7d13ba08444fc923b12521d94443887d0366237489689f701721b7c97e86ba842305cc2dc91b50422295c01440ef82e62c8c0aa8571230a4c941f283dd038a0d6c02f8a3501de25144a08028946b28d407b4985930a279235dc7290ae21aec40c42df81ea2a3c4d189a1278a28ea0d7c2df0dd22c845e78bb7066a1f3c0d74a358ae228d255fcbed169a08345d84aaf9fa23bac1168f28891b12340d94a9f8c9215b44804a4b875e1ba2473c7ad24761a444738a4a951f0f945478cd2953b0ee41d78b98951f0a448714a8d93be278c41589e4950f2ff45e885b90ae20f941ee8bed0532452c8fc8591055643e49f98b4c85c305cc2dc8571194e0b840d291de94e304f45914a63947e0c9a52cc37907062ef24c2c983130a4f124f0c15514b10ed61da83af13c129661cc81fb0601295e4308bc0949312143324a41a1fa0bda51fc55906ae4e4251dc1d9140121d60ec89fe906705cc2b88b2310ea4562170c1730ae21ca41928a752692449c283813505c11ba63e783870b421ba44198872946b04648c24a33a3b6144a4c0c647210525de35490d692c300fc097490d8e5e3cca07ac0f5101b07644fe829117011fc639883d90fe11d7e02f84ca8d5b1cc41ec8b6e85fb010416480d481eb03d417e452b83ca09ca1b5c1cd12c1061e1b582aa81eb03d41f2818714e61f7439286b3248d0dae00c8171236503d60e6836b01ea2584482436b8fba15c4a028725144e43a4482801b00260dac21f86a911ce40a21b5c1730fba1c949238571215a1acc53942fd83b21f7417e875f07ca0dac1ec879687f30de41c18ade86d70bf42d0836b03ae0fe436f8a31147228f435681470a551ab6518832d14710fe61f2818714e61f74359875c86d70f940c38a730d52020c1ba837907060b7c4bb8b610d590bf617e83f881eb102407a42fd86560bf41ba836b0a8b1f5c38086ac86d7075c1b5432b8fba1c940bf83d906560d1c4c086a901050bf62a28701265e020c3ee85090eba0bf49d545d1943e0cd451c45458ba21c940eb8a51145e253c51c8a3d121a06843b585410a8a203438286f70eb22d4c53985971b0206fc56e8630901b253c3ee875d101a287c6b18335052e084a2e8cc470ba10bf60f68013004a079c0ae82fc94430cd41968b2091f3412c88648b186f20e1c5fd48618b2206fa295c29911f2219c430852b0a5250023b8cac315b22bc41d583e507b62b9c19a820d1a1243e478d46e587ca46da2b9c44911610dae1bc838714810b7e1c18387179d08468da80f3005105ae61887d11869050e16f830b06d61dc43b9816b02de45d40a18211048a1b9216fc37903420ec414c900d20f20b7c47c830b06d605ac0b785730ee21dcc2fc8211048a06cc01b87f6943b26446054a1b8c9e04aa50cc4810cc923fe02188ff012528565be87128ddf1bbc4944a0f801a4f1a262c5b108ea1a5491d8929098a24b2503c0e724fd281614780a093a713ac86d922510f5273e597869501ca3b824c8c28f16fd047608e8cb2819b05dc06648cd8fd223323ffc84b1272010c2b893c5139d0c962dc930716fa4f12066c0cd189e16b42b893070e521f8c4329405265a1de423e8a230ffe0c9c192899093a3017c90349cf82c6009401391589377418419349b19146288a466c571280a2332288c3d9023a0c12066c7290b5a313c3f1911f0a221c042a28d2f019926ae48289a581ce29ca340c7e1268919de33b8680932315c4a02822319aa00340b1819689b7136c04140cd8fc6243c3ae40c9819203324c7cdb30ab126063ee91430ebd133e1168d7c80d701ac2a38599099e2c0a4bec1df12f907861c281e083bf077c5478379177d25f65dd8bc707022a224b3cdb11dea08e47ef495f957a1f3c55d49538f721e724a5c17f037d25267a482771c51251e5a488c7918e2cda497c4931bc50b1673e8edd058a3dca48fcbb10fa22eb2481c6a911cf03bc27884d711ce165498c48c78fa22d32459c6d10e69135626a8f7d1db20b4c7ca45c18b9e4fc226ac5c11dce0b1c7df41a9810613542da80ef0351036e006801701b522c602d861723d9229e2a085430c61) (ReplayFast.packedGroup 6 0xde46058c110a0215a43948559085e452453a80431782054c6538211005227b460281a701ca131439c81bf1802137490085a925d519ee0138a4314a628f45288a31142228bc1e285c902fe0f4c1bc8991149e15a49cb82970f521b7c3f4900e8b9321cc77285290d76246226cc28f09b114ce5298a39116228f2298c28d138113660138bc317be3054246c82b17e10e1e14889ec86f31b8c1bc414d829a26421bcc5a70f690c46199875a839b02ec59940eb8e3e0ce43a6408599861b349594027839a076401389c1004e0212044c56b032502161488aca804f03ac18880270fa21e9c04483e505221a2c0428b1307421fac1a78fa4862303ac0ec8a9d004e1f444f28379198624c444892b31399091e1a290c7198508f65b48b6509b22daa107c151054e448a0d4c65300b6186413c8143842e19ec34c40a781b216a405340eb951e03ac3f88b8503b20a4450040eb83b203ac107814305222da20a1c20f188e009c95d867d03420de40a183e50e3e0a444b68b5b010a2e0c589876b0976084c5bf82970ad605640d4420f8cfa050c0ec89e3070e07644ee89e3139a083401383390e3e27541bc8173041e27ec25d887507321f643978f18841f083401383390e3e07644a1893f03420de42b5904102b221d40c985a70fa61dac03892b30426222c446888f053a0a7c43488770eca221c423816f06220dc4901878b048208f42998531048a091c31a88a90f7612342e4414382860284148820e828705cc1078a370cfa009c0a18b9112ea241a0a1c3e502860a4404241438756009c52c89512566222c446888f052221a443b876510c623545b4896b12de050c5b2495196962c842928b28841f19f4013820f03b2278c4ef91ef13f614042b591e113ba278c0b985b9139a43e40ca820d01323c4a33ec1d916d60a444f240eb804e0f948498b8517da2ff43498a0107ba0ce41bc80eb186a47bc25d8bd118760e6455f867d1e49241e4b98b8b120e47bc5d5494f841a0c2a3b9c773048e0dc2107c34506722eda0b7c20f02dd050e013834507560de438f82992016050c83c4945892e3f920b7c16f0621250619c902d0e9119de33b84aa817311cc05c475b8b42051c86741879146061a25dc59f09751ba63ee875a89b31dbc37441e1913613620efc1e103bd248e2f48b9c8c3f16b430f465587ca195248ec09d1c391a0e2cf868291cf157c48e48dd84664ce21ffc03107fd140e24b8502828316840a044238ad6108a426c04d27b9086e276821a81131cdc044480d8d4a1a8435480830bc91f5e3eb86a10d4a4cbc04187b88fff34dc69a44bb8fa612ea3b8c23324a11d6e44d93b2898f154426341bb8b6a06ea374c3c110991a7604e8d8a8d272a7434e46838fa64b3233ec1e927e919d613f90108c3b01c49dc45758c2a45a2292c3a90ae913f674581ab1be5136e399841486b30d641798c50882b154c396916e880f12e414291fe870f0ea41d889d6870705cc5154337a3c620e2013c1d9004d0cae34184f306d64ed20d4d123066d009e04489fd011213f41958027011206a4618436f8b6a1ccc93d436b88fe0d6420b84f302a6425a19bc173146e1052195c0890d250c36477866c83af19d43608c3e83671f6480341a9933626640b991a2833b101c20484da830f0e6433e90cc82cb3e847a4827f1c5102260e6802707ca06cc044836b15fe1d2c0b283df030e2b9c394817714ea4524194815327fa33520c3c1cd15b20dac3a58ae1070605945848af10ede0684196830d158505964b18571101902262b881d90b7205cc0eb8501030e02244a0894513ba0ee44f281a10ede06744f1872914ea45242ac914702ae054c5e0842f10ea084401485a70f9e27e40d3923b037e24a406f92010162221c262915b02ca27dc26e8667243906763b781a1077207643a589df070625144a0884d0f9e465c43a4089830e1e9c3a581730b720f9451b922f0ee2022452c83dd229647e40e28585033a165c07681a9005225e44bf898312e625943b7830c830f1d2c28085b90ae207641b78a0112822514392832b134a187419b86a90d4a061a1b7c74b02e616e42b883e5146e48bc3b8808914b20dbc07590e90dd20cdc4bc899d130625cc4b281a10ed60c344bf43378fba1d6c87b40eb93420f744d180ea83af27ec4cb89950ffd06ce0eb8027149a25444a7852503ae28bc1f2879711ba294c1dc85690a0216e466983870ed21f3c473892921220cdc51c872902fe28f40d081b2866f075c1f28797145e237452983870f9e1da41dc8cd311ce24c44488303066e0fd246ec569129e2544406d1030eb71f74392875b0e0e1bd45a989a48a4b451c528436f8e9615c4156933f26a202642e7808d1aae14920d9c1b306dd1ea62d387a88c3b1c943ee89a50c3a1d6c9f2474b8ae21c1c0ac874b217e06446a2880c915f020c278889a8eb715a438186450eb5174638388ae866f0cdc2e8461b8c92186a211c157084522be87688ae8fab14043ea48b1905628c2457c70702b242fc3a5828724521d72419c6b91fb1203691487608ee34c1c5be8906866f0cdc1a68b288dd315a437f910487a31ca41e846bb944a454a1fcc40d1f9d0c262d791a0804f009c40642df89da086c91a88ac81eb290417c402786120b7c547802701ea073437483f90fc6206436f87291a2a0f9456181770d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c4315924b0446414471e80571f9e4d5c9898033113a200c03e8109106500060548f5d0ca2121c3668db124ee3ccc11692771e66185c0548f5d0ca217a433688e911da20fc82488e31c4e07cc31c8001126e453a366c5e9090e49041ff465f8d6602fa126c031248a20dc400805b042f044c92c40a98cbe02a205fc8051fbe085c12686091b6209a413890511bf23f3c9ab86cd0bda02fc3608fd881d3016408480e8849b3bd4402824d1fbd1ea63f28bcb247d093612687a91625201635e8216849b085c7f38085090e09bc1318df91eba1b3432987e510122014824905f049a19349d88e3d214a25121c6c9071e65085e7f38fe5010a121c10b8fdf124623a482f838d112636c444c8f3312c63d7432683fb1c7a027c6fc82672351258e12e8b13120f08c47d24899808a34a4695838f00c63d743268e3d023229dc940809318ba05dc2b7835691270e347f38085090e248c477906311da415c474883f26263f3c44c8f330466224c92b93b11c7a09749324899810a121c1c790511eba099c6fc809f005a03121c6cfe7010a121c49188ef20c623b482488e920be3bd41ff8db1071a3d743268e3d0fca0f8c6fc47e5806e42521f1c05f07d613a466d438d810a121c49188ed20923bd41ff8db111d220fc327838d1e6608b49cc92571bf238f413091a8871b3bd41ff8db1010a121c15880a91bf21ea492142179fca3f9c0428487042e34c43018df9071a36c49a18b631eba027c9468f3307f6214483180c5018600d401c80ff1d223f3c94b923308c216a48698096871b34c46fc8fe7010a121c016838d071e097479987b51625085e7f28fe7010a121c77a82171b620f8c6fc80370fca0e367ae809f018a201482f864d071a38f485293b08fcb3bd40428fe71fca085c6d883e31bf200dc243928d0eca38f404e80c5101241249d693988ecb046402f84cb09d2024c363917087c73bd42fa864f090e4dec7ae83e31e6618643b28e3d275a41ea3b2c5f519b611042308fcf173a00fc44c840087c7429471e864d20722e7210bcef50bea085c6fc876507c63cca3b2c031010a121c1159245106e418c3f243e39dea00c48528906842f17d47f389631eba1d9479993b100b608ac30c83e3042d1d968528e3d0eca19324b1c2610eb62c4a4a8d1a91c79046e02f811a90e7018c43949459fbe17bc3d4923e92873f7c49fc23b1f49241e71e80bd101241243ad9398916312dc37748759072234c93448738082048457c4863891e3932423d33b23d618ea304c60904d231223ddc09d020a1eea415c039181a10023f2c10d018d02fe0878491017d046e08d80928f77110c24885ed017d1ed61178fa48d9b027c04e86cd1eb91ebe4d789b70d2a26f23d4c2371f4901d64d68a0300ea29a23b2c84f20921d923cfc9b514d601dc55440bd813a040405e4765961a1d6e11a8fa48e9b2f7c5d1820d166d1bbe22084fa8d9b40c471e42e79802302c2068bfe810b02141488a7a810b29ec54d82e71a5234ac1478a85154629b41d58fc50d9a0f6455e91b70dde021455c46bb8e0a40ea33ec0730d7519860728aa0876319841d88a7f075229f2330ca9915020ef454943b187560ec454843f99f9e25146fc43d18cc24d32173ca5f05ce2a8c556828d157219f439492c7223215c43248fa514da2aac1a08a8b07a20fe455a474793b601e44e146ef8ae21ca488c8a75229219249ea46cd952a2a14536820d1e6631e456e88db1fce38f413f8f5c8d7701d459f40e3935201dc52340e181c2038c541468b84ee3cca212d2771e650fe621283f88cfb0f241ed8fc48bc31b847f64533816a41b2298cfa51dea4eb411a92771b61034e38e876901a5136643c83c10ddd131686a87ae891b3bbc15c8f82870f04d490c423d82e636fa066c0cd03920e1c262848d14522334246823c898b03342468b8516ca28a45c0871d16d608f488d892b11aa072c4ea92d716ea4204589448d851e0e1e0668027070e2dc21cbd26127f90e1e0da82e185220b6a146c1b50bc1069e24b8fc88347068c4e2807913cd068e03a8073166105368428d72819b03340a681a31596075429841a38346131411e41a383460754262828d1519068e5c281d5051a28020a6c0cd004e2dc401381d5070d03360d384d9029a03341478acb085e08f2066c4d9034e0534013898915ee26342dc839717be123417089ed004e302c39487e3019a3454923881918022cdc0d18bfe891b26344c49146872f009c60a848d178505360138a43146228a43f28397029a4c0429944d989b219f41478aca8cfb1314147823d970a2dac0d0823c8bbf1e7c1568f8889b313640d3802716e22f0c57b8c1518221c745f885df181643cc45e8a2523922e8a2efc0270bbe2f0a33dcb0b0e8d177e0138c1517e220ac5ef8c110e3a2e8c1e291c9125623542d5856b0a021c740b985b9004e26344c4905b0bbe2ffc28f913f0656300420a8c050b920e1a20ac4ed082a44e22efc71d21022cda2e4c69509c2039467744d9834e28445148533147a009c52183d314a60e5c51783c50fce3f120d3c027034e2dc45c28acb16d60684262823c86f3169c2ef41a789b219ec0d384c515c22c1c584883d06f2233458244c587a61df2217c3d3064216e450a41a782ee009c6098ba31786262457b898d182a2fc41cf85a70ed216e40d083c50b92) (ReplayFast.packedGroup 6 0x28be3248a2f05fa2684523ca6d004e2cda51aca351483045c51ec35514772a1451cc027174528d614a8a350d9628e451d877f23ce1e7468385ab24b6123c4bf8355150a009c1418b16947703144da8e769473237c4da8946946b0a54363889b146a28e43238a3b071a39dc1aa89fd0226238c9b08efb242128ee8f38d070eea40242c086652106485c01080d4947328e41c68e7706aa27f466d811311c528e680491cb226528d646f894306aa27f401389ed0226238c518ccdb26c213a49084a2f94461e7437f85ad0b26466c2554a138c56284c1114a218ec615b404b4a15a4ee470c62e4a13802e405a222c28313421b1c91484451401284608f80412255280e1148f9e94034a7c7cd49a7934e369a4b1c9631e5127f67948f5504f23f524e0c2d31fad26864d093ff1e3126864d0822b26223b6a4d0cd6f0452365a3e9c38d13fa138c6158c2d0fa630124cbc9a117fd238e6c489971b5908260f3820885070a0c4718f9d04523bb24d3ceeb04563ca24cec5cb044526568338922928b369c6a781051aa91dc64a28f288e8f284c3a389a68cf323a4476905f2092197c33c8ebf1eae08e40fa46798cf20ffc778864d1c2119e67ee864d1c6d197e4ce8dac87d701a41f5448f8916197c2478fcb1f9a3c7c6d2448f891607d42fd88390ff219e42478fdb088e1dc2247c66b20263d6a222c48f1f96123c4ca427584ea27020ffc98508d615cc60c844503fe3f42222c443088a36a24a4c9491e3127fe4ff81ff83fe08cc79449ff888627f660e8c1b0fa62ffa4fcc4e5167d27de5a592891699278e92a89e313ed27d64fa90e113b608b42498eee93eb3f6c2498df28ebf0e343af89e392de276c0828e37045a38424edcdd3045a37ca4ebcfd11dd608e46d349d5800e320c13b8cc08f9f2d2c59b87cf16990a066aa82771b1109d61408e1904ea3882140c28104f63c4215dc9c31da20aec72749c385720b4473849c19c623c9413b8f5091c7238c14146799b5636b433c8da88cbf3bbc7788eed1ade197c774497392e63bb46b7823b1db525ce4e08235046e36a221cc79d0dfa06741aa8973087127067ce82391b2d26f67ee8f5704fe38da4dbc5890b1e333462e8cd500c6024c0bb8463227d26d6245897f06a910e621c895291c708c41168eda840b088410f85cb001a081204ac04519aa018c04a94048ae726142b988e31e5925ee2478fd312f637d24cac4911be915ce4c2878104663f6c24b8df284131c948c6875d22e618c410440e381c615cc4e6448b932a122a4d1c21f0442005c6584995932a08b41198d6e8ee33f847ed8eef1eb236ac79685ef0ee1268660e87cf183d267e2f7823919520ffa4cecd890c9a3552071c0e3135201e44fa40e380e6038a4cdcd891b5a09fc6aa499997464a4c5d7499784f235fa4c1c9cd1306287a4caceed1b5208ac79543ad8a020eb24c2cfc91b4a08cc793498383b62cda13ec98304fa3cbc13a8f5a93073d447e082791e491f1e41385b724621f1c2a190f892ff336c276936085073cac75682371e3109f6141827d1e2119ae327866b0cf217d477644399b6618c421a843909f525ee2488fca92f309cc050496f9bae041470c448fa556124c2478dee92d742943128cd51c7236ac02c84b9021245aa4b1c1131afd257e7948d7f021238621aac3551e5e3c4413f8e1892a33f547aa827f04f238d48528f2886ab25441aa82791c7525467ad82851c4125167ea82851c691b5e36b87348047008c62780d492872a8c49bcab90fa22af248fc7012459239683883691105238e24b8dd691c32a8c55c87d31575237e48f8ba28e0b34b482e82050e0a1d7246bc725144d22762b69404913316e49e746278c4e1aaa12bc01704ad0e361c689ec912f011465f4893922a0c9a3f2c7e51801218e52a80e1135d03160628b369067268c4c687d11335050e30c8142818f1bc42d6879d0f424a848be40c38096014c25940038186000c06348278a92163c3e046dd85d21b72404c7630eba15a430682f50e2d2016057841e9007257c55147e5984e1f3c61247819a9e36ac24b8da48ef74dfc4fe439d8eba4634392877b07391b3604980970ae22f02203c64f080d19f65d88c55175d197e22388d6818b03145a445738cfa287a212cd231a36143464b438d93fe1f4c4fe42159b561e046d740c58fa62d2a05fc44310c5026e2fa9241161902162238e4c80fb1104214403383ea3f2a017c0bf0d5e02fc32f8fdf006600bc019865f128500ce0198085017e3f9432f8fdf000217a4243807d1b6249dc0228f330c2e1ae4257860f16c63d74328907b0cda38f4476811900be238c10a809280fb021405f8fe50cbe3f7c0008df90bd200b403e8f3301363f64087857281371ae405f407d810a02fc7f2865f1fbe00046fc802d006617a4243924b071e38f47ae80bd0ca22e32019c65f1fbe02fc77a803312ce08b42124033810a02fc7f2865f1fbe00046fc8037090e4e6441b90630fca03147ae809b202d0006000893f005f36c493b838c8003000477a826701523d742f4802f1b6249dc79990511f9e1ae47ec8443104e2542017c0011dea099c025848700663ccc03e8fd9005e3e9203ec0a91eba121c2518fcf005609dc1128e3c805f016c30b88dd0892237c47088e5107e225c400926f262600bc1838fcf1d223e2417490468067)) (q (ReplayFast.packedGroup 6 0x1b1c689800d141e008c285810912a226649d58e768a170b244f644fd8d6634c46b785f51b1219440508001214a197c42987f90cda121c1488a0f1a2513ee33785bd0ce51326142864f0285123e586805b18dd069e4f489ef19261d0c7ed81a71be511c63e093052105115e22392db26250fce13391bc831336a427e818907e62822222c77523e510e658691fd11b90f660188c7f16190d564ec8027135d0bf617e8df1020238d217ec10f0212372a164c02713710a06030891684fb01149164277818a40244a342758df62032011d1cb004626c212ec7cd169908963a9875908ae1b320ffc1ab1bc107962c287b0800300040f281fe84133e946d8802f169206ac086874103123a4450f9297230a1e747f4856b139507fe017802716260a3c59b41e580023ccc3da8db1275a3ccc0f289071fbd079601780270d66180c6488b63051e4ec45d141d9923e1e720dec22f1f3d04ee00a87a0825b375c6f0822f1a9d047e378870d231102fe4ed8dd68003281400040ab847608cc78c40678226353a025c5690ada220a015c583208500562c1917c800300540638a471ab202ac033802b002a000408f804b0d661aa4245875f155d012e015801500ce012c08f88e1004e0e3400084af0d9639dc05f876508c21dc497487d2817f0b6c05f83470e99047e61f81eb27560a0a025c0670056005400080ab023e0e344708027180202ec025897b1bae48a44ed411f987e07ac9d586e9155e27d44f14067802a019c12e90ee80cf356401587cf015600ac3e780670d660a0a033c02b00021f3c401802713da019c14a84af00f61b2c3248997023e04b491980970b521744975412d80ee0854609411f895e1d643a989a114024bf42718369180903562c2919c80cf200c3f280bb1bae276c36386b300cd00ae00a802b018f0974567402b8056291a033c0670d9500ae00080c7004e02ac01584451801031e055802b088a2ab2055c6c70505019e4bd92290097269c870804b04563bbc2498dd2809736ac2498d4e8057288c2c983ec802b356400a401b804e2fc200aca47000225e400d80150056011402f80930096235c470802700ce1acc35480f90d5a1d34795812d1e31019e470802705b64f443a68c1117be0cf478c404b803600044bc802b008a4a0402f80930ade005403d86490ec6155c3ae9297164500ae00a801b000225e40f3804b00561acc35c86a10d4a1aa461f80f9018e183c378851122820e3447080bf004e1d32015c04b002a006c000897903ce02ac471827d05b60f640de80670dd21b1c1048ca30055019e1c688e103b2019a055c1e712ea39dc9d5820880970054000897900f6200c01389ed01561acc35c80bf00964a5c3ae40c7895e07fa05fcdd71afe043c79440ab804e01ec4cc88e300ee01cc4cb8a430c924464033c10d0e9a375a00ac01b000225e40f3879d0d3e183494b8015008a4a0402f922d0a1604ec04986fb00ce20346a2900880cf15bc380897903ce20cc01480b105be208407c4015800225e43ce92970c1a0a540f380151a0e479c2c085ab159a462403386b30d7215cc55680270096258c4f44067a012150c2ab9083032600ae372893c802b00044bc879d252e183400d81e700561acc35c80670e021bc4103846b001a003c00a847101ee45b4353895280cf250c013804b1bae35fc794810f13d9012e27e82331a9e06ac6b0402b800225e43ce92970c1a28ec00d88e30056250c38080c70de2081c006800f01ee012c365857309da1e7a025c6c70c9225ec3cf402b804e00ac4fe86c709fa08cc6eb81ab1cb500ae08989ec803700044bc802b0036019c055835513aa09d435986b90f7e4eec05f804b071902fe2db804511ae1b32055c5b7008a079c4ba8e7727561c9446b87630a7a1b32033c001005626644018355004e1acc35c89ed2776012e4a48067046225ba00dc01b147500ae000897903ce1e743068a3b06aa006c35986b9008a4eec916894900ce1bec38082310e8620344a1896f004e27ba00dc3550d661ae49dd801b1e5a375c788895f1afe3ca42f4802d013e19442499064803708cc14040018b7e006c698826700960894055802f1e663d747ef8e3d004e09dc000811f052636c449f8b168003099c8288fcf1a623f7c7f280d916ae121c000802b0d9636c427982c88157006c133804b24f21e7411290511a6202ac091811f05261d742358e77018a4eec4ff89848157006c1338d310096089414a870527424eec4a487431701019e7948f9b04623f4200dc01b0d661ae40338fe51e663d7477a8fdf1fb2194430b822d000202fc589907b1f9e0a449098e3c80cf281400d86b30506291a032c9b1144616b42e792250b2619da00dc01b051e01949d88b5a80cb281400dc01b005e4ec451c401b948228d414a8a2f0d8e006c3929385104e289c53985970b26160c4d2806509d6020c1418b1b06aa4b44482898280cb0bf427d848b16360d5405284c900ce22dc2b889828037006c4cc89b50f9d006e3bf928b0f3a1bfc00d84f324b6123c020897f01aa10e405587790cc9006e3ce86fd0dfe1dfc8cd848f00820b2404980970046079400d806100ca15c42c78779131d28be51a889b0d96192451789a5275629cc01080130b06164c06a84ab270617448db4a2f8d961924517899910061f3c4cb8355004e336c4f6807711c5) (ReplayFast.packedGroup 6 0x9c31290a50d8e180c3258e3d1fb2407413f84b91741036e698826709f903160018fe51eba1944017802700023bd45b88273018a18ac93b82231b6214c407140c5800600bc0138f5d1fca3bd45b882730bea194400080c50cda121c06d8fa481c72dc404d8291090e283a06dc003005e009c0008291141e344c7ef8237166d03167f388e911da417c824864d1c7a045c8528fdf0d9625fc1ff8db080df12e48b5406583060f62025c3c51829008e17e8944800700040018a130002000c1c7806f1dde012c07f8293052242d41c589a301b638e487280231fb61b2c09284f909ee36ac214823900ca3f2a011c0010006012c14889a321ca42d4457806f03d2189494686c71a26008c6d5404b818a0a3c02540c580de3f840008003071e3bbc14a826101c63f6c3658615018a36ac093806319aa0ac4317862d04a5071e2e6825a80df00040018a13009601bc038800304c20a3c14880e300020e3c288406f80960a3c148800304c2038c0938001071e07fc66a82231a9e35bc6268dad1b52003400b806f00da4c6c0e388390ff219ac491877f042a121c3c0807b0c1640ec39483ac83ff012c14782910006098407181270d9600042e9862f0c5a08740ff825384aa024c0478253104e112a12ac00f04b5094e049808f08c644640bb90ad00f61e84945857f227d07fe025828f0522000c13080e300020e3c6a78d6f1b5a184c0e388390ff219ac3bf81d992e61f3a0e3c00300960984147829101c600041c789732731049e00088db0005038e000800303d2429494686c71a263264006801700324c6c0f0850b1b4e36b46aa894509721ebc01389ea81b7172c2e68257044501964a387370c79012e00080030096000403280028097012c11140658ba60952025c01704a5008e093829301b615e403d87cf100619248a48027132e01e4521401d808a018c44b93670125000e0018f590002008c4bc80e31fb602841478291038e18ac93b924b18f21ae41118dab1fa6003400e82fd089201941c6846b0e52012c3b141c781420a4414780030002008c4bc8f5901c63f6c68e8d1f0d9606246d58a47034f08ec7cf418980c6225c02286770125038e35986c70cde3f82001c00301420004011897901c618ac111806f003a003463c924b24ee0a3c14886b30d720bf40e38065800207a43ce81d900ca26e408f8027034d000e0508001004625e407192771b12194493b924b1aaa312c6268d4f0c56088c036806f18f20a3c14886b30d7236a44a28da70bd20d54249827b0cda368c477831f20c6365c2ac932900061d0c01c802713de012c6d240e39ab20974050867300020a3c22a8a7715ba06240ff889d2232038a0ffc00115ba0a3c2de41898002028401189790ce60974147845514ee18b4038877f0f3a291c8049297031208ec0ff81d900a63e846f08f991926193c22386ce83ff4a5c4a181ff1cf506260c881891f3911565238a3b137a08ec0b2425d814219cc000802312f20a3c365865f00c6225c0228093012a335462e856f02ee11542e5862d215a081c95380fd04ba01ea32fc0a1051e19cc000802312f236a46a7865f14ee2b742ea862d0d9a16f44048d6103560b6c1a388028b7b16f403d46cd800202840118979051e19cc6d48d4f0cbe29dc3168add1b12027c6258dad189a1e7480492971ac20b6c01a81ab02fe26544a1835700961e0232fcdad0cbe266c42983550ff22a1405d892288d711ac17e897b095e27ca356cc490b963352339c0010c4a19cc3668cd50d591b3600090a500460a3c363850b85fa142a356c001214a19cc011899b051e1b1c4a283548ce7008c4bc8ad10001008e01180a10ce63d6233cc2371f3d19ce1338eef000219cc359862b24ee1ae49258fdb044636ac7e98e3900ae0ffc0188239089204246374673851e099c7778d1d1a3e00047f086731fb61b2c30a80c51b563334508867799aa31740bb846306ad031611c899f0e6e251c13b80c50e621cba339c6c70cdf25ac7e945798b5a3d2a011ca05004515ce2b98da6810b41344b480171339008e00080850c5629dc6ac80850d72000493b862b004607a41108223052a00740378a0f04ce121c0328579038f19bc0e382da8cdf200c03d802722322b140d1c1a3148515e693b862b1b1235bc6aa86510bea19b447488ed20be41249388da3103a25cc6cb8d91057215e22e8d119112a089a2b9cd551b1236a432f8dad16f219d2042c0230d96048c04280a512fe4134288c973148d021601186cb024600042888267010a33345088cd518ba01044db817708c64464953807b251609763d0857f06ad02160ce86cb000207a42b9825d0c26283c24384a309e6341c33785d11fba3bc47e68239010919be3a389ab1ced184e000821f0b7b0d1c16d425d8ae609745078487094613cc2de85d11fba3d6c7e685e90ca219e433645d18c9e184c13f8e370ba23842309cebf1eae174611c809a8b7b0d5458d8a8500ee009c5cf425d8ae6088c30985bd04ba3f74778899f0472231a12ec5d11c6e38444cf823904ba3c7a2e8c27f1d7e3d5c4cf8743255116f64b98b1a8ae736246d4865f1b5a266c32888530c2a1fe4444866b0d321dfc3d389988a23008c27ec6cb02460a52011ca050002189466a80a109fa291c6988001214a1acc0118e11046a38a2011c291000242940ce862503d2))) (q (q (ReplayFast.packedGroup 6 0xdd45428abb152a29b454d83b10e3e4acc25d888b156a21a486c838314bd059639b831f01ae009c4708165141a07443f88a5e82cb0d440138375150a283454a8a6d076205a438f92b3041a43d206bc31f16e2035c3f882e081af0c7c5b88aa317e2304c5d18bdf02ca1d3459b818b0f9607bc16d89ed02e60e0c60580d70d0e05bc602847b05fa1aa42758dfd0f8209ac015416f8dc20ef44c3898b131a26241ba80e502de0a2c5ff90f120562fba0b7c5af0abe1b8419e81a10ed6084c14f829d077a1c7c2d3885510ae424431f88870716235443687730a1e42f43c68477224205bc2f98145071d035e6098c0b0dc21f2c2d38987131626344c483751802035c60286a9104e08242b784ed043644bc13689810d9508266058bff05ce18dc03b84e5089d035e05d84ff067a06843b58213053e0a741de871f0b4e16bc184827109c211d443e89090822103c24e80d710d64484334824502de0e3a0f7c31f2591062e1ba8bdf166e0cf438f828d04c22bdc1c18c0a82cb0c7c5d18bf117be0ef438f8aa30342304c3b585b706ea290c3cb91b7041215940b4909f052e240c602874d166e0594435887110de21a431f82511092242485d8c0b06b22ffc03c863717de062c0f7823e851713cc343828b05121a4412186cb04d60cfa1d0c33d16da18dc03b8911109209021accba317e22f7c1de82090b5e14045218aa30342304c3b585a706b2159c60084750e9a43e40b28cbd0fe90e7644892b2871f18d43fb438d9826009c55d438b89fe167c454435388262a8a19fc02b0c8e11c219dc027051a2bda18fc393061e29ec18f839312da25c43408aca863f0a4c18f4323827a05648928990863f0e4c987430f872629ec149831e83df07bc187431f87260c469f78a2885fb1aa41e38f3685670f5419091c085631c7c18842958b962e4a13dc17702aa264a039c07300ea01dc5054277845a361a039c18300e601d2138c3091156126a131c29107410986370859f20360c8c901425d8e3a273a12bd15523162f8210bcd2f24be224a102c76f06e107664f380271365073e2a384d2833b060c1a9833b17c106262f0809682cb1c7c89b410b883a1052069c2a714c503162af86e10b3e28ca058c3530981025e2cf92a2810b157c069406f8bde21d41ff402f889231bc1ff40239002085a000c28f1626000c00086bd1fbe24fc6d840038002000c0118069214a00bc08c927719aa31743178085052a1b04342809700de0d1c03d4085800600bc0118cd50c5e3174000927702321b0403783d30fda48d42ca8b0e80df03e420f80b109a500be0018023214a00040628a050d5e1b0444d8a770b96174c0178003004629dc0008a0500de2b7436086af04ee031485281d9010a29cc1a382910b2648d407c402f92e600ba062c0c50001008e00180011ab2008c031827724ee182466a82b118ba344c0ce85cb0c5e059414a86c104c6025c017810b1ced025e88c80970312023a0b2c02300060ac4000860904ee356450a81650cfa27dc1478d9300c6344c93b810a82cb335431680631a261744510410b84ba26f411b8164804700040e782570d7a1b04102802304f61964138810b16362d243a18164840b00046ac827704ae000c35e81cf04c227341c6828f238608144b9426193ee1dec360810b04e2008a12bc0030002073c6ac82770d7a1b0439b82b3004609ec32c827104de042c58d899b04ae2b2411185cb04c1042e4eb811302163552159c6bd0d8227344ee8a05052a098c1348573137a08e412e427b9c6e36a40848fd084ef000434280a0810b1f1c41385b7231a1c942c185930cae09dc18a8085144e0e741f3868f23264d9417b42778566088462e821f21f2172c562800d0ad2464c34742618ba61a3a12ecef11c2209fc75f4257890e12a422b8fcd1c6609fc7a94255804e24da129c4e11809000e00181cf8d5e000204ac09512b1019e0e7811100cd08761688f9a842b15bc8db4115822a4d82104ca43067e2f7a0ffcc11004e2ae209bc1370555073e6f8810d1b4d06262b6804708cd049e0df81ce8007000440b8002822f300461387d11845038e0138c0481b7192404940038002000c062c269014102fe4f68027128502560138988810b18142fe4003940a000a017c965128e420c13b4003805e009c53680010d821af40018aae80df09bc2164003805e009c00086bd147a122c08c829504de000a017c0010d821af401789fd155e2c5a017ca3d00021af4017829104de2cdc00086bd017e04444f6402f852a04642458b36800702fc08889b880030004037838f000201bc50980c5000601bc77a80851fca3f9c327802f004e2dc413082911bf2271405d9242810b000c77a8095000101be00080031fca3d7403780db0ca20a3c149905115a21ab40428fcf1fbe36c46fc93150be6125c83540db80de03160018ef5000600043f980959f4a08d411b8db1251a3f7a037c0c5000600040379277249638f47d28db1005e009c35986b91fbe3f6411d8109089227145988291220101be06280031eba000c7d28fe71fca194401780270002036c6fc8b710522038c39b80951b6201bc7ef85e90c2a08ec4e286390176459a037d0a50d8e344c71e8fd90046015c03740e3800600bc01380db1bf22dc41488fa51a5634a400080e31fbe1b2c0c48db104760822071cfe7005e) (ReplayFast.packedGroup 6 0x2dc4280856b06120cfc5b4430996ca2e045c191f716d508f60418a7b004e2dc40508b8116ca08f4711907d0fb60e9c5b48b6b110a0ccc15882990612104a11eca7b01062d940508310830b020c53d802716e202840c2823d16d22d9483e8310847b020c53d8351030a020c5b28acb1706020c53d802716e202841eb8b69170225b43718b6b053e41bc49088c521e6104c11e91f914520d2c822917e830b2e041928b8314f6009c5b8808306060d445b2838906662b2c1eb91f916d60a7c155818486a32e0c050833b86b22d92192c08314f6009c5b880a116ca2b2c9b18311910a0332184d3930bbd020e5c088f101062da453d808316d62c4c19e802716e202140508309082615ac820815917060d442d383810dbe480c7d28919144a21e43f08b8486131c7c589833d014225345c1802716e21f9c1848b8506762d6a184c02716e21c7c589833d014225345c187e705f6157c43c83c112562354436910f0dbe0c2419293a085274fa4565408394f6113c565802716e20a4c0418310889f009c9aa44138826009c53c441393222dc21cbc45308be1562131cc01004e2ab20e1cbc306922cda08cc5ab0e12070c210861081b304641cb92d7051e14042b58177227e162c2c385b906de17642e984132082098c6c980f901b202dc86087330bb2175c2ea817702a6418493e444ba0964422143cdc304563cf208cc1190e66175420981770ad6410422591a5050e46aa225d06123550d5e5e1837d17e104660bb856b0a021ccc2ea90410b560f0c1cb828f234a430408c89bb06ae2c4c5aa8c40872f430482081770a0215ac0a985d520c20e5a216c42d1d5209fc706442d850a09e470743978e660e5c53144238c3a36e48538d72883b374c77784931dd510566a98dd50472380a209c5ab02ee416a1e9c341068a29ba041c3d301061df2208c8070d3908f62b58d330479103e5428a6d15162a6c9998a94881316a49ed417b833e4b3a069c50702f6034a1fbd33f206e0ab205ece6f017a0b3415b8e4a81c3218c07080e514b90f0e2b583c2872726e41c989e486971b8c1a5837f1f450fbe7918d87046a3ae21f3c53304b50f9678580990c450f666a68d3f0a1a32821e6c2f3026a0bc21e3c2291af50f167838fb7046a370a1e1c27d07dd0efe93b9275108206421dace2f1c3e08a470a43ab8b1e228c3148898874708341d043218c6e01dc190439f80063f7a1ccc39915ce0f0c5c84399877e17121cacf8d06c63d7a1c9c36b06fa277a1c7c7851b890e3655d8a9b06fe2a2a1c5c38b17f60df45e7438b87120e045de436b800603321acc38901990abe1578f0a86a30bcc17b82e927b10cfe2db81770ac21cc451f433b867a08343978f2284070064101432b808a010c179427da52e09f40c840a79632029a078c5710c9247640458087005203c4241916084e31a14148852a814f15bc13184f30b52105c6288271095a4b0c62c80a683a316e456e886121f1035e91e8c8f0e021c8c304831e81072c3c2ca817307a60d6c0e280d70d6e1b2444d808303a248d453b432986fa2fca192c29701b50c8e6f6873f1c0d0c862ce91d4824304844bf4271881209c2131cc4f04c509861308a22863f021490f430f810a3382184c085126506761a6819c860303fc8db40bd8596270a016c02d01790bfe2f4926885fb02141da42fb810a19fa17cc08505fd0bde04282fa85e7021418042f1810a0be2170c08505ed0a7e04283a2853b02141cf428b810a332207ec08501f909ee04284ee84e3108c1b5426388460caa07ac08501e9098662789d284a3010c42f423f8fc621920f7c727220d01ae2a6806a82cb08ac8ee40db867a253a06bc0852661000e3e58002810b021429d8085072a009c1cc8b70818b15bc13d40ad8fb21dd4479893a810b02141c6828b010b035c0428271010a035c1308c14810b036c04280ad047e02b406b80db010a01ec12840ad810a006c04280db06ea031455c8aa3075e42bc55a80ad070646da062c08501b603140138a3b078a0e0c0f740c5810a46dc056c263010b05941c98293015a0a4c1c980db06ea0a740b983831322167c0628a7b17020c8c04281950ade360c5ba40c58b3e05cc1ba8bf9018a021409e81950ade460c5fb429d87264fdc51440db81b60a7417082da853b036c14f857101ae0aa414e83dd012a0bbe0b9931685cb163491a429d94ea452417982e505390b8606d826285532574013898c82ab2f7c0138a9481b70a7c14980db02a90a7e14f830f236d0a7e1878262853b05cc1928729228a0a1e82c832682ab0e4c05085710fd223340aa83f716260f3414340db82e61fa406d940e850f3ea43ff82291ded055617882ef0eba43b4648828681b724e4425829d00be055406d429da48e1d741798d448107020c07b806903a10a2e1c98b8284e3009c55e426187262e12128c0270676304211fc3531571084e57b802714bd08262c290c883df2a8c6058af51821006e00d8a9a83a30c849a3832881af074401380d712b225744828a0d07ca076c13189b881af074401380d71571074618f81d101ae30444c4898d120907461878a4304c646520c5c7070ad2366a0b7c6f7055105961c980a081af05940b78737063e035c01388e106ea2a1455d8a6d15360d3c1d583f5111a221c34190df156905be06b92bb02ca1cdc18f802711c2)) (q (ReplayFast.packedGroup 6 0xaca2d2cb4313f227322d1c5a50b462aea160c2f905820aca2e3c2f30c460aca26bc6b709ad16667cf82311e59069e7ed81a71b550c8e1918e011bce1cf4701432386461cec6f5457b85522a222a6ca9f0c9213b42b688c1008e24d413092d886df1f8c130410b843614042b3913906de1cb408584831201147e20b8c511f22147c37c847d07ad0e3e0f4838e877f15341df453b867e14ea0c0c2b50301038607f80e08a9f0614351443f868a10fa147c7d1051d0466344811888af0cfc22b44c183da1b541eb419d944a2cba058c0b10caa067426044db8cc22a02266c6a70bee44bc865841909b61b5a039c0ff0346009c039419d833a29121acc2b506b10e3e9a984cc82cf059c2a7838f1b91153e3c187871b8d0a8e05d8de283c3407410181e085270a4c8aa42a18ae612ba004d05f10ba0a8415180090b8e093a266c0a500d200a221fc027065a2a5a209c91b05b50f8639483c0858b0d141998bde853b0a741368f0a853b3de47678f0b04d6097c6ee82bd006e124c886809f11de418c060c111018107be0f783e1010a061414e86fd0f261e6437f826d067e491c2a4854f1a8a13f441d865b05b6049436541ef87c2021413e8185053a1e443c987990dfe196499f857104da180c3a983db0792197c162818d10760b6c85c8413178207ba209ccaf19f60ae468541ef831a15c419f825103de166421f8413016a133450c43e1810a09f40c2829d0f26196499f8571108a0664923817507c206141ed83c90af63b746cc8f1b0456291a2bdc6030af60ae478b8229148d15ee3088d71045e291a162c57b0589197e67c8d09057232b232cc185053a1bcc37f879322321ca40428a7520c221046899208826f05fc09b45ed888600e42f684911171195e61089fb09c230a231ec18505b518d64df8d36860b039c182462d9cfe373c74187bb1c150b7636c906085ab0b747298eff05aa3b7a16ec2dd1d3a0b4c74042dd85a20b747d8462b80862ea49104629830a0a721e9c02707a5054e0a980288c270a449414611995a32bc87c8eae8c0b182c97e9321072d180e04282b28bfb17a430b82330c750e362fe8abb21a22a8a1c5c38b071917f60138bf10702304a2f2c5f321390dae21e84ac86af009c1ab836a895b13f41d641dd804e304a064c5b903ba079c01480c900a612b22f0c0031a51020e97d80828a5714ac04145df8dd6020a222c44501050bf617e8082830f061c04145d793c2020a2e8cc590105171697580828b7b479c041459f980e020a134c269010507ee0fd808284db09b4041426584ca020a133c267010509ae135808284df09bc04140d181a2020a12fc25f0105032e06580828b171a1c04141fd83fa020a2bcc7b3010515ce3468082819f033c041456580063e922b0c0031eb9151627085c90a6a1ce229dc4fd0ec114ce54d8299152914c67cf873f1fb50efe2a085550aa6298a15ec3bf1d763b2c15e8ebc8757000c7f2419b833648820e4c1c9075514ae0e493888a4f072490a40f1839203c2177c1c905dd085e0e48216821707240854471839211c2288c1c9113106be0e481ae89b7072426d41878392061a108c1c904210b7e0e482de81930724064450b839221ea11fc1c9047d13f60e48db289df0724389411d8392047226cc1c9213506ce0e481b2898f072445644b58392455a254c1c9275512760e493c489370724263448f839246fa241c1c925d909ee0e4827a88ef0724861446b83922452231c1c9194d115e0e4920a82fb07240be44558392228a227c1c916e510be0e4890e882707243dc43ef8392420a1f2c1c91b010e960e483a487af07242f24029839200a21e2c3c507ae08dc11c8da087af43fc773432f865e0d245f042cf859e270477542cf85960b3c77f43d5856a0f921e3cd17196e0ae468043c18ae21d821aec35d265a057a1dfc3bf1e9a0ae47a243bf85a60b1c7a042918522020a1ddcbff004e2aaa1d9c26720a10e66018822b091d0de61f78379045e0f1a1bccda104563b9a1b8c72507650d46342808286972e1c2934247875e091a138c27101050cfe0c2809486771edc04142bb8d82035a123c7d106ee091a05ec0bd05750cae2c191fa864b07240f591cc862340fc83086db0f450c261548bc285670aa4158c18517850aa60138a8a853f03dc0bc4293917e4602147c3b9196909ce1d39111079108f6646808283930aa40c2c28f010505ee1f8800281af09cc04140a186ee1b9c4a0408381ae29ec0138b7101061f7c4b88b6b030a02140e48b830702000405083d523860acc93b84b4814306140428a7b004e2dc404187df16d607245c1838100021dac8dc84130b4206844b6897101422da411e86df2406246449080fb10ee23146748a29268a3214565839916b60eec0bd868b06e108f68dc80850fbe31ec3ae832b19220f3435f830e839302142a24185810629ec0138b7116d61f7c39280a101ce2d9450391e5110a2da45658299039228a43768f8927f60a7a06bca7b0142035c1888b6481af29ec0138b710526020c53d802716e22e1405088f10ae224e42178b6b01ae2da443c8b8312520e0426c888706f20a5c36f82f119221fa43ae408394f60284041823d17060cec04180e714f606140138b7101422e045b281c914520c2420982b116d20f542b083bf26390c260c2823d14f6020c0e48a29004e) (q (ReplayFast.packedGroup 6 0x6c0aa82c51101057e03c8629023a09b43628603010a135404c813520c21b6c3cd85ab02be058c0bb804307b5054e30183d3166d01e60c28227182218a40c28227023a02140a986c500f21dfc30180270c262984182919101320ccc14e86c71ee9089e13686c502a618a4042807901ce1e6c2cd881f2646047409e81850c060dd40cd830501320b141138027095a1b9c2af853310cd089e0c28603010a0c141628841044e1d34790419b830a055e14882da80f318a40c2825517e2054c13686c5067e18cc6088c150d8e055c3cd900500f21ddc2858483052230145ff88df04ba02fa0abc255182a1c744a18603010a16ac60581c3222901e631481851286095413686c502a61e6c3bb8085067e40142418bff023a41846088c150e3a180c3198601128e070c88a8c0b27b6290c0cd80791ada367c1638d8e82a709ac314879904da054c2ca811d010a04cc84384b3030a180c0ab82551286045c14886c7017e251c05d8de304e70d2460841578c5217fc362833f02ae0fbc203415782a6097c13685951599054e31487910f32047481f85ff030a1b1419f860302a616dc0ab82730546197c3e187c50cb60fba151c7910d8a1acc47941578bfe0cfc3628791103e097c13682910d661b1c80481fd08e2192c2a185570aa60fbc32e84691432121493581be82a7047413681850c0618cc12a894305221b1c05f894718220d2460a871d222a302c28e84af0546045a0a3c15702a50476314846d0c06047462d81470c26009c362808514be0c1415686d9080d12b60138ab4828f061408e826d0d8a11b49918c0b030a30440c28aa3023a180c37381471d0a0d2424bc185148d11b608e86c50c0620940c2845784aa2fc40b6c18500f6250c12a860318b60a5c042843f0a46304460581c302d9047604285ff023a1b5499f8715218210fe0c28425852246da08ec6c5010a180c0c2811d06ea18cc1a1825512862fc414881a111be251c8db8c11038630543b7871d072244540aa90c11815047612f85ff04da06143628085067e109499f843f0f321e4440f86b3052204743e081fd11e6192c8db85430aae1cac1f784852246198c0cb8715124e00a221fc5ff0d8a02148d68711261110962ff86c5010a10948d686b3254d109639886c5080f1acc80443dba04606442e0906087b315bc2b3815e866710fc552833315250f2601c85f3092e41a21d9c18507b50e26549820d15010dfe0c28796839b07344e240b3805202cc81943678e121be406c83d6802b288c2b9801486c70cfc37a8703095a10f41eb42c3887a0c5a0ecc3a7263a0f220d1c1a31ade35e41618d6a8347068c6ca82d91b21068e15f82c71b5d01d629384d680e701cc0d189a903b2009c03c8074869b01fc17082b2860f1b4c22b82f581b21c520d8c117036202fa174c9ed04a7094c13142c99c0637541168dd8855f0f3415782b2849f296c4f641fd87ca2b341f787c0836313841298c2b0fa230ba0d7c0bf09ca0d9c60d87d1183d06b60018eeb0d923bd20b5cdd71bee101c6fa41278b02502a092c6c70d921d72076c2f10565032621f832f16720ccc59340bd9e0e3ae41198d7a810308c411d8d6680ff02f4737404f86fe0e2454c403d80be00a201ac2c9030a27b2005c16b1815001e0038501231216342bf83b3010500262a385490249001e07681fd00120ba417a804f010a032422081e70b1e15242a5857f04ce031c13480070f46002c01e8327006a34746888cff18ea333c1b1830717aa2c9403f822f08ca315a01ec5010a0e14f4312902f24ee32648d2815c806b06142a4854b064e00d468d8d0519ee31b466085f3013e125c183882b004e2f7201ac5490a960c9c01a803d0f0e049c2128c670102318a093ccfd198e02061b1830717b500f669e842518ed00d663484251a19002e2a3853d08ce03b400482f50b1e15fc04282690f460614364838d0bc1002609386090b2211040768085010218340d782eb24f20ad4220800b18ce31a46308c7306c600f40d681850011002e0c282b5013e0f6464d8d3b1a1a33f40d880350ca20d8c1278a9914ca213c1a6800a87b302140c282b5007210941ec8c9d1a2233fc1b18009953229941a6833526b6002440a4425807217cc24b880f0a0506be64b8d1b1a3a099c5b185f318da001c24b809f035620aa040c26701010496318902e8103049c30480ed010a03242c785010afe1e8c0c28081004e11b41ec81af181e300c286858f0afe02143d18027017601fc09289f0835f14040d78787084a30821eccc751a3a06c464e408181da0324042858f0afe1e8c280808118422adc0d78c751a3a351c03f87830d9235220d7c1af092e34f43c38d1a835f31b43c38c76810303b422080810c2214342c7857f01da02143d180c9084a020422086110f0e2ac40fe818503ce16342a4853d00fe031c35c86c90cca1f040d7807b07b1184604284251a7a31dc01c85030be6125c4078591818e001a286cc610a1a31ca27ac185236d11b664f8c770362348a076c5010a0e249407681278a7a151c23486c708d903b62c885470a9614f4022934308ce06140928d4b2502049a064c58d0afe032413484b28193079c283852b271606142c8858f0b1a152c2bf91b70f2e13d451b81bf01da03222fbcc810bee3c3c3a18f048bef1cfc39e8f06879b171c1e681351e16) (ReplayFast.packedGroup 6 0x17c777848d05a20cfc7468043026a0c9401e80d680b701ac2208443076e3f2a018c06b1f3e3bbc0fa912903e23f2c7ed8c8b05a21184086402380d63f4c01f8eef00e200c404e90a51e5a3e7c4d0824d0bf617e47e58fe3004607c415a848d05a24224746402380d6016c7778031004620da04ec06b1fa63f6c2f7908c807f01ac04e8e391dde0a440518dab008216fc7ac864d109e412426881611fa603a4796887322563f6c22e8f9f0bde3f2c11b803f200103a603580e882c301ac71c809d0b7e3d643268853111209fc32980a31b5612e433a8fdb0d364a3430c8f2c81d3280c92b40a380d6027471c8eef00d616fc7ac80a304fe19344278851209220441ff8fdb02c207d47e5884d1fa612e4074416180d6058204ec06b1dde035c04e86c700d63bbc7ed867900d63f6c30a8eef1bea00dc7cf806b0bde1b248948fe510721d0c8a8415f88820eda086c3b71d19027603581eb1c7237d434882911fa6041425c810d1b5602747ed85ed1f96011c7cf823703c2272204ec06b021a36ac71c8df51fa6041404e928d02be3cb2086c06b1c723f4c6fa817b021a3f6a0bdc5ef0c2a08e4224884682db01ac0014161846a3e7a0afca0300ba0a14421415b8b323f6a0a3c1bd1e59049e36483aa821b01ac36283aa809f25f40ef804e81db01ac22484dd0b7e205c6e9841d1dde043c49184e7117623ba073c06b0659032603585c6817f01ac78580ec813305ec035c26500d502162b59025093501e62b4816080d70a4403c826d030a01ac1238085013207bc05f825500f6439c5f88777019241840b640c983de01ac05f8255030a01ec5f8826d013201e412390e70efe057c12f8603010a0af40f18c1104d6070c4c585f71eee00ac40582c705361ae47da87a51f7902fe04c807921d618a204cc079030a01ac1238085019202fc086815f0c7a0c1407388e10e5e026420740e7830a091c01389ed1822300405d80e6817f01e40c2806b043202fc4a1811702be02ec0c2821900d609541238c1101cf09ac19140c980f2061403591b7024e115c314818500f246dc09382db02be02143018c5b048e0c14136826b0192039c12f833f26461e6c15682ab0b02173c2ea85db0032007c00881fd091e489c35c80f705aa0ba432b80270c5a3eac4978aac821b091c042872506b90206040810c80f30a440c28a4700f208640c282470c06051c1a0832f069214b45dc414780f2061404282470c060b6c182862900360dc40aa829914761cbc12c407989ea086403c826d030a01ac12f8085067e180c1ba807b0f2209544a18bf103420b6c2dc8173182230540e1876f11be251c1c88bdf0376056c0ca8043207e4d0453183bf0f921b4411383670a3a051c5ff92910c6e017c189414784be0cfc9c58467028e1ae45244227808621040b18715252205e4305890126a5056e60a871d0c0615ac2b7815a8377305438e86030332408c2b5815b97fe302c31b911482a73b7478d822d1f4d04366ba810d099e35b2086c23918d501ae148806a820f056c204816280d700d4132806b04d6091c199826d0c521dfc0838111021a0cc46e3815311da41249cc81b78d8e0f120a9c06b04da091c6e385f504be404c6c6410784da01ac123833304be354c6ed8e05020e19442fa8dcd18be354c20a822b214a3762035c26b051601ac1238ded0c0602146ea82d305a20ae47038dd120a6377a09bd045068500f602080a5007901ae035818505220a2c1238603010a04dc1e3834302a6182c1db851d08a646dc09382510da21c520a9c603048e04dc0c28291010a0dd48db812705b618a4113877f02a609b412f82471f763d3c1518fac826f0a4431e806b010a4cfc0358cbb05220a2c042817f038206fc0db903f208a4d4c12386030c5200d43cc8791022206ec91c406b84da0614148828b048e180c0428629047e15f441284d505b6010c830813505ba04dc0df86db236e058c12885ab00d50f6e13f864d09722de42e1432981922ed458f833d1789013e0278329154d0f662ea85cf08aa15e2017c031005d05be0b783d68793193c7b243af94ce0cf454941d783ae0de63ec879c844b49d48044219852207be27a812783de0214093822502e615c436a821886e3021499f43339baa04346bd4225844a049c19f87d70c5108961128571067e0ccc0f7854f08c604cc89143338cb2049a112c2250ae246140f74225830a07bc112884a83df07bc093422582e616e409380850ae20cfc123804326820bbc11283710ec5049e0938628847f16143a74127848e0cfc996875d0e4610bc11f826d04be1acc093432d871a000a162c6f90e120f5a151c09f0ca20f2214ec7ad27962fd45f940819aea08dc04042478c52091c1fe8aa3010a0dd43e587d90199091e3ec824705220a72123c02707fa1e4c362860306ea1f2c00d8abd075e091c55c83e102aa0cb48638878848f009c55e801b048e180a14ec3fd236d09ce3ec83de80971a4c5d1804b17e10476279811c82af0f747d4411d8ace147c20b864325f101e60c2815704d6097c0af85ff023a021403c86250c96344c66a86c707b2006421b908708d101e61ba80850c061b140c2862900f204740af903f044e1dfc136829d02a7054c1e98272853b3b9c7dd8f4f1bda17d404f865107923eb432e83b708c2121c1bc87a8844f009c0668c1122fe))))) (q (q (q (ReplayFast.packedGroup 6 0x8c0d68e111de20f6c25c805d1d7d008e0358023005a36b46aa8da70c9e18541ed84b91b121a5c2df88f50822353a016c06b04720ffc41c88d3005a38ec71a844905fd00b6035823900b200b40178fd4805b0ffc41788d10472193c30a86990d2e03944e6402380d617d471b8fdd1fa2193c1ed8f570b7e37cc34e84931719000603580390062000c00e8ef51c7a36c4000803b1fce1d6c035864f0bea491404d882f106e121c82f90630c9a3d742df8df9004600b201dc06b1b62016477a86b30d72259c7ef8fd9005f0424017403980d6000c01c8065007e1f7401d406580d61f644868f330e62018c112403f807e01ac01c80310f4e00747568e1900d6000c79986c50d6e1b247958f2f1e52185432783db09723c4434b85bf11ea10446eb403f8b6e317466a87310b961754317803f092a160c2c780650f922dec18d80bf0faa1c3a032c06b00c6016c03287fd0b8d01962b593d680b7010c0c7808e807f01ac031831d062a0d3405f92910bce1c3a01dc06b000616dc2f08f3324ee31740318cd5251a1f1c36587310c5e0c7418a8559069a063c315403980ca01ac105803100061e9c00e803f00723bd471e803b1fbe1ae430b8fd9123a37e405492ad0ac100e6035803f041600c43d3801d0d6e1b2402d861700d200e471d8fd5123a05ac2df92ad1eb500e6035864f007238d49f68dcb0b7e388413c8b1a80d301ac70880391de101960358003007e011435b806b000600fc02280310f4e0074364805b045a06b47088ef107b6204c75f85bf1ba5016e0358e371fba3f4440983db1be616fc7ab404580d6011201fc06b0062000c3d3801d0d8a1b1c3598fe71c7a3f6440983db01d100c60358031007e082c001805b0d8a0a0a02dc06b04164eb2020c06b0081011677a822d073d00fe0358003007e492c35b8f32807f01ac0188003007e1b24362804501ae0f4402d805780d60a0a022c06b0d8a28c4032848a806301ac0018045006200fc36486c500ae28c40328ead1e5e3ca47958d7f089201ba032c0a515ba29dc20f83eb246a164c8bd405780d6007406b83d100ae016e56e917b1009015e0358ead1e5e3ca404f8dd6807f01ac7998add00d20d1c9478de501ad00c6035804500061e9c00e805b0062137436486c7035a3f9c6d8839f0c9e2c3404d882f1072121c46888d3007e22c42fe403180d6016c02280030f4e007407687dd0d8a030404e864f00ae050c13c8031035a35bc7768ebf089216fc048403180d6193c0a18279006236242df80b0806301ac2fa864f028609e40c2820b161a059404d882f0606121c468803f021a3d542df803100ce0192086c4e109be0e62076c06b1dea3f9c7ec8db10c9e06a49f680e99eba16fc6fc409d80d6016c02287a7003a027490085bf096e030401f88f711ea1344100936f1eaa3afc7ab84391b1103060358ef11faa3f7421c8dac813b01ac02d80450f4e007406b84cb096e017404e882f11a202c401f8fd508723f7201fc64f007d02c60358dad1b4e353c04fc64f27d9027603585f5273249146a7405d80d606b46b78ef101da3bb202dc06b008a000c00e805f00ba06b477a8ef109ba016c362844114623bb4048c41d0ae90176035805f008a000c00e805d0d9204847f380d71bf2193c265924309da0fe4023811a80bb01ac02f80450f4e007402e8fd50c9e186451880d71be2132c9cc84b7105e234434b405d80d6017c0228a3101ae02bc265805b0436096a02dc09322e21692022c06b0006007435486b70d661ae49258ef5073e3f6479984391b62010608a805f0996035a01fc6190d2d00ee0358fe71c7a3ccc01cc05d099100ce0358378806301ac0588de11e32365c7ce8f9b0466043c24989c68047009c0e6401d80d600747f086b70755007624b806b0522061400e8e390046031c7ac827f04ce37d40818354803b01ac00e8dab006242940a3403180d6069c00ec02304ce01ac01182911a3a347c00e806b1bea008c0188291018e3d6404f8fd3008a017c0498f2d07f6214483185991fb611847e5803909220302018c06b00460a4468e8d1f0062007653b801d15b900c603580230522017c022809308ca056a011c06b024e01ac01f8eef1f3e008c11b82291fb64294796402380d600fc0118dab1f3e027402f8eef052200cc746833f007600c4020805b26ee07dc7f185fb1f96118491980470122145419280a382e2065202dc06b004636ac01f8eef1d1a00ec04e8fd3052220d440d927300b600f46fa8111035626b202dc06b1d1a04a40a481ab0b7e37d2020c06b00623bbc0198e8d007600fc0118dab1f3e027402f8fd305223f6c2f7861526e60acc41a883905e6206c469863b0882110c7e580470c1610ac04883250a12060c094814a806301ac77780331d1a00ec19f803f004636ac7cf809d1fa60a4406b8041007a04a40188fdb0bde18549b982b3106a20e4179881b11a618ec220844322f23f2c0c1860b085614240a54031814620bc018403380d600fc0118dab00be3bbc148804300b63f6c074882f0126118401940e980d6016c7ed80231b56010c01f8f9f013a017c05183250566010c01f829102a24a02051c06b20be20fc01f8f59214a4dbc796405b80d600fc0118dab1f3e02747e98eef0c6617bc30a80a31072234c31c863b0a62016c7f140a380d607cc777409d80d6) (ReplayFast.packedGroup 6 0x4b20c1c06b0af1060603585bc82f701ac188416b80d60b3a0b2c06b07ed0586035818082bb01ac1ea406780d6019a0adc06b0735055e035826082a701ac4b3414b80d63c2a09fc06b027d0526035869e828f01ac0d9414380d64eb209ec06b218904ce03592dc826301ac683407f80d601fa095c06b08ed04a60358d0e824f01ac6eb412180d63caa08dc06b1f8d046603587a2822b01ac3ce411380d61e82086c06b1c6903d60358e3a81af01ac06b40ed80d63e02074c06b1d1103660358d02818301ac69340b180d636a2054c06b1f3902960358f28813f01ac6f8409d80d6353a04dc06b1dd502460358da6811301ac70c407380d635fa037c06b1f3501b60358dca80d301ac6aa406580d6365a02ec06b1bf1016e0358fd8807f01ac799403b80d63e92011c06b1b6100260358f88800b01ac71e400380d600242b9839b0006008c06b80d10196033c16081ed000a18f201cc06b0c45002603580090006008c2b980d701a21b2435b803b007205cc8a581c503ca00fc66d8089233100fe2b784e9022a064a018c0cf09e900be2e585d505e9002603585730676000c06b80d10196033c0c2833f05b6001625a81c080070024001806b067e0982001c06b0b5a15cc00487a10ef21e7422280d701a2032c06781850006189c35583df0b96176435c81c90656145410a919a8007061451d806b030a002422283dd0ae6035c00284a30046034406784870efe00bc018827f04f200fc00184f300b601740328e092702386a032c06b00060484032819100e501966c293811ab9017603586c7000610b475a8eb10242359c22383f117fd016e0358315069900fe03580d700ba016c01f838f1c29016e74b805a80bb3cfc1c78e4880b701ac2fa910d11da412471381f926b20c54363805b076900c603584a3088a15cc243877f00623fc47868fff1fce3a9422585e48063128c0688573090e1dfc27986c700623be47818f090bca194447488ed20be415c9898d770236284470988d91d6d00c6035818500061dfc0188ffd00ba3a8a018d10d11da41248848ea11d2a0ffc0fa8d65045a284472f402f80d6008c2b984870efe15840178e6b1d923dac88488390ff213ea017c06b0ac215cc06b84a3088a008c06884870efe00bc27986c700623b147608ec70bd2193c33888ed20ae4c4c6b4811b142210b2018c1850efe00c47348f6900bb0b5c184823d04aa251c95b8c10806317d43278671270223b47338e63209207d41ff822d1abe284472c402f9d9a39b47b08f6d221217cc3278336800b01ac2d6857300121e843bb87790f3a111401180d7019e0614243832b244a00143658ccb005e00c451d803f276201747368f6f1eda0b5c50d405d80ca3ffc752865100b9019632982791cc23cfc02ec2d7025500fe7868eb904f23b32018c255049e0254241400580d648943ce80d7030a1dfc01886cb07ba332c18180051dfa3b0c759827911be00be6db8649233500160358003030a1dfc0028f631d323fd479c82d704f20acc11e88de800b17d401788e911da20fc82f90492212399472e8e9b04960fec30c8004806301ac7b38fd91e023fdc0188e9e805f44341e48670801301ac011857301ae033c0c285ad0d6e09cc00482b30c461e3c03f9045034a4b14017400980460b8403581851a0e15cc1ee92610d8a1adc01180d703da0a9c18a83190a56171c3c7870b260a09ec00488a7005900c647c9108805b10f42ac806d0c61009603580251dbe0b34775402580d60b5c10e402380d615cc06b8025005a008c035833f0a5603440b186ff006215e2011c06b030a00e4016857301ae009418480d102c642842b5811901960cfc25a93410b72341c08e8621004600fc6088b3706920174183836714461adc982405d8b72007487c83dd02a5008e035856b02320cfc2b981850f3a15e41ec82af01b2008a01fc06b1a0e1a4c12a818506120f4c2b99087007e1e3c1838156807f01ac683833f14461b2435b81e5260a0d9c2ad402d80d600e4012857301ae0614016809500d614ac02c80cb01a215e42b9879d0d920cac3bb87790b1e1b141cd85b9030a02fc18f803f0842145c0c382c3074900fe9698a4700b6246a016c06b047a341c0c2870d05da00b43e5894304aa002c46f8989182230545f885a10abe098438e80f5180a067445e402d80d61c342b980d701a2009401686df047a341c01c813d030a02542958059007d016e1f58115010100fe51d803f148d0166035847b04c210ec07986b4807f00fc0138abd15662ad455c871d0bba157c1a7908a807f304460a8c0b15461c742d090b70c6e4e2c5ff403b80d606142b980d7019e46da01cc06b0ae6035c067863c80631de42c48163214215ac08c817506d61152017c0190061009603581330a0e15cc06b80cb019e06140128775105a00bc16d4031a40205e2017c019053d009603580190ae6035c06580cf0c7a0a7c03585ad030a15cc06b80cf003204d4099863d005e0094283803108f6432c13084eb246a1e3c3628223236e054415981a3148e0e4c089861c806304c40998507004a0064101805b02f213cc90084cd09d100be035857301ae033c31e806b004a00642b980d7019e05e4900806b06dd00b6202815c804711541f287ea803b0ec40138bdf14760ef400d40018f4e00740188039000201ac36286b70d92)) (q (ReplayFast.packedGroup 6 0x53c046857f0b1e0462046c43f022602340c682f2811b10fc02381132082109c0a7808d08a6117c81d85cf0b96056c07e83970bbe08f439a82f1062e070431e411386a20cfc21f80470226045c04381ab0051045e02384290b9e05841594113808e007c08981630b5605ec05f411380720aca07dc01b03e5039e27281bc8173002c07340b181f628943d687ab0d2214e429781b90172232a056cabb004e075a04cd12703bd01ee0ec883c80d7002c412401b8fc6006c035870105661bfc14885bf04ce000c00587bd243204da035c7e306a20452005c00b01320acc056816c80430df40f7400b801608f4058400b81320084005821d09ba02c43e58351022604540b68233043e0df4159806b022e01ec16f8291035d01ee14881b080d70d4408985ad034a12c2010c00b0f9602c4098806b013207240d9400b813202c43e5800b0eea004c1a88113022a05b4010860d00f62b341f7900903120acc056c21d06fa086203dc0c7004302c43e5800b03e605a4010824301621f2c3ba806b02620a4401a849700f6233c80492a7074e1c6c126823103ba038c0de833d08ea0394144885b10ae1fec4368537097d01ee3ba801301420d4408a86a10d4a1ae480b810f003e0acc82288291ce900863ba801300d6028409883510226045456680d7052228b43de80210d4a1ae408782b3208a486473a4021a01202b42ab81be8027008400981e703d6064a035c3510226409c35488eb0e62233c03583b2801706cc3e580b106a205b41198255043a0df4159807b001607cc10f811303fa078c0ce8583045608bc08b815701c609740ef808309e6069613381a4845f1c743e580b1022a1b7c089822f01c60b7c19081de833b05b41198255043a0df415980b10f9607cc10f81e303fa1c7403d800b06a2045436f8113033a045c11780e305be077c43f88c3114a23f4115422f88ea1a5459780e522c906ce1488034825b03fc31e41218ade077a087c4c70b3d043607381f28213137c05441018abe2ad2036c109021e01b2055c091021a0424080809e8153038c0138ab280e711542d6811880cb13cc0ef402382da04b403280730d8e1b1402d810f004501ce039823b045e0482032c065036602ac36280a884db0fbc10a426b89f2077a132c269095d098e12d80d684c310cc0ef40c98c1603220c2c64f12c100760c2801c84bf06149304259830a0fa2025c1850095095e0c2829c84a706141c44251830a0eba0ecc18503b106c60c281b0835f06140d7400b830a002a127c18509b509360c28bde849706142bd4249830a18d2123c1851471063e0c2818e815b0614056423f830a0d4a11ac18504ad045e0c28116846706144a14231830a1d32115c185128d08a60c288f2844f061498f4225830a4ae210fc185131108760c28bf0843306145514215830a1faa101c18507bd07a60c283dc8387061457b413382663fea0d2c1a3000616fc01541498a3a1c5a020c1e921f211ac51f40078a02001c441401b887e06143f1823d0566125c02083410366070c00d40418522085402081490322061410a83510082052424b823d13da077c03b85710fc6045437f82b3076e210400a83e9280a092411186c7010105263f18351022a1bfc11e820311fe1f8c1a88115047a0acc822807e808308f43f18351022a0cfc0a48649034a08640208185082508663f1849722321bfc0c88841043e020210ac23d0fc60d4413e81148427061417342018c66113424b41ff830a084a0fec185182907e60c28c0080f7061403d825512862fc41be82b30e1a167a0f0c44f1b35062613a85de82d31f2c1a88148822716042c9811282ab1d4427e860f0355029e00087d9204e086c17d83ee80ab015405340d988f6469c0ef4001830a01ac0f781df0fe2125c000802703c21cdc2b1863711c20e340aa83a922260e7448940018002013e0e281f280030614035838d02da1fc45ef849703be158c31b871f22260cf44848001148603640b488c9236e240c0714001830a07bc035838d02da075c55185a70ed6077c2b187f117be125c31b91131216221c3c58667067a0624605871f0f121b7c02790d30f2a16a483882910001013e0c287f100d6075c24b81ef03be0c2402781c5065205b40f986370dc616ec55141f7830a009c55d852502a907d60c2815483e706140ff41478d524f4204ac185071901ae0c2809503c2304419f87d700d5028619f8146812b06140ef933d03de007409887d9012a0554131814701422a8c60591ef1786167c36f887f0c7e242c5f78b368143061404a81470262098c2b187d9004e2ad405082a90b3e1b7c43f863f12162fbc24b40a181420ddc0b640e3830a038c55041f1830a290a0f7c185003507b60c284970e9a0e820f1c1851475078601381c51571077e0c283ba83bb06145d141d7830a077455341a7863e069a03cc2b3078206ac01c80790a7507360c28300838b0cfc0e287dd0e4a12a43b141c9830a094a0e2c1850ae210920e1c377047a0aca0dec18504c5039e0c2828c81630614073407380e6019411880b080d701ac0eb413b80d604ea0ddc06b057506ce0358564835b01ac24541ab80d60f320d4c06b0699069e03582ae802b01ac00a41a580d615320b3c06b02cd02ae03580aa834701ac511419d80d643720c9c06b04e1063e0358356830f01ac2e2412d80d6) (ReplayFast.packedGroup 6 0x8c0e180230c7a009c00081fd001608940274005a30e00a2000c027000201640bb8023021a0014010922b143a15740ef90b90c7900863d3818e800b1e9c0058027000a0ac401080cc800b000402c810d0ae21ca41e787a7004e087c0bb80050b6a067c011922b143a168400d80ad010622f403386df10320f8436186410c8a1ac4025803d039d020e3b485b3001602c4278863c80cf0004086802700b205dc9158a1d0b4229c4289405980460dfa002c0050151012e10180ee807b164c240816e8047000400280a9028e008c013833f000a02a4005800103fa16c41488035003607cc38e818f03de06843b791c9125224ac44f803d09ea083c8208a1d09fe1684454847322c2077c02581f900ab23f424b404b86a213ac02c852b07d900f601381fd0046006c0f9871d0016000400280a90522063c0f791c9125218fc848876f009613d40f781a1004e0cfc1079041007a149c50e81df03f60bf42eb82970dbe0dcc43f8243000606f201ec20f018a149a011c0ad000a02a4005800102fe051c1ac82b300aa00f439481ef009602540119091110e4e5483782970dbe0a44193812505ee0bc401a905904ce019a011c0ad001600140548001028e0d64159803d012a012c3948055004e07f43b4833f0b72228442a89290f56095c29485350d22020c1488035011206f48e3871901be03cc2a08097048640c42df828906d247d4105849725fa008a04bc0010e52034c2c5852b23ea239406b4089890e077c013803504b2080405d818b013e084c8cf811a81071ca40ef802709ba13c401a820103aa07c43649246807b02b40138005015200040a381fd0ed2002c0f9808309e200f44948088807b051c056800b06b20acc01381fd0ed200f486f84f4810700140548001028e08540f980ad0016009c0fe87690b62169c04189292122221c0f7804b012a068483792f7040a1dcc02d80c1115217c4122848908060c32041c769028e002c0444055815a002c00280a90002051c1ac82b3004e07f43b4833f02fe042c02a8929010607cc044c04b1969020e276821b0e5215b432481e105ca44ba02ac0ad0ed2169c443803d012a02e201ec887004e2874056800b03e6025404b40058002009c25b800b052200d40728089007a020c1d3800501f24b442dc817f03fa1a540f7876f27961514494892d037a18fc44388b50986162c0ef8099015a02542d380b903e613d402a8097143902e6394912c8133009c00d85ad023204740f986df143a157c67485a10a2642a40f8400581060e9c01e8089052200d4072800b004e0cfc0fe869503de1dbc9e58545125224ac49681bd0c7e235445a84c30b16077c00286b701ea391c04a8381003616b408c811d09f607cc36f8a1d11da1c742af87450b42415c289850f0bd2051420040058016068c04a800481070a4431e808310460002041c089004e0a4425b80f903fa1a54000817f006a0394005938706b616540f7804b01ee1dbc9e58545125224b40de863f116a130c2c581df09e617440f28a1d081605049c581f0807b165c2c987670b060224148803501ca002c25b8001004e02641d380b926a64b440fe869524761514494892d037a18fc45a84c30b16077c27980830ba20cac01e8a1d081605048eb81f0817300044a5819a81330a4400093870c790226148863d0fe200060788117001602e40898027043e07fc00081fd079603a4495892d11aa216424b93e3006a02240f9801b093a047a044cb6d0131000607881ff052200d40138113022e04c40de80bb0172039400584b7046200043ec872f1bb228b470f400181e207fc1488035092e009c1188113022e04c40de80bb017212dc07280010ade07140f985b9015a04ac50e850121f202540448a2d024d04ae19e871f001604aa098c027043e07140f9871f000216e4005813100aa02b450e8497067a04ae4a681ee81e3072c0d940e98d2a11e205cc0e903be04ac05c80a881c703ec05640b98226038c0da80b901e207ca071c11701c607fa078c4330c3618f2071c113092e083421984ed0436002c2b78027067e07f41488721079600d407181bd029e02ec0f98649153e2b14078804718ba007c28387bd0a2205546ec40e3801613a407186910989053e39b8113004e0cfc148803503fa05cc10d85b50ade06f40a7835102ae190c2418505225e22cc362811482af240404291d8829f02ec24b833d0e6e0f2c106800b0226009c0568215046a0d64473892b0566287446a886d0a02056418588fb21f20a5c8ba8dd90dbe099c17c412b822603a40ef856f0b6e02a427684331df625dc47585810b1a125c87c8117041a0a4419f81bd006a4db409580bb012a049a08bc0270499043605c81f281d3045c0748441029e002c01381c3038a04320a7c027000207f208fc0ad06b20aca08bc7a703d2002c013819b049a044c19f8291006a07b427781f28227044c0d940e3804e037c072901f01c5044e01381d503e103a601381fc816737ec6da8e40811b09a48c490710ace014c307922703ce021408f81150232115432186c921550216023843f010a183c8c4922720820f0a012c0250226394c16580e8810b10fc023808d0cba182c89a92272076117c0598351010902ce6db9041060e1e3c0b281a8810b0cfc04381950a02154404281710166035a089c0251d01023621f81132082))) (q (q (ReplayFast.packedGroup 6 0x1b24010849680b30144002805905661b24005813700d5016601882f280a7003c02080170016001402f84a3021a035c36386c9015e125c049841500ee040c6ad405180160014028815f00820164029801700ce043436386c9092e024c08a809502a5019e02c805300a2017e00b81b300fa172c22d800b000a0176364849701260086111802080b3014424f851b01bd014e00280510366010402984a301ae096c2e681eb02be174c03980ad01ca145c28085db00161b2496f849701e201dc1f38167269e00ac655817d017e0c5c0d3405380fa499c0e381ba809702540d640418c0e04aa018c707023900ae057802980be03da00fc7290e620852002c6f1000a462421f801f0e9607ca00fc08d015a46241c18040800f125c87c809d1e4500160d981cd04ce001400f8007017a00a423f82690961007e0038005003e033c014847f0b160434258401f80a6024c00b8028800b183c02980050fde0392002c065003e014c2c580070c1e00c413386c5096211fc002401f80a6162c307801f0fde039403282670055007e029858b0016001c30780310366099c96f801f230a019a00fc00700a6162c133860f0062079c35c86b3096211fc00280e501c2047a002c1e701a6016400240078c1e014c01885810b06127c25384a50b5216b407281b3018e017400386b3241e034a003c00b0c1e014c01881ef01fa001c0f3930500961b2c238809f012e134c1eb806702e6156426c86d903d2007a033c0f900f5012e0f386c501de034c025855507ae065c94b86dc80bb031c2c1849f094e12942d485ad036602b4307805301ca16142c0803103de03f400381e7246602c4074805d260a1b2c07980ef016e15640b8806680bb002c35b80a302220172079d3050d9603bc269855902e603e2077c4fd04d903a62d68094814704cc17580c7025100ee005809500020d3c01d40298c1e014c01880a30c1e014c01881e7005205d40cc806714560392070c0530c1e00c40ba9020818706440e6401f803e04fa05dc0ef02010276077825280ff03bc128407981de093a024c0ef0a650106077823e807303bc55a402f81de2832016c0ef1579009e077895a804b03bc4ab401f83de0e541b0835f1e8d000e0018831001606cc00f80970c821b148d780ad011604ca00fc2b30baa172c001801f004a0fcc01680270baa172c00185a9069500b62e5801f07e6009401685a90956161c23f80490b960fcc1598003092e00bc1c58501029646bc28c87270082015a017c0490baa174c19f81352006428c0838029005e11ac1b1402d8baa172c0018717003e0e1c05f4025803e0acc2ea85cb00061bc4012802d0e2e0e1c0a5402d803e01340129341092e000c05686f10366002c41882b30176145c28e808b00ee04cc0a680c30d6e024c016873302b9009637881b310620acc00180250de20acc2ea85cb004f1c5c01c401f836620c415985cb000612bc378801f00fe00949818038804b02ec0458024803f007c25786f10baa172c00181490b96014439385d300f1007e25786f101ae0acc2e98003235e096c0c38039003e16a485940038366000c059801b004e15cc074809d052a03cc15080bb10620acc04586f10049009e0018573004e060c059802a804f0acc00185ad0ae60cfc01380b3054203a489e860b02be11f426082c5023a014c73a808b0365030e07785b901f20384644408b89c602a2013c33f004e022422a86c50345009e00180b303660a8407486f10172022c2c6858708fa11fc01386d1067e125c0e6812100820494014817102460202001c0ef00061b7c125849700ca0434275800b003607cc33d80a8806304842b580e4800703bc12580310296031c2d68573000603d404e80c281eb000c95086f1002b1b2400a40c38186081c37882670c3d020e09081cc8063019408c8139006204642d6857301ea1de40bd81310a42006c50b8083000504c607a8119208a007c2c4858f0b5a1bc41f3800281eb1b240d1403182321b5401880f50e2a15ac0e6810c81eb046429f853d0daa1834001914d027216b41f340318ae61d5c37f86fd0ae2411400880e5006203d208cc573020b1b2408a40fb8c6e03ea041c6d5229a096a033c067010502ce2df82670005020e0418028813b16042c9811880d30274082806880f701ec11480b28097012c069412b894201f2000c1e300020862093c1e3041a07d2092c0590502034a051c151014503361bd81ee810b033404280d281c7002c9db92f301c5018e031809282470a042ac80930161045e04c8116823715ac08d411f805205c4152411d8c16039208dc159230e0c3a08bc0c104c2033207fc03d04c2034a049c0ff0125044e07f86ee811f03fc04740f781fe03da07cc0ff01f100d61358034819f033c01a410d89ee00d2085c123006901ce2b98072805f00bc8d740f58b5a04ea079c573027903c612f824881df000412340e98ae60fb2019c3510065024e220809281cb110421540df8882109a069c46f03bd033623381de818b11a40ef40c189da077a05ec45d03bd02ee20b81de8173106c0ef40b188a6077a04fc45103bd026632481de812f190c0ef408b8832077a044c64703bd021e22c81de8107021c0ef40678116077a02cc43703bd012e21a81de807b15b40ef4027867e0f5a011cedf056e3b52010c0bd050e08e413b4001804e) (ReplayFast.packedGroup 6 0x49c28281ff02e61564459800500320acc9a1815c800b000c19f81bd0366001c27080a904c200348b68089012e0f5c00a85050b6a10fc0e981ff02e6156406280050021006624b81f30c6601c476b82410f2a212405d891101d5003e001843f002a06f40d9800709c202a4130800d22da16d419f8177001e022404b84d9271a0f5a007c003001a06f40d9800709c202a400a843f001e07cc1308009010a085401d8496801f000c0bb82610b6a006c04c800f01fe1ca46cd8047075a1aec30240158366048401740078366020c00c801501520984006916d00120cfc005801d00b6007c044809707ae001c0f7401f80060024006800b002a02a41308019003a016c0428094803b000c10a86c50109006600a80a904c2003401e8099001e03fc023800b03660cfc006812d002a02a400e85b9092e00642ac87c90e5207d409383351e390076283858d00ea350a00ac00303c6002401683b9037a002c00a81b2801b000c0f18009005a0ee40de800b0366137400680c10152005634a85c90a6a0052006c1b3039a000c00681b302261374009c1f3003a004c1a08496803b06cc096817303e615c419f800905664054591932505de010c0f487290421004e0018571001200b400d80ad0ed206f42d181e3077206cc005838507ea222c446888f144a221c44f836d0f5617ac0fa85290a6a1b7c1008d9a801b00240168563002600e40068cc303dd003600181e3001200b41dc81bd001606cc49588d5001a10fc2b5812d02e600748dd86df1c561e540568cf5056500761a28a2b0565004e0098003001200b40de81e307720a4c056840d0b3a1374013802500160a3c07185770eda007443f903511861e9424c401d86a21b7c0824013800606f40d9892b113e0152004c04f03361fc400581b3001207d40f183a3092d0026001800903de0074000800b00260284019818101761b7c2cd81bd015207d40f180390b5e11d43a484ff12122504434836501b6125a009c0030002066c0f780ad06f610fc090800902e6002c0d981bd0152138424b81d1024e0294364803e801307bc00480ad033607bc21f8173000207dc0fa82b30e3e0ce425d8a2b00710026000819b00161f643ba8013204e029c39582b3055a0ddc0248008802f000c0de80a9021210c434a8015897a038a007c03d022d001e2ed85e30baa0dec1bb80ad021e0aca001c19b087e003c0018497000e1adc020858b01aa002c00b81b31236492c01081110591001e003858b001e06cc24b812d039a005403b802322e2024c4e8801e8047162c001800f090e35cc6a880911b7a36ec06e80370c9e0afc097401f82e6162c001800f0082035c06a801f0365005600781b3000e04b42c58017039a05cc2dc8003092e010406b80d501b2048400a80d3003f00ac0df4015801e000c020858b095e005c2a98547016228fc2114007836604b42c58003001e035425781b3000e4b9404580b9002a00640df40158366003c0018015012a00a2003c00f0006125c00a858b0082035c00b81b3269a02d42e685d3096229dc2d4800701b200ac0254007801e000c24b80410b1612bc00b801501ca025402381ac800706cc0e681b3025a001c35b801f0046000c3ee82268047125c133801715ba0f8c040401f800e000c35b8015003e066c00b83e102ee032c068901516460f8c81f8179042d000e0f98007002a085435b849704ce02b400b81b30046000c1f18c5d25d2015c0f7837b046201fc03c8e168007008c00a849704de099c00b800f010208842e585d50006069c08d870e8047001c00a82150d6e125c1338017004602040cd8955028e0faa011c1b307c625540964007892e09bc1338015002e003c3658023002e002c24b911918f201142b8819b0b721d8c2a480310462001c79e82371d7100c600a8034805f076c0174029815601b40344017802a1b1424b8017004700ec0f9401780161af436284970d660054056800f0366026403b8023002e370402d813322e200c41c540238016008c36284970d6600540d9808b012a471c85281428047003c6988040802f003c35e84af1a621b1400584871fee3c047fc8feb030a005400782b5002e016c037809b02d60ae42ff875505c603b200bc2b5002a003c0118fb31dbe0b6415f8fb1002e3dd2011c2b5002a003c165816b1e02008c00bc5ff0eaa0b8a00ac00f0ae616b405984b108fe11f40208262801f003c059800b04ce125c06881b3002a019403186c90d8e02540224015801e002c13384970d9206da007c49700ca13ac0d981cd025a0054006800b0b16082448d800f038a33140f981e3074607d2007c077039a04b40b98029002e003c049804c805301dc0e6812d02e600a4026d01503e6085431b86c71b8500560068014808b011401f4041800a099201ac0cd015900867808f3b045a3fca00cc06102e6023a008c6d90da202fa006c019001a004405e8087230a073200cc12d002300d4006c00b001a07cc00c80110942128c24f810d25be1b1c3648041092e00ac31b8e450206380a008c1b300220082020c6c92532125a010c051000a032403e401980a6001400c400d80a600140068019803201340dd40198082035c08584a324cd004602380510185003600680110032014c005800504b617342e9807d021a1b1c02e400d80a6002c0028059001a011c363825b0ba6)) (q (ReplayFast.packedGroup 2 0x4a003c003092e00340d9800501ce01bc7d780fb01290016001800d03c6002401683b9037a06cc005800709c202a41308015001e07d40028085015a0db424b89311122025487d40058006003c0fa843f002a06f40d9800709c202a4130800d22da16d419f800900160264044809703e6125c95d83d703a6) (q (ReplayFast.packedGroup 1 0xc0d9800501ce00340de81e3001601dc3628dc10d661af4914928d1ff237a49088e42800f000c0d9800501ce078c004802d0772005c24b8007069e) (ReplayFast.packedGroup 0 0x206cc0e68007092e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31051 : (runProg 6 (evenMask 217) (s31051,get4 s31051 0) p31051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [18, 27] [40] 0 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h48 h78 h84 h87 h88 h92 h93 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s31051 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z930 u84 84),(R (R Z4897 u48 48) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5763 u48 48) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),Z7029,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z166,Z3598,Z166,Z166⟩,⟨Z1165,(R (R Z5105 u78 78) u87 87),Z1165,Z1165⟩,⟨(R u109 Z1930 109),(R Z6132 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2772 120),(R Z7251 u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z354,Z3843,Z354,Z354⟩,⟨(R Z1359 u92 92),Z5300,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6532,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2985,Z7478,Z2985,Z2985⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4496 u48 48) u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1529,(R (R (R Z5500 u22 22) u48 48) u112 112),Z1529,Z1529⟩,⟨(R u109 Z2315 109),Z6800,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3169,Z7699,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3452,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z4949 u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1774,(R (R Z5823 u48 48) u112 112),Z1774,Z1774⟩,⟨(R u113 Z2603 113),Z7098,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3653,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1275,(R Z5150 u78 78),Z1275,Z1275⟩,⟨Z1981,Z6230,Z1981,Z1981⟩,⟨(R u120 Z2815 120),Z7284,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z392,Z3878,Z392,Z392⟩,⟨(R Z1407 u92 92),(R (R (R Z5347 u48 48) u84 84) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2203,Z6593,Z2203,Z2203⟩,⟨(R u43 Z3018 43),(R Z7529 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4706 u48 48) u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z5544 u87 87),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u45 Z2336 45),(R Z6847 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3208,(R Z7738 u92 92),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3503,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1014 u24 24),(R Z5010 u93 93),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1837,Z5960,Z1837,Z1837⟩,⟨(R u120 Z2659 120),Z7151,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z270 u22 22),Z3710,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1313,(R Z5198 u84 84),Z1313,Z1313⟩,⟨Z2020,Z6366,Z2020,Z2020⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7416,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z472,(R (R Z4030 u48 48) u112 112),Z472,Z472⟩,⟨Z1424,(R Z5387 u84 84),Z1424,Z1424⟩,⟨(R u107 Z2228 107),Z6658,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3068,(R Z7578 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4779 u48 48) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1585,Z5611,Z1585,Z1585⟩,⟨(R u49 Z2493 49),Z6873,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3258,Z7773,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3563,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1124 88),(R Z5070 u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1879,Z6034,Z1879,Z1879⟩,⟨(R u113 Z2725 113),Z7214,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z308,Z3794,Z308,Z308⟩,⟨Z1330,(R (R Z5242 u48 48) u112 112),Z1330,Z1330⟩,⟨Z2053,Z6420,Z2053,Z2053⟩,⟨Z2958,(R Z7448 u92 92),Z2958,Z2958⟩⟩,⟨⟨Z509,(R (R Z4234 u48 48) u112 112),Z509,Z509⟩,⟨Z1468,(R Z5433 u22 22),Z1468,Z1468⟩,⟨(R u43 Z2246 43),Z6755,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3102 u92 92),Z7617,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4838 u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1623 u87 87),Z5669,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2518 113),(R Z6992 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u120 Z3299 120),Z7791,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3375,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z934,(R Z4911 u78 78),Z934,Z934⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5773,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2555 113),Z7039,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z178,Z3613,Z178,Z178⟩,⟨(R Z1169 u24 24),(R Z5117 u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1946,Z6148,Z1946,Z1946⟩,⟨Z2777,Z7259,Z2777,Z2777⟩⟩,⟨⟨Z360,Z3858,Z360,Z360⟩,⟨Z1365,(R (R Z5306 u48 48) u112 112),Z1365,Z1365⟩,⟨Z2155,(R Z6538 u92 92),Z2155,Z2155⟩,⟨Z2989,Z7483,Z2989,Z2989⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4570 u48 48) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1538,(R Z5511 u87 87),Z1538,Z1538⟩,⟨(R u109 Z2320 109),Z6809,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3181,Z7704,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3464,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z991,(R (R (R Z4961 u22 22) u48 48) u112 112),Z991,Z991⟩,⟨Z1780,(R (R Z5838 u48 48) u112 112),Z1780,Z1780⟩,⟨(R u113 Z2613 113),(R Z7128 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3668,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1284,(R Z5157 u78 78),Z1284,Z1284⟩,⟨Z1988,(R Z6312 u92 92),Z1988,Z1988⟩,⟨(R u120 Z2821 120),Z7398,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z406,Z3882,Z406,Z406⟩,⟨(R Z1411 u92 92),(R (R (R Z5358 u48 48) u84 84) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2213 43),Z6598,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3035 107),Z7533,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4746 u48 48) u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1573,(R Z5550 u87 87),Z1573,Z1573⟩,⟨(R u109 Z2360 109),Z6851,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3220,(R Z7747 u92 92),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3512,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1063 u22 22),(R (R Z5031 u48 48) u112 112),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1856,(R Z5992 u92 92),Z1856,Z1856⟩,⟨(R u120 Z2671 120),Z7169,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z277,Z3716,Z277,Z277⟩,⟨Z1317,(R (R Z5211 u22 22) u93 93),Z1317,Z1317⟩,⟨Z2029,Z6376,Z2029,Z2029⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7420,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z480,(R Z4066 u87 87),Z480,Z480⟩,⟨Z1428,(R (R (R Z5409 u48 48) u84 84) u112 112),Z1428,Z1428⟩,⟨(R u107 Z2233 107),Z6698,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3075,(R Z7588 u92 92),Z3075,Z3075⟩⟩,⟨⟨(R u16 Z778 16),(R Z4792 u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1589,Z5630,Z1589,Z1589⟩,⟨(R u49 Z2505 49),Z6883,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3263,Z7777,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1134 88),(R (R Z5079 u78 78) u84 84),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1885,(R Z6062 u92 92),Z1885,Z1885⟩,⟨Z2742,Z7223,Z2742,Z2742⟩⟩,⟨⟨Z323,Z3810,Z323,Z323⟩,⟨Z1341,Z5257,Z1341,Z1341⟩,⟨Z2076,Z6432,Z2076,Z2076⟩,⟨Z2965,Z7454,Z2965,Z2965⟩⟩,⟨⟨(R u43 Z522 43),(R Z4338 u22 22),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1477,(R (R (R Z5449 u22 22) u48 48) u112 112),Z1477,Z1477⟩,⟨(R u107 Z2271 107),Z6780,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u45 Z3108 45),Z7623,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4860,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1628 16),(R (R Z5699 u48 48) u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2523 49),(R Z6997 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u120 Z3308 120),Z7796,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,(R (R Z4932 u48 48) u112 112),Z954,Z954⟩,⟨Z1749,(R (R Z5780 u48 48) u112 112),Z1749,Z1749⟩,⟨Z2574,Z7073,Z2574,Z2574⟩⟩,⟨⟨Z189,Z3619,Z189,Z189⟩,⟨(R u120 (R u88 Z1243 88) 120),(R (R Z5127 u78 78) u93 93),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z1956,Z6164,Z1956,Z1956⟩,⟨Z2787,Z7264,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z368 16),Z3862,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1385,(R (R Z5319 u22 22) u84 84),Z1385,Z1385⟩,⟨Z2177,(R Z6554 u92 92),Z2177,Z2177⟩,⟨Z2994,Z7492,Z2994,Z2994⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4632 u48 48) u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1545 u22 22),(R (R (R Z5527 u48 48) u87 87) u112 112),(R Z1545 u22 22),(R Z1545 u22 22)⟩,⟨(R u109 Z2324 109),Z6830,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3191,Z7725,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z998,(R (R Z4986 u48 48) u112 112),Z998,Z998⟩,⟨(R u43 Z1789 43),(R (R Z5854 u48 48) u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,Z7137,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z233 65),Z3682,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1305 u93 93),(R Z5170 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z1993,Z6332,Z1993,Z1993⟩,⟨(R u120 Z2871 120),Z7404,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1416,(R Z5373 u84 84),Z1416,Z1416⟩,⟨(R u43 Z2218 43),Z6616,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3044 107),Z7537,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z688,(R Z4758 u78 78),Z688,Z688⟩,⟨Z1577,(R (R (R Z5580 u48 48) u87 87) u112 112),Z1577,Z1577⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6855,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3237,(R Z7757 u92 92),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3524,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1078,(R (R Z5049 u48 48) u112 112),Z1078,Z1078⟩,⟨Z1866,Z6006,Z1866,Z1866⟩,⟨(R u49 Z2688 49),Z7194,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z292,Z3735,Z292,Z292⟩,⟨Z1321,(R Z5221 u22 22),Z1321,Z1321⟩,⟨Z2041,Z6388,Z2041,Z2041⟩,⟨(R u113 Z2921 113),Z7435,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z488,(R (R Z4104 u48 48) u112 112),Z488,Z488⟩,⟨Z1432,(R Z5416 u84 84),Z1432,Z1432⟩,⟨(R u107 Z2237 107),Z6725,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3079,Z7597,Z3079,Z3079⟩⟩,⟨⟨(R u16 Z783 16),(R Z4798 u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1593,(R (R Z5646 u48 48) u112 112),Z1593,Z1593⟩,⟨(R u113 Z2509 113),Z6916,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3271,Z7782,Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z141,Z3578,Z141,Z141⟩,⟨Z1140,(R (R Z5086 u78 78) u84 84),Z1140,Z1140⟩,⟨Z1889,Z6072,Z1889,Z1889⟩,⟨(R Z2759 u22 22),Z7239,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z341,Z3817,Z341,Z341⟩,⟨Z1351,(R (R (R Z5263 u48 48) u93 93) u112 112),Z1351,Z1351⟩,⟨(R u120 Z2085 120),Z6442,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2972,Z7458,Z2972,Z2972⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4352 u22 22) u48 48) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1490,(R (R (R Z5468 u22 22) u48 48) u112 112),Z1490,Z1490⟩,⟨(R u107 Z2278 107),Z6785,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u45 Z3124 45),(R Z7688 u92 92),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z904 u22 22),Z4866,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u16 Z1641 16),(R (R (R Z5712 u48 48) u93 93) u112 112),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2527 49),Z7003,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3320,Z7831,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3415,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,(R Z4942 u84 84),Z960,Z960⟩,⟨Z1769,(R (R Z5791 u48 48) u112 112),Z1769,Z1769⟩,⟨(R u49 Z2588 49),Z7086,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3635,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1255,(R (R Z5138 u78 78) u93 93),Z1255,Z1255⟩,⟨Z1964,Z6204,Z1964,Z1964⟩,⟨(R Z2809 u56 56),Z7279,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u88 Z385 88),Z3873,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1399,(R (R Z5331 u84 84) u87 87),Z1399,Z1399⟩,⟨Z2197,Z6572,Z2197,Z2197⟩,⟨Z2998,(R Z7522 u92 92),Z2998,Z2998⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4698 u48 48) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1563,(R (R (R (R Z5537 u48 48) u87 87) u93 93) u112 112),Z1563,Z1563⟩,⟨(R u109 Z2328 109),(R Z6840 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3203,(R Z7734 u92 92),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1005,(R (R Z4997 u48 48) u112 112),Z1005,Z1005⟩,⟨(R u107 Z1827 107),(R (R Z5867 u48 48) u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2650 u56 56),Z7141,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z247,Z3690,Z247,Z247⟩,⟨Z1309,(R (R (R Z5184 u48 48) u78 78) u112 112),Z1309,Z1309⟩,⟨Z2006,Z6350,Z2006,Z2006⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7410,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u65 Z449 65),Z3976,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1420,(R Z5379 u84 84),Z1420,Z1420⟩,⟨(R u43 Z2224 43),Z6630,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3056,Z7553,Z3056,Z3056⟩⟩,⟨⟨Z750,(R (R (R Z4763 u48 48) u78 78) u112 112),Z750,Z750⟩,⟨Z1581,Z5595,Z1581,Z1581⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6869,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3246,(R Z7764 u92 92),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1093 u93 93),(R (R Z5062 u78 78) u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1874,Z6016,Z1874,Z1874⟩,⟨(R u113 Z2714 113),Z7202,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3763,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1325,(R (R (R Z5230 u48 48) u87 87) u112 112),Z1325,Z1325⟩,⟨Z2047,(R Z6410 u92 92),Z2047,Z2047⟩,⟨(R u113 Z2934 113),Z7443,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z501,(R (R (R Z4170 u48 48) u78 78) u112 112),Z501,Z501⟩,⟨Z1436,(R (R Z5424 u22 22) u87 87),Z1436,Z1436⟩,⟨(R u107 Z2241 107),Z6743,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3092,Z7601,Z3092,Z3092⟩⟩,⟨⟨(R u16 Z791 16),(R Z4816 u87 87),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1617,(R Z5660 u93 93),Z1617,Z1617⟩,⟨(R u113 Z2514 113),Z6958,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u120 Z3292 120),Z7786,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨Z161,Z3591,Z161,Z161⟩,⟨Z1161,(R (R Z5096 u22 22) u78 78),Z1161,Z1161⟩,⟨Z1913,Z6112,Z1913,Z1913⟩,⟨(R u120 Z2764 120),Z7247,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z350 u87 87),Z3823,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1355 u92 92),Z5276,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u120 Z2094 120),Z6502,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z2978,Z7471,Z2978,Z2978⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4450 u48 48) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1522,(R (R (R Z5489 u22 22) u48 48) u112 112),Z1522,Z1522⟩,⟨(R u45 Z2311 45),Z6791,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3139 109),(R Z7693 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z908 u22 22),(R (R Z4884 u48 48) u112 112),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1655,(R (R (R Z5744 u48 48) u93 93) u112 112),Z1655,Z1655⟩,⟨(R u49 Z2531 49),Z7008,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3328,Z7841,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z931 u84 84),(R (R Z4905 u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5766,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2552 113),Z7030,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z167,Z3599,Z167,Z167⟩,⟨Z1166,(R (R Z5108 u78 78) u87 87),Z1166,Z1166⟩,⟨(R u109 Z1931 109),Z6134,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2774 120),(R Z7252 u92 92),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u16 Z355 16),Z3845,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1360,Z5301,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6533 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2986,Z7480,Z2986,Z2986⟩⟩,⟨⟨Z565,(R (R (R Z4534 u48 48) u93 93) u112 112),Z565,Z565⟩,⟨Z1531,(R (R (R Z5501 u22 22) u48 48) u112 112),Z1531,Z1531⟩,⟨(R u109 Z2316 109),Z6801,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3171,Z7701,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3456,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4953 u22 22),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1775,(R (R Z5829 u48 48) u112 112),Z1775,Z1775⟩,⟨(R u113 Z2604 113),(R Z7118 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3654,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1276,(R (R (R Z5152 u48 48) u78 78) u112 112),Z1276,Z1276⟩,⟨Z1982,Z6296,Z1982,Z1982⟩,⟨(R u120 Z2816 120),Z7287,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u88 Z395 88),Z3879,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R Z1408 u92 92),(R Z5349 u84 84),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2204,Z6594,Z2204,Z2204⟩,⟨(R u107 Z3028 107),(R Z7530 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4708 u48 48) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R (R Z5546 u48 48) u87 87) u112 112),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u45 Z2337 45),Z6848,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3209,(R Z7739 u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,(R (R Z5016 u48 48) u112 112),Z1042,Z1042⟩,⟨Z1849,Z5972,Z1849,Z1849⟩,⟨(R u120 Z2660 120),Z7162,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z271 u22 22),Z3712,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1314,(R (R (R Z5203 u48 48) u84 84) u112 112),Z1314,Z1314⟩,⟨Z2021,Z6368,Z2021,Z2021⟩,⟨(R u120 Z2883 120),Z7417,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z476,(R (R Z4031 u48 48) u112 112),Z476,Z476⟩,⟨Z1425,(R (R (R Z5392 u48 48) u84 84) u112 112),Z1425,Z1425⟩,⟨(R u107 Z2229 107),Z6670,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3070,Z7579,Z3070,Z3070⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4785 u84 84) u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1586,(R (R Z5612 u48 48) u112 112),Z1586,Z1586⟩,⟨(R u49 Z2495 49),Z6877,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3260,Z7774,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1125 88),(R (R Z5076 u78 78) u84 84),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1881,Z6046,Z1881,Z1881⟩,⟨(R u113 Z2726 113),Z7220,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z309,Z3795,Z309,Z309⟩,⟨Z1338,(R Z5247 u93 93),Z1338,Z1338⟩,⟨Z2056,Z6422,Z2056,Z2056⟩,⟨Z2959,(R Z7449 u92 92),Z2959,Z2959⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4236 u48 48) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1471,(R Z5435 u22 22),Z1471,Z1471⟩,⟨(R u43 Z2250 43),Z6758,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3103 u92 92),Z7619,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4844 u48 48) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5670,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2519 113),(R Z6994 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u120 Z3301 120),Z7792,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3376,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,(R Z4912 u78 78),Z936,Z936⟩,⟨Z1731,(R (R Z5774 u48 48) u112 112),Z1731,Z1731⟩,⟨(R u113 Z2556 113),(R Z7043 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z182,Z3614,Z182,Z182⟩,⟨(R Z1173 u24 24),(R (R (R Z5122 u48 48) u78 78) u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1950,Z6152,Z1950,Z1950⟩,⟨Z2778,Z7260,Z2778,Z2778⟩⟩,⟨⟨(R u16 Z362 16),Z3859,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1381,Z5310,Z1381,Z1381⟩,⟨Z2169,(R Z6540 u92 92),Z2169,Z2169⟩,⟨Z2990,Z7484,Z2990,Z2990⟩⟩,⟨⟨Z589,(R (R Z4571 u48 48) u112 112),Z589,Z589⟩,⟨(R Z1540 u22 22),(R (R (R Z5516 u48 48) u87 87) u112 112),(R Z1540 u22 22),(R Z1540 u22 22)⟩,⟨(R u109 Z2321 109),Z6812,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3182,Z7706,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z35,Z3465,Z35,Z35⟩,⟨Z992,(R Z4969 u87 87),Z992,Z992⟩,⟨Z1781,(R (R Z5844 u48 48) u112 112),Z1781,Z1781⟩,⟨(R u113 Z2614 113),(R Z7132 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3671,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1301 u93 93),(R (R (R Z5160 u48 48) u78 78) u112 112),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z1990,Z6316,Z1990,Z1990⟩,⟨(R Z2839 u87 87),(R Z7401 u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u1 Z414 1),Z3883,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,(R Z5360 u84 84),Z1412,Z1412⟩,⟨(R u43 Z2214 43),Z6600,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3037 107),Z7534,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 Z682 16),Z4748,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1574,(R (R (R Z5572 u48 48) u87 87) u112 112),Z1574,Z1574⟩,⟨(R u109 Z2361 109),Z6852,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3234,(R Z7750 u92 92),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3517,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1064 u22 22),(R (R Z5037 u48 48) u112 112),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1858,Z5994,Z1858,Z1858⟩,⟨(R Z2678 u84 84),Z7191,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z283,Z3719,Z283,Z283⟩,⟨Z1318,(R (R (R Z5217 u22 22) u48 48) u112 112),Z1318,Z1318⟩,⟨Z2032,Z6380,Z2032,Z2032⟩,⟨(R u120 Z2887 120),Z7421,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z483,Z4074,Z483,Z483⟩,⟨Z1429,(R (R (R Z5410 u48 48) u84 84) u112 112),Z1429,Z1429⟩,⟨(R u107 Z2234 107),Z6708,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3076,(R Z7592 u92 92),Z3076,Z3076⟩⟩,⟨⟨(R u16 Z779 16),(R Z4793 u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1590,(R (R Z5638 u48 48) u112 112),Z1590,Z1590⟩,⟨(R u113 Z2506 113),Z6892,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3264,Z7778,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1135 88),(R (R Z5080 u78 78) u84 84),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1886,(R Z6064 u92 92),Z1886,Z1886⟩,⟨(R (R Z2756 u22 22) u56 56),Z7224,(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨Z328,Z3811,Z328,Z328⟩,⟨Z1342,(R Z5258 u93 93),Z1342,Z1342⟩,⟨(R u120 Z2078 120),Z6434,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2968,Z7455,Z2968,Z2968⟩⟩,⟨⟨(R u43 Z528 43),(R (R (R Z4349 u22 22) u48 48) u112 112),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1487,(R (R (R (R Z5459 u22 22) u48 48) u93 93) u112 112),Z1487,Z1487⟩,⟨(R u107 Z2272 107),Z6782,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u45 Z3115 45),Z7627,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4861,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1631 16),(R (R Z5700 u48 48) u112 112),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2524 49),(R Z6999 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3313 u112 112),Z7822,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z957,(R (R Z4938 u84 84) u87 87),Z957,Z957⟩,⟨Z1754,(R (R Z5781 u48 48) u112 112),Z1754,Z1754⟩,⟨Z2575,Z7079,Z2575,Z2575⟩⟩,⟨⟨(R Z190 u84 84),Z3620,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u120 (R u88 Z1247 88) 120),(R Z5128 u78 78),(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z1959,Z6168,Z1959,Z1959⟩,⟨Z2802,Z7270,Z2802,Z2802⟩⟩,⟨⟨(R u16 Z371 16),Z3864,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1386,(R (R (R (R Z5322 u22 22) u48 48) u84 84) u112 112),Z1386,Z1386⟩,⟨Z2178,(R Z6556 u92 92),Z2178,Z2178⟩,⟨Z2995,(R Z7512 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4656 u48 48) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1556,(R Z5529 u87 87),Z1556,Z1556⟩,⟨(R u109 Z2325 109),Z6833,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3197,Z7726,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,Z4988,Z999,Z999⟩,⟨(R u107 Z1815 107),(R (R Z5855 u48 48) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2628,Z7138,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z237 65),Z3683,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1306 u93 93),(R (R (R Z5173 u48 48) u78 78) u112 112),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z1994,Z6336,Z1994,Z1994⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7405,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3887,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1417,(R Z5374 u84 84),Z1417,Z1417⟩,⟨(R u43 Z2221 43),Z6620,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3045 107),Z7538,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z696,(R Z4759 u78 78),Z696,Z696⟩,⟨Z1578,(R Z5587 u93 93),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6857,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3238,(R Z7758 u92 92),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3525,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5050 u48 48) u112 112),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1867,Z6008,Z1867,Z1867⟩,⟨(R u49 Z2694 49),Z7196,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3737,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1322,(R Z5223 u87 87),Z1322,Z1322⟩,⟨Z2043,Z6392,Z2043,Z2043⟩,⟨(R u113 Z2924 113),Z7436,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z489,(R Z4143 u78 78),Z489,Z489⟩,⟨Z1433,(R (R Z5418 u22 22) u87 87),Z1433,Z1433⟩,⟨(R u107 Z2238 107),Z6730,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3080,Z7598,Z3080,Z3080⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4799 u22 22) u87 87),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1604,(R Z5653 u93 93),Z1604,Z1604⟩,⟨(R u113 Z2511 113),Z6937,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3277,Z7783,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z158,Z3582,Z158,Z158⟩,⟨Z1146,(R (R (R Z5088 u22 22) u78 78) u87 87),Z1146,Z1146⟩,⟨Z1890,Z6074,Z1890,Z1890⟩,⟨(R (R Z2760 u22 22) u56 56),Z7240,(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨Z344,Z3818,Z344,Z344⟩,⟨Z1352,(R Z5265 u93 93),Z1352,Z1352⟩,⟨(R u120 Z2087 120),Z6446,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2973,Z7459,Z2973,Z2973⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4402 u48 48) u87 87) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1492,(R Z5470 u22 22),Z1492,Z1492⟩,⟨(R u45 Z2300 45),Z6787,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3125 45),(R Z7689 u92 92),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z905 u22 22),Z4868,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u16 Z1644 16),(R Z5715 u93 93),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2528 49),Z7004,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3321,Z7836,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z962,(R Z4945 u84 84),Z962,Z962⟩,⟨Z1770,(R (R Z5808 u48 48) u112 112),Z1770,Z1770⟩,⟨(R u49 Z2590 49),Z7091,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z194,Z3639,Z194,Z194⟩,⟨Z1261,(R (R (R (R Z5143 u48 48) u78 78) u93 93) u112 112),Z1261,Z1261⟩,⟨Z1965,Z6206,Z1965,Z1965⟩,⟨(R Z2810 u56 56),Z7280,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z386,Z3874,Z386,Z386⟩,⟨Z1400,(R (R (R (R Z5335 u48 48) u84 84) u87 87) u112 112),Z1400,Z1400⟩,⟨Z2199,Z6574,Z2199,Z2199⟩,⟨Z2999,(R Z7523 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4700 u48 48) u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R Z5539 u87 87) u93 93),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨Z2329,(R Z6842 u92 92),Z2329,Z2329⟩,⟨Z3205,(R Z7735 u92 92),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1009,Z4999,Z1009,Z1009⟩,⟨(R u107 Z1828 107),(R (R Z5868 u48 48) u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2651 u56 56),Z7142,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z262,Z3694,Z262,Z262⟩,⟨Z1310,(R (R (R Z5185 u48 48) u78 78) u112 112),Z1310,Z1310⟩,⟨Z2009,Z6352,Z2009,Z2009⟩,⟨(R u120 Z2877 120),Z7412,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z455,(R Z3980 u78 78),Z455,Z455⟩,⟨Z1421,(R Z5380 u84 84),Z1421,Z1421⟩,⟨(R u43 Z2225 43),Z6638,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3063,Z7556,Z3063,Z3063⟩⟩,⟨⟨Z764,(R Z4766 u78 78),Z764,Z764⟩,⟨Z1582,(R Z5598 u93 93),Z1582,Z1582⟩,⟨(R u49 Z2490 49),Z6870,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3250,(R Z7765 u92 92),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3542,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5063 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1875,Z6020,Z1875,Z1875⟩,⟨(R u113 Z2718 113),Z7206,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3765,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1326,(R Z5232 u87 87),Z1326,Z1326⟩,⟨Z2048,(R Z6412 u92 92),Z2048,Z2048⟩,⟨(R u113 Z2937 113),(R Z7444 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4171 u48 48) u78 78) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1437,(R (R (R (R Z5426 u22 22) u48 48) u87 87) u112 112),Z1437,Z1437⟩,⟨Z2242,Z6747,Z2242,Z2242⟩,⟨Z3099,Z7602,Z3099,Z3099⟩⟩,⟨⟨(R u16 Z794 16),(R Z4817 u87 87),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5661 u93 93),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2515 113),Z6970,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3294,Z7787,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z162,Z3593,Z162,Z162⟩,⟨Z1162,(R (R (R (R Z5097 u22 22) u48 48) u78 78) u112 112),Z1162,Z1162⟩,⟨(R u109 Z1918 109),Z6116,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2768,(R Z7248 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R Z351 u87 87),Z3825,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1356 u92 92),(R (R Z5280 u48 48) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2097 u112 112),Z6504,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2979,Z7474,Z2979,Z2979⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4452 u48 48) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1523,(R Z5491 u22 22),Z1523,Z1523⟩,⟨(R u45 Z2312 45),Z6792,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3143 109),(R Z7695 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z926,(R (R Z4889 u48 48) u112 112),Z926,Z926⟩,⟨(R u88 Z1660 88),(R (R (R Z5745 u48 48) u93 93) u112 112),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u49 Z2532 49),Z7015,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3337,Z7842,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3372,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z932 u84 84),(R (R Z4906 u22 22) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5769 u48 48) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2553 113),Z7033,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z172,Z3601,Z172,Z172⟩,⟨Z1167,(R (R (R (R Z5110 u48 48) u78 78) u87 87) u112 112),Z1167,Z1167⟩,⟨(R u109 Z1936 109),Z6136,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u120 Z2775 120),(R Z7255 u92 92),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z357,Z3847,Z357,Z357⟩,⟨Z1361,(R (R Z5304 u48 48) u112 112),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6534 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2987,Z7481,Z2987,Z2987⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R Z4536 u48 48) u93 93) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1532,(R (R (R Z5502 u22 22) u48 48) u112 112),Z1532,Z1532⟩,⟨(R u109 Z2317 109),Z6802,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3173,Z7702,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z986 u84 84),(R (R Z4955 u22 22) u93 93),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1778,(R (R Z5830 u48 48) u112 112),Z1778,Z1778⟩,⟨(R u113 Z2605 113),Z7119,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3656,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1278,(R Z5154 u78 78),Z1278,Z1278⟩,⟨Z1986,Z6298,Z1986,Z1986⟩,⟨(R u120 Z2818 120),Z7291,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u88 Z398 88),Z3880,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R Z1409 u92 92),(R (R Z5352 u84 84) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2205,Z6595,Z2205,Z2205⟩,⟨(R u107 Z3031 107),Z7531,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4733 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1571 u78 78),(R Z5548 u87 87),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2338 45),Z6849,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3210,(R Z7740 u92 92),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1056,Z5018,Z1056,Z1056⟩,⟨Z1850,Z5978,Z1850,Z1850⟩,⟨(R u120 Z2665 120),Z7166,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z272 u22 22),Z3713,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1315,(R Z5207 u84 84),Z1315,Z1315⟩,⟨Z2022,Z6372,Z2022,Z2022⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7418,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z477,(R (R Z4032 u48 48) u112 112),Z477,Z477⟩,⟨Z1426,(R Z5402 u84 84),Z1426,Z1426⟩,⟨(R u107 Z2230 107),Z6680,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3073,Z7586,Z3073,Z3073⟩⟩,⟨⟨(R Z775 u80 80),(R Z4789 u84 84),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1587,Z5614,Z1587,Z1587⟩,⟨(R u49 Z2496 49),Z6879,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3261,Z7775,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1132 88),(R (R (R Z5077 u78 78) u84 84) u93 93),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1882,Z6050,Z1882,Z1882⟩,⟨Z2731,Z7221,Z2731,Z2731⟩⟩,⟨⟨Z310,Z3799,Z310,Z310⟩,⟨Z1339,Z5248,Z1339,Z1339⟩,⟨Z2062,Z6426,Z2062,Z2062⟩,⟨Z2961,(R Z7451 u92 92),Z2961,Z2961⟩⟩,⟨⟨(R Z511 u78 78),(R (R (R Z4294 u48 48) u84 84) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1472,(R (R (R Z5438 u22 22) u48 48) u112 112),Z1472,Z1472⟩,⟨(R u43 Z2252 43),Z6761,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3104 u92 92),Z7620,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4854 u48 48) u93 93) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1625,Z5685,Z1625,Z1625⟩,⟨(R u113 Z2521 113),(R Z6995 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3303,Z7793,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,(R (R (R Z4916 u48 48) u78 78) u112 112),Z941,Z941⟩,⟨Z1742,Z5776,Z1742,Z1742⟩,⟨(R u113 Z2557 113),Z7068,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z185,Z3615,Z185,Z185⟩,⟨(R u88 Z1241 88),(R Z5124 u78 78),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1953,Z6156,Z1953,Z1953⟩,⟨Z2780,Z7261,Z2780,Z2780⟩⟩,⟨⟨(R u16 Z364 16),Z3860,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1382,(R (R (R Z5313 u22 22) u84 84) u87 87),Z1382,Z1382⟩,⟨Z2175,(R Z6542 u92 92),Z2175,Z2175⟩,⟨Z2991,Z7487,Z2991,Z2991⟩⟩,⟨⟨Z593,(R (R Z4572 u48 48) u112 112),Z593,Z593⟩,⟨(R Z1541 u22 22),(R (R Z5521 u87 87) u93 93),(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨(R u109 Z2322 109),Z6817,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3183,Z7711,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3473,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z993,(R Z4970 u87 87),Z993,Z993⟩,⟨Z1782,(R (R Z5845 u48 48) u112 112),Z1782,Z1782⟩,⟨(R u113 Z2616 113),(R Z7134 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3675,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1302 u93 93),(R (R (R Z5167 u48 48) u78 78) u112 112),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z1991,Z6318,Z1991,Z1991⟩,⟨(R u120 Z2867 120),Z7402,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u1 Z420 1),Z3884,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1414,(R (R (R (R Z5368 u48 48) u84 84) u93 93) u112 112),Z1414,Z1414⟩,⟨(R u43 Z2216 43),Z6608,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3041 107),Z7535,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4752 u78 78) u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1575,(R (R (R Z5578 u48 48) u87 87) u112 112),Z1575,Z1575⟩,⟨(R u109 Z2363 109),Z6853,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3235,(R Z7753 u92 92),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1065 u22 22),(R (R Z5042 u48 48) u112 112),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1862,Z5996,Z1862,Z1862⟩,⟨Z2681,(R Z7192 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z286,Z3722,Z286,Z286⟩,⟨Z1319,(R Z5219 u22 22),Z1319,Z1319⟩,⟨Z2034,Z6384,Z2034,Z2034⟩,⟨Z2893,Z7422,Z2893,Z2893⟩⟩,⟨⟨Z484,Z4084,Z484,Z484⟩,⟨Z1430,(R (R (R Z5411 u48 48) u84 84) u112 112),Z1430,Z1430⟩,⟨(R u107 Z2235 107),Z6710,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3077,(R Z7595 u92 92),Z3077,Z3077⟩⟩,⟨⟨(R u16 Z780 16),(R (R (R Z4794 u48 48) u84 84) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1591,(R (R Z5644 u48 48) u112 112),Z1591,Z1591⟩,⟨(R u113 Z2507 113),Z6900,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3265,Z7779,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1136 88),(R (R (R (R Z5083 u48 48) u78 78) u84 84) u112 112),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1887,Z6066,Z1887,Z1887⟩,⟨(R (R Z2757 u22 22) u56 56),Z7226,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z331,Z3813,Z331,Z331⟩,⟨Z1343,(R Z5261 u93 93),Z1343,Z1343⟩,⟨(R u120 Z2081 120),Z6438,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2970,Z7456,Z2970,Z2970⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4350 u22 22) u48 48) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1488,(R (R Z5461 u22 22) u93 93),Z1488,Z1488⟩,⟨(R u107 Z2276 107),(R Z6783 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u45 Z3117 45),Z7629,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4863 u48 48) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1637 16),(R (R Z5701 u48 48) u112 112),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2525 49),(R Z7000 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3317,Z7826,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R Z4939 u84 84),Z958,Z958⟩,⟨Z1756,(R (R Z5782 u48 48) u112 112),Z1756,Z1756⟩,⟨(R u49 Z2576 49),Z7081,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3632,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 (R (R Z1248 u84 84) u87 87) 88),(R (R (R Z5133 u48 48) u78 78) u112 112),(R u88 (R (R Z1248 u84 84) u87 87) 88),(R u88 (R (R Z1248 u84 84) u87 87) 88)⟩,⟨Z1961,Z6182,Z1961,Z1961⟩,⟨Z2807,Z7275,Z2807,Z2807⟩⟩,⟨⟨Z380,Z3866,Z380,Z380⟩,⟨Z1397,(R (R (R Z5329 u84 84) u87 87) u93 93),Z1397,Z1397⟩,⟨Z2195,(R Z6560 u92 92),Z2195,Z2195⟩,⟨Z2996,Z7513,Z2996,Z2996⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4674 u48 48) u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1558,(R (R Z5532 u87 87) u93 93),Z1558,Z1558⟩,⟨(R u109 Z2326 109),Z6837,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3199,Z7732,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1003,(R Z4991 u93 93),Z1003,Z1003⟩,⟨(R u107 Z1818 107),(R (R Z5856 u48 48) u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2637,Z7139,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z239 65),Z3684,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,(R (R (R Z5178 u48 48) u78 78) u112 112),Z1307,Z1307⟩,⟨Z1995,Z6340,Z1995,Z1995⟩,⟨(R u120 Z2874 120),Z7406,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3889,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1418,(R Z5375 u84 84),Z1418,Z1418⟩,⟨(R u43 Z2222 43),Z6626,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3047,Z7545,Z3047,Z3047⟩⟩,⟨⟨Z724,(R Z4760 u78 78),Z724,Z724⟩,⟨Z1579,Z5588,Z1579,Z1579⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6862,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3239,(R Z7761 u92 92),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z87,Z3538,Z87,Z87⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z5059 u78 78) u87 87),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1870,Z6012,Z1870,Z1870⟩,⟨(R u113 Z2708 113),Z7200,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3739,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1323,(R (R Z5224 u87 87) u93 93),Z1323,Z1323⟩,⟨Z2044,Z6400,Z2044,Z2044⟩,⟨(R u113 Z2928 113),Z7438,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z499,(R Z4152 u78 78),Z499,Z499⟩,⟨Z1434,(R (R (R Z5420 u22 22) u87 87) u93 93),Z1434,Z1434⟩,⟨(R u107 Z2239 107),Z6739,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3089,Z7599,Z3089,Z3089⟩⟩,⟨⟨(R u16 Z788 16),(R (R (R Z4808 u22 22) u48 48) u112 112),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1605,(R Z5655 u93 93),Z1605,Z1605⟩,⟨(R u113 Z2512 113),Z6945,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3290 u48 48) u56 56),Z7784,(R (R Z3290 u48 48) u56 56),(R (R Z3290 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨Z159,Z3585,Z159,Z159⟩,⟨Z1159,(R (R Z5092 u22 22) u78 78),Z1159,Z1159⟩,⟨(R u45 Z1892 45),Z6086,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2762 120),Z7242,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z347 u87 87),Z3820,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1353,(R Z5267 u93 93),Z1353,Z1353⟩,⟨Z2088,Z6448,Z2088,Z2088⟩,⟨Z2975,Z7460,Z2975,Z2975⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4404 u48 48) u87 87) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1519,(R (R (R Z5476 u22 22) u48 48) u112 112),Z1519,Z1519⟩,⟨(R u45 Z2301 45),Z6788,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3134 109),(R Z7691 u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z4871 u48 48) u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1647 u24 24),(R Z5716 u93 93),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u49 Z2529 49),Z7005,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3322,Z7837,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3418,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,(R Z4946 u84 84),Z982,Z982⟩,⟨Z1771,(R (R Z5809 u48 48) u112 112),Z1771,Z1771⟩,⟨(R u49 Z2591 49),Z7092,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3641,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1266,(R (R Z5145 u78 78) u93 93),Z1266,Z1266⟩,⟨Z1967,Z6218,Z1967,Z1967⟩,⟨(R Z2811 u56 56),Z7281,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u88 Z389 88),Z3875,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1403,(R (R Z5339 u84 84) u87 87),Z1403,Z1403⟩,⟨Z2201,Z6586,Z2201,Z2201⟩,⟨(R u43 Z3005 43),(R Z7525 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z618,(R (R Z4702 u48 48) u112 112),Z618,Z618⟩,⟨(R Z1567 u93 93),(R (R Z5541 u87 87) u93 93),(R Z1567 u93 93),(R Z1567 u93 93)⟩,⟨(R u45 Z2334 45),(R Z6843 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3206,(R Z7736 u92 92),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1010 u24 24),(R (R (R Z5007 u48 48) u93 93) u112 112),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u107 Z1830 107),Z5903,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2653 u56 56),Z7144,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z268 u22 22),Z3707,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1311,(R (R (R Z5186 u48 48) u78 78) u112 112),Z1311,Z1311⟩,⟨Z2017,(R Z6361 u92 92),Z2017,Z2017⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z7413 u92 92),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z459,Z4012,Z459,Z459⟩,⟨Z1422,(R Z5381 u84 84),Z1422,Z1422⟩,⟨(R u107 Z2226 107),Z6646,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3065,Z7560,Z3065,Z3065⟩⟩,⟨⟨Z767,(R Z4767 u78 78),Z767,Z767⟩,⟨Z1583,(R (R (R Z5603 u48 48) u93 93) u112 112),Z1583,Z1583⟩,⟨(R u49 Z2491 49),Z6871,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3252,(R Z7766 u92 92),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3553,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1122 88),(R Z5066 u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1876,Z6028,Z1876,Z1876⟩,⟨(R u113 Z2719 113),Z7209,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3773,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1327,(R Z5234 u87 87),Z1327,Z1327⟩,⟨Z2049,Z6414,Z2049,Z2049⟩,⟨Z2942,(R Z7445 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4172 u48 48) u78 78) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1439,(R (R Z5429 u22 22) u87 87),Z1439,Z1439⟩,⟨(R u43 Z2244 43),Z6750,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3100 u92 92),Z7604,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R (R u16 Z802 16) u48 48),(R (R (R Z4821 u48 48) u87 87) u112 112),(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨(R (R Z1620 u87 87) u93 93),Z5664,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2516 113),(R Z6982 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u120 Z3295 120),Z7788,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨Z164,Z3595,Z164,Z164⟩,⟨Z1163,(R (R Z5103 u78 78) u87 87),Z1163,Z1163⟩,⟨(R u109 Z1924 109),Z6118,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2769,(R Z7249 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R Z352 u87 87),Z3830,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1357 u92 92),(R (R Z5293 u48 48) u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2102,Z6506,Z2102,Z2102⟩,⟨Z2983,Z7476,Z2983,Z2983⟩⟩,⟨⟨(R u107 Z556 107),Z4474,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1525,(R Z5492 u22 22),Z1525,Z1525⟩,⟨(R u109 Z2313 109),(R Z6796 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3145 109),(R Z7696 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z927,(R (R Z4895 u48 48) u112 112),Z927,Z927⟩,⟨(R u88 Z1666 88),(R (R (R Z5746 u48 48) u93 93) u112 112),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u113 Z2549 113),Z7021,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3351,Z7843,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z933 u84 84),(R Z4908 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5771,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2554 113),Z7036,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z176,Z3608,Z176,Z176⟩,⟨Z1168,(R (R Z5116 u78 78) u93 93),Z1168,Z1168⟩,⟨Z1943,Z6140,Z1943,Z1943⟩,⟨(R u120 Z2776 120),(R Z7256 u92 92),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u16 Z358 16),Z3854,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1362,(R (R Z5305 u48 48) u112 112),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6536 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2988,Z7482,Z2988,Z2988⟩⟩,⟨⟨Z579,(R (R Z4569 u48 48) u112 112),Z579,Z579⟩,⟨Z1535,(R Z5507 u22 22),Z1535,Z1535⟩,⟨(R u109 Z2319 109),Z6805,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3176,Z7703,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3460,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z988 u87 87),(R Z4956 u22 22),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1779,(R (R Z5831 u48 48) u112 112),Z1779,Z1779⟩,⟨(R u113 Z2612 113),Z7125,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3661,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1283,(R Z5155 u78 78),Z1283,Z1283⟩,⟨Z1987,Z6300,Z1987,Z1987⟩,⟨(R u120 Z2819 120),Z7292,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z401 u80 80),Z3881,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1410 u92 92),(R Z5353 u84 84),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2206,Z6597,Z2206,Z2206⟩,⟨(R u107 Z3033 107),Z7532,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4737 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1572,(R Z5549 u87 87),Z1572,Z1572⟩,⟨(R u45 Z2339 45),Z6850,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3211,(R Z7743 u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3510,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1057,(R (R Z5024 u48 48) u112 112),Z1057,Z1057⟩,⟨Z1853,Z5980,Z1853,Z1853⟩,⟨(R u120 Z2666 120),Z7167,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z273 u22 22),Z3715,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1316,(R (R Z5208 u22 22) u87 87),Z1316,Z1316⟩,⟨Z2026,Z6374,Z2026,Z2026⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7419,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z478,(R Z4058 u84 84),Z478,Z478⟩,⟨Z1427,(R Z5405 u84 84),Z1427,Z1427⟩,⟨(R u107 Z2232 107),Z6694,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3074,Z7587,Z3074,Z3074⟩⟩,⟨⟨Z776,(R Z4791 u84 84),Z776,Z776⟩,⟨Z1588,Z5615,Z1588,Z1588⟩,⟨(R u49 Z2499 49),Z6880,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3262,Z7776,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3569,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1133 88),(R (R Z5078 u78 78) u84 84),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1884,Z6058,Z1884,Z1884⟩,⟨Z2734,Z7222,Z2734,Z2734⟩⟩,⟨⟨Z320,Z3800,Z320,Z320⟩,⟨Z1340,(R (R Z5253 u48 48) u112 112),Z1340,Z1340⟩,⟨(R Z2072 u56 56),Z6430,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2962,(R Z7452 u92 92),Z2962,Z2962⟩⟩,⟨⟨Z512,(R (R (R Z4296 u48 48) u84 84) u112 112),Z512,Z512⟩,⟨Z1473,(R (R Z5443 u22 22) u93 93),Z1473,Z1473⟩,⟨(R u107 Z2270 107),Z6779,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3105,Z7622,Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4859,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1626,(R (R Z5693 u48 48) u112 112),Z1626,Z1626⟩,⟨Z2522,(R Z6996 u92 92),Z2522,Z2522⟩,⟨(R u120 Z3305 120),Z7795,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z953,(R Z4921 u84 84),Z953,Z953⟩,⟨Z1748,Z5777,Z1748,Z1748⟩,⟨(R u113 Z2558 113),Z7069,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3616,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R Z5125 u78 78),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1955,Z6160,Z1955,Z1955⟩,⟨Z2785,Z7263,Z2785,Z2785⟩⟩,⟨⟨Z366,Z3861,Z366,Z366⟩,⟨Z1383,(R (R (R Z5316 u22 22) u84 84) u93 93),Z1383,Z1383⟩,⟨Z2176,(R Z6552 u92 92),Z2176,Z2176⟩,⟨Z2993,Z7488,Z2993,Z2993⟩⟩,⟨⟨Z606,(R (R Z4604 u48 48) u112 112),Z606,Z606⟩,⟨Z1542,(R Z5522 u87 87),Z1542,Z1542⟩,⟨(R u109 Z2323 109),(R Z6829 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3185,Z7722,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z997,(R (R (R Z4974 u48 48) u87 87) u112 112),Z997,Z997⟩,⟨Z1784,(R (R Z5846 u48 48) u112 112),Z1784,Z1784⟩,⟨(R u113 Z2617 113),(R Z7136 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,(R Z5169 u78 78),Z1304,Z1304⟩,⟨Z1992,Z6320,Z1992,Z1992⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7403,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u1 Z423 1),Z3885,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1415,(R (R Z5372 u84 84) u93 93),Z1415,Z1415⟩,⟨(R u43 Z2217 43),Z6612,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3042 107),Z7536,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4754 u78 78) u87 87),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1576,(R (R (R Z5579 u48 48) u87 87) u112 112),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6854,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3236,(R Z7754 u92 92),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3521,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1067 u22 22),(R (R Z5048 u48 48) u112 112),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1863,Z6000,Z1863,Z1863⟩,⟨(R u49 Z2682 49),Z7193,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z289,Z3733,Z289,Z289⟩,⟨Z1320,(R Z5220 u22 22),Z1320,Z1320⟩,⟨Z2035,Z6386,Z2035,Z2035⟩,⟨(R u49 Z2902 49),(R Z7434 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z485,(R (R Z4102 u48 48) u112 112),Z485,Z485⟩,⟨Z1431,(R Z5415 u84 84),Z1431,Z1431⟩,⟨(R u107 Z2236 107),Z6722,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3078,(R Z7596 u92 92),Z3078,Z3078⟩⟩,⟨⟨(R u16 Z782 16),(R Z4797 u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1592,(R (R Z5645 u48 48) u112 112),Z1592,Z1592⟩,⟨(R u113 Z2508 113),(R Z6907 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3268,Z7781,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3577,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1137 88),(R (R Z5085 u78 78) u84 84),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1888,Z6070,Z1888,Z1888⟩,⟨(R (R Z2758 u22 22) u56 56),(R Z7238 u92 92),(R (R Z2758 u22 22) u56 56),(R (R Z2758 u22 22) u56 56)⟩⟩,⟨⟨Z335,Z3816,Z335,Z335⟩,⟨Z1350,(R Z5262 u93 93),Z1350,Z1350⟩,⟨Z2082,Z6440,Z2082,Z2082⟩,⟨Z2971,Z7457,Z2971,Z2971⟩⟩,⟨⟨(R u43 Z532 43),(R (R (R Z4351 u22 22) u48 48) u112 112),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1489,(R (R Z5463 u22 22) u93 93),Z1489,Z1489⟩,⟨(R u107 Z2277 107),Z6784,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3121 45),Z7631,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z883,Z4865,Z883,Z883⟩,⟨Z1638,Z5706,Z1638,Z1638⟩,⟨(R u49 Z2526 49),Z7002,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3318,Z7829,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3413,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z959,(R Z4940 u84 84),Z959,Z959⟩,⟨Z1768,Z5786,Z1768,Z1768⟩,⟨(R u49 Z2579 49),(R Z7085 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3633,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1254,(R Z5135 u78 78),Z1254,Z1254⟩,⟨Z1962,Z6198,Z1962,Z1962⟩,⟨(R Z2808 u56 56),Z7277,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u88 Z382 88),Z3868,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1398,(R (R Z5330 u84 84) u87 87),Z1398,Z1398⟩,⟨Z2196,(R Z6568 u92 92),Z2196,Z2196⟩,⟨Z2997,Z7514,Z2997,Z2997⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4676 u48 48) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1560,(R (R Z5535 u87 87) u93 93),Z1560,Z1560⟩,⟨(R u109 Z2327 109),(R Z6839 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3202,(R Z7733 u92 92),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,Z4992,Z1004,Z1004⟩,⟨(R u107 Z1819 107),(R (R Z5866 u48 48) u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2648,Z7140,Z2648,Z2648⟩⟩,⟨⟨Z244,Z3686,Z244,Z244⟩,⟨Z1308,(R Z5181 u78 78),Z1308,Z1308⟩,⟨Z1996,Z6348,Z1996,Z1996⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7408,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R u65 Z446 65),Z3891,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1419,(R (R (R Z5377 u48 48) u84 84) u112 112),Z1419,Z1419⟩,⟨(R u43 Z2223 43),Z6628,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3052,Z7552,Z3052,Z3052⟩⟩,⟨⟨(R u16 Z732 16),(R Z4761 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1580,(R (R Z5593 u48 48) u112 112),Z1580,Z1580⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6863,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3241,(R Z7762 u92 92),Z3241,Z3241⟩⟩⟩,⟨⟨⟨Z88,Z3539,Z88,Z88⟩,⟨(R Z1091 u87 87),(R Z5060 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1873,Z6014,Z1873,Z1873⟩,⟨(R u113 Z2712 113),Z7201,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z296,Z3756,Z296,Z296⟩,⟨Z1324,(R Z5225 u87 87),Z1324,Z1324⟩,⟨Z2046,Z6406,Z2046,Z2046⟩,⟨(R u113 Z2930 113),Z7442,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z500,(R (R (R Z4169 u48 48) u78 78) u112 112),Z500,Z500⟩,⟨Z1435,(R (R Z5423 u22 22) u87 87),Z1435,Z1435⟩,⟨(R u107 Z2240 107),Z6742,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3090,Z7600,Z3090,Z3090⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4815 u87 87) u93 93),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1608,(R (R (R Z5658 u48 48) u93 93) u112 112),Z1608,Z1608⟩,⟨(R u113 Z2513 113),Z6950,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3291,Z7785,Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z160,Z3589,Z160,Z160⟩,⟨Z1160,(R (R Z5094 u22 22) u78 78),Z1160,Z1160⟩,⟨(R u45 Z1905 45),Z6094,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u120 Z2763 120),Z7246,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z349 u87 87),Z3821,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1354 u92 92),(R (R Z5272 u48 48) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u120 Z2091 120),Z6498,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z2976,Z7467,Z2976,Z2976⟩⟩,⟨⟨(R u107 Z548 107),(R Z4426 u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1520,(R (R (R Z5483 u22 22) u48 48) u112 112),Z1520,Z1520⟩,⟨(R u45 Z2309 45),Z6790,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3137 109),(R Z7692 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z907,(R (R Z4878 u48 48) u112 112),Z907,Z907⟩,⟨(R u88 Z1653 88),(R (R (R Z5720 u48 48) u93 93) u112 112),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u49 Z2530 49),Z7006,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3325,Z7839,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3437,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R (R Z4947 u48 48) u84 84) u112 112),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1772,(R (R Z5810 u48 48) u112 112),Z1772,Z1772⟩,⟨(R u113 Z2602 113),Z7094,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3652,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1267,(R (R Z5146 u78 78) u93 93),Z1267,Z1267⟩,⟨Z1980,Z6226,Z1980,Z1980⟩,⟨(R Z2812 u56 56),Z7282,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u88 Z391 88),Z3876,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1404,(R Z5342 u84 84),Z1404,Z1404⟩,⟨Z2202,Z6588,Z2202,Z2202⟩,⟨(R u43 Z3009 43),(R Z7526 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4704 u48 48) u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5542 u87 87),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2335 45),(R Z6846 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3207,(R Z7737 u92 92),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1013,(R Z5009 u93 93),Z1013,Z1013⟩,⟨Z1833,Z5956,Z1833,Z1833⟩,⟨(R Z2654 u56 56),Z7150,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z269,Z3708,Z269,Z269⟩,⟨Z1312,(R (R Z5197 u84 84) u93 93),Z1312,Z1312⟩,⟨Z2018,(R Z6364 u92 92),Z2018,Z2018⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7414,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z471,(R (R Z4029 u48 48) u112 112),Z471,Z471⟩,⟨Z1423,(R (R (R Z5385 u48 48) u84 84) u112 112),Z1423,Z1423⟩,⟨(R u107 Z2227 107),Z6650,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3067,Z7563,Z3067,Z3067⟩⟩,⟨⟨(R Z772 u80 80),Z4774,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1584,(R Z5606 u93 93),Z1584,Z1584⟩,⟨(R u49 Z2492 49),Z6872,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3255,(R Z7768 u92 92),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3557,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1123 88),(R (R (R Z5068 u48 48) u78 78) u112 112),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1878,Z6032,Z1878,Z1878⟩,⟨(R u113 Z2720 113),Z7212,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z3793,Z300,Z300⟩,⟨Z1328,(R Z5236 u93 93),Z1328,Z1328⟩,⟨Z2050,Z6418,Z2050,Z2050⟩,⟨Z2946,(R Z7447 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z508 u78 78),Z4206,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1467,(R (R Z5430 u22 22) u87 87),Z1467,Z1467⟩,⟨(R u43 Z2245 43),Z6751,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3101 u92 92),Z7611,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4833 u48 48) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5667 u48 48) u112 112),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2517 113),Z6991,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3297,Z7790,Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z165,Z3596,Z165,Z165⟩,⟨Z1164,(R (R (R Z5104 u78 78) u87 87) u93 93),Z1164,Z1164⟩,⟨(R u109 Z1925 109),Z6120,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2771 120),(R Z7250 u92 92),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z353,Z3842,Z353,Z353⟩,⟨Z1358,(R (R Z5298 u48 48) u112 112),Z1358,Z1358⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6518,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2984,Z7477,Z2984,Z2984⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4494 u48 48) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1526,(R (R (R Z5494 u22 22) u48 48) u112 112),Z1526,Z1526⟩,⟨(R u109 Z2314 109),Z6797,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,Z7697,Z3158,Z3158⟩⟩,⟨⟨Z929,(R (R Z4896 u48 48) u112 112),Z929,Z929⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R Z5756 u48 48) u112 112),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2550 113),Z7026,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3352,Z7850,Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31051 ok31051)
