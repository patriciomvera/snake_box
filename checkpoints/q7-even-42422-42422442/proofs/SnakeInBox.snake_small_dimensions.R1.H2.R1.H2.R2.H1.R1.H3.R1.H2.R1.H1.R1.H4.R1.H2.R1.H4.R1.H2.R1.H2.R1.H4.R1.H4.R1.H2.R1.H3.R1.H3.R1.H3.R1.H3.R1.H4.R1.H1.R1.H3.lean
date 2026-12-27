import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s29262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 918844284810657808) (lf 1368103) (lf 1368103)) (node (lf 140200551866551) (lf 918844285750181918) (lf 140200551866551) (lf 140200551866551)) (node (lf 16040943819) (lf 9445399573259522048008) (lf 16040943819) (lf 16040943819))) (node (node (lf 110512261243017) (lf 107214866432028) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611234445) (lf 7822203197156533583896) (lf 11611234445) (lf 11611234445)) (node (lf 7181279307) (lf 6863008545114027376684) (lf 7181279307) (lf 7181279307)) (node (lf 139104664330421) (lf 9445588731040941719572) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1140973581) (lf 927848738507571264) (lf 1140973581) (lf 1140973581)) (node (lf 864788446778294416) (lf 837761893560287260) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 64327135043605) (lf 9298113871936450363438) (lf 64327135043605) (lf 64327135043605)) (lf 141304358953151)) (node (node (lf 12282224791) (lf 9297870661063897497616) (lf 12282224791) (lf 12282224791)) (node (lf 105565331456152) (lf 1135019264605519900) (lf 105565331456152) (lf 105565331456152)) (node (lf 17181638864) (lf 1135017069743407162) (lf 17181638864) (lf 17181638864)) (lf 3408183))) (node (node (node (lf 7158066364012550996100) (lf 878285499884830736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 783709901133414424) (lf 57727112241189) (lf 57727112241189)) (node (lf 17248559295) (lf 900814494748737576) (lf 17248559295) (lf 17248559295)) (node (lf 1135037413930401964) (lf 6493920523659648335884) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 13624500363) (lf 878304192522305566) (lf 13624500363) (lf 13624500363)) (node (lf 34637770711055) (lf 7600878297068635340824) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939107644646129676) (lf 9371810775139363586092) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114783975) (lf 9445795905419894161444) (lf 17114783975) (lf 17114783975))) (node (node (lf 114908697059469) (lf 1135020368882270286) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987412501) (lf 954857684640038940) (lf 64324987412501) (lf 64324987412501)) (node (lf 581655) (lf 7527136372163099492404) (lf 581655) (lf 581655)) (lf 8658067521)) (node (node (lf 12550660251) (lf 6715389541134645952528) (lf 12550660251) (lf 12550660251)) (node (lf 9224227823600260169882) (lf 9297915704756752678942) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 7822347334334842257472) (lf 1925315) (lf 1925315)) (lf 3293509))) (node (node (node (lf 13221798021) (lf 109964250185744) (lf 13221798021) (lf 13221798021)) (node (lf 97318121808009) (lf 6862900447727854010392) (lf 97318121808009) (lf 97318121808009)) (node (lf 117111747322053) (lf 7084387486198430908456) (lf 117111747322053) (lf 117111747322053)) (node (lf 1144045712428351662) (lf 8560081960708442816524) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 918813498284261508) (lf 1144021519011135528) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651750) (lf 9371810764144247308312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929432590) (lf 900818893197967406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523833459) (lf 8707664940288851722288) (lf 8523833459) (lf 8523833459))) (node (node (lf 7748434236364146507923) (lf 7084234350616960499728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443154597) (lf 918833285130780700) (lf 16443154597) (lf 16443154597)) (node (lf 5973385241) (lf 7084387493895012302902) (lf 5973385241) (lf 5973385241)) (lf 3490065)) (node (node (lf 855771350710796430) (lf 9297942718657935556624) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 138551351476396) (lf 7822203200455068467230) (lf 138551351476396) (lf 138551351476396)) (node (lf 16443613413) (lf 7822347340931912024140) (lf 16443613413) (lf 16443613413)) (lf 3359063))) (node (node (node (lf 22541666230281) (lf 864780748853870616) (lf 22541666230281) (lf 22541666230281)) (node (lf 8633913991695816810658) (lf 6715389545532692463640) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8486430125394151096454) (lf 9298113868637915480104) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13577380158383141290032) (lf 9002866869972572291086) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 96217938927759) (lf 1144021519950659638) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362477609) (lf 774706000279355420) (lf 4362477609) (lf 4362477609)) (node (lf 5436465169) (lf 7822257252446690033710) (lf 5436465169) (lf 5436465169)) (node (lf 14020102025498824900700) (lf 9445831940813982957616) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 954862087250813074) (lf 918813493921284112) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12282290327) (lf 954865381221548060) (lf 12282290327) (lf 12282290327)) (node (lf 2056403) (lf 7822338321638029361206) (lf 2056403) (lf 2056403)) (lf 3162407)) (node (node (lf 1368227) (lf 7822239221555506102288) (lf 1368227) (lf 1368227)) (node (lf 69823216705583) (lf 7600878300367170224158) (lf 69823216705583) (lf 69823216705583)) (node (lf 15503777959) (lf 950356289807319082) (lf 15503777959) (lf 15503777959)) (lf 3375473)))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 1144024266179592208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015642808479) (lf 1144024267119116318) (lf 105015642808479) (lf 105015642808479)) (node (lf 1941613) (lf 6494001586253917896712) (lf 1941613) (lf 1941613))) (node (node (lf 7379454317793297612932) (lf 13423108124) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304007577741) (lf 6862999526919656341528) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 9297978762848117375020) (lf 13758980235) (lf 13758980235)) (node (lf 1135041812513849524) (lf 9445804903823055896596) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 44531361898505) (lf 1135014321366990912) (lf 44531361898505) (lf 44531361898505)) (node (lf 102816619602099) (lf 927833887449874460) (lf 102816619602099) (lf 102816619602099)) (node (lf 1098997070630109380) (lf 900819993112264756) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1153061709118554302)) (node (node (lf 10330573011789929414664) (lf 6641584550441164013584) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11585104751532957909034) (lf 1144027563506122780) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17181638864) (lf 7822347331036307374138) (lf 17181638864) (lf 17181638864)) (lf 3359035))) (node (node (node (lf 2483200005) (lf 107212047613968) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 864774695634042904) (lf 26940786647049) (lf 26940786647049)) (node (lf 2105537) (lf 6715398561528040243240) (lf 2105537) (lf 2105537)) (node (lf 8523735119) (lf 9002677717688710758412) (lf 8523735119) (lf 8523735119))) (node (node (lf 42333143965709) (lf 109964250300446) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403519221931) (lf 7084387477402337886232) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912724033677) (lf 1135017068803883052) (lf 114912724033677) (lf 114912724033677)) (node (lf 8658002025) (lf 8707655927592038826022) (lf 8658002025) (lf 8658002025))) (node (node (lf 97316510998665) (lf 1135023667417153620) (lf 97316510998665) (lf 97316510998665)) (node (lf 1387172460461588500) (lf 837765192095219740) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1777863) (lf 9371810779537410097204) (lf 1777863) (lf 1777863)) (lf 17249067201)) (node (node (lf 1946378261) (lf 7527046280379342618640) (lf 1946378261) (lf 1946378261)) (node (lf 12550840493) (lf 900814494077648926) (lf 12550840493) (lf 12550840493)) (node (lf 8929278100447367282850) (lf 9371900858127027437632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457357))) (node (node (node (lf 2617368583) (lf 1134986279256350736) (lf 2617368583) (lf 2617368583)) (node (lf 11879653513) (lf 7600770210677578252312) (lf 11879653513) (lf 11879653513)) (node (lf 117111747289221) (lf 7527136365566029725736) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449976881) (lf 9445525676248111906828) (lf 7449976881) (lf 7449976881))) (node (node (lf 918828891648401540) (lf 109964250431534) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 1135017067461705752) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 9371756733043346669614) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255266875) (lf 9445588746434104508464) (lf 8255266875) (lf 8255266875))) (node (node (lf 46730922074117) (lf 7822104113566684741648) (lf 46730922074117) (lf 46730922074117)) (node (lf 16443154581) (lf 837769590141796380) (lf 16443154581) (lf 16443154581)) (node (lf 14564368537) (lf 9297996782744185028662) (lf 14564368537) (lf 14564368537)) (lf 3391773)) (node (node (lf 2080579601) (lf 7084360451406527102992) (lf 2080579601) (lf 2080579601)) (node (lf 35738356244511) (lf 6862999530218191224862) (lf 35738356244511) (lf 35738356244511)) (node (lf 16443547813) (lf 9371900865823608832078) (lf 16443547813) (lf 16443547813)) (lf 3359067))) (node (node (node (lf 9740061028098951421956) (lf 918841536568459288) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1417261) (lf 7527046284777389129752) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 6862972516317008347180) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577880243) (lf 9445831922122285285390) (lf 16577880243) (lf 16577880243))) (node (node (lf 113810124955787) (lf 109964250529850) (lf 113810124955787) (lf 113810124955787)) (node (lf 106114751783085) (lf 837756396002066460) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448465) (lf 7527136368864564609070) (lf 14027448465) (lf 14027448465)) (node (lf 17249050869) (lf 9445804926912800079934) (lf 17249050869) (lf 17249050869))) (node (node (lf 1237015) (lf 1143993478645252112) (lf 1237015) (lf 1237015)) (node (lf 12282405033) (lf 918839882200645660) (lf 12282405033) (lf 12282405033)) (node (lf 2056347) (lf 9298113876334496874550) (lf 2056347) (lf 2056347)) (lf 3195179)) (node (node (lf 29140078370853) (lf 900822189719633936) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216672799) (lf 7084387480700872769566) (lf 69823216672799) (lf 69823216672799)) (node (lf 860201) (lf 950373881993625642) (lf 860201) (lf 860201)) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 7822347307946563190800) (lf 100617059360903) (lf 100617059360903)) (node (lf 9371810785588751548590) (lf 9298086841542593069086) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7315497005) (lf 9002803816279254106120) (lf 7315497005) (lf 7315497005))) (node (node (lf 1006739467) (lf 112163272884252) (lf 1006739467) (lf 1006739467)) (node (lf 15906218125) (lf 7600869289869380583448) (lf 15906218125) (lf 15906218125)) (node (lf 44535388921925) (lf 7600896322462261133356) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023543) (lf 6494019616045590200356) (lf 2023543) (lf 2023543))) (node (node (lf 44531361882121) (lf 113263121031246) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213631667) (lf 783720896249823260) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098995421161226388) (lf 9371765743541136310324) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8658083965)) (node (node (lf 119307280490633) (lf 900812294114836496) (lf 119307280490633) (lf 119307280490633)) (node (lf 94905178124557991190806554) (lf 6346436652957855711262) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990885) (lf 918844288031883328) (lf 1990885) (lf 1990885)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 878294295977984016) (lf 10000343173) (lf 10000343173)) (node (lf 11342766245) (lf 954846689523630104) (lf 11342766245) (lf 11342766245)) (node (lf 614467) (lf 9297942731852075089960) (lf 614467) (lf 614467)) (node (lf 140203773485231) (lf 7010501415318493364236) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 81000834017446539126980612) (lf 1135014319085289502) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458762415) (lf 7822257240352062128152) (lf 131404458762415) (lf 131404458762415)) (node (lf 936861435992506508) (lf 9298077842039919706156) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1693418338862825560) (lf 8781695105466144456742) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 792713258540826760) (lf 684626310076760080) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12148170917) (lf 927837185984806940) (lf 12148170917) (lf 12148170917)) (node (lf 2023635) (lf 1135017069340753972) (lf 2023635) (lf 2023635)) (lf 3285391)) (node (node (lf 1302559) (lf 9371720687753653223440) (lf 1302559) (lf 1302559)) (node (lf 16980123829) (lf 9297933719155262193694) (lf 16980123829) (lf 16980123829)) (node (lf 7047258149) (lf 1135019269706186828) (lf 7047258149) (lf 7047258149)) (lf 3457359))) (node (node (node (lf 11208302727) (lf 1144003925214478352) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 6346436649659320827928) (lf 1400875) (lf 1400875)) (node (lf 8412670170696942895236) (lf 9371810772940340330536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726417) (lf 8707800028486463782924) (lf 7315726417) (lf 7315726417))) (node (node (lf 43432789811215) (lf 864790095440904244) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416622121) (lf 9371864807339775852568) (lf 35737416622121) (lf 35737416622121)) (node (lf 1071971074416656582) (lf 7527091332868290822190) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114816699) (lf 8707908134668730171440) (lf 17114816699) (lf 17114816699))) (node (node (lf 117108257235091) (lf 756683904920027152) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437260579116744491030) (lf 927841584031383580) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 761931) (lf 7600923349557583544374) (lf 761931) (lf 761931)) (lf 3359007)) (node (node (lf 4362313753) (lf 7822230214356251344912) (lf 4362313753) (lf 4362313753)) (node (lf 69823350956087) (lf 7600869293167915466782) (lf 69823350956087) (lf 69823350956087)) (node (lf 6912794663) (lf 950356287794053132) (lf 6912794663) (lf 6912794663)) (lf 3514795))) (node (node (node (lf 110512261111943) (lf 1144021517937393688) (lf 110512261111943) (lf 110512261111943)) (node (lf 24741897609229) (lf 9371720692151699734552) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769540) (lf 7600842279266732589100) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389566549) (lf 9002749779680795328532) (lf 8389566549) (lf 8389566549))) (node (node (lf 113811198697607) (lf 1144016570873266234) (lf 113811198697607) (lf 113811198697607)) (node (lf 106114751783057) (lf 927828389891653660) (lf 106114751783057) (lf 106114751783057)) (node (lf 941365585509941392) (lf 9371810776238875213870) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2089087) (lf 9445795929609149972560) (lf 2089087) (lf 2089087))) (node (node (lf 3691241495) (lf 6641539514444890226704) (lf 3691241495) (lf 3691241495)) (node (lf 12282306713) (lf 1144019866924613660) (lf 12282306713) (lf 12282306713)) (node (lf 6241820701) (lf 7527136375461634375738) (lf 6241820701) (lf 6241820701)) (lf 3457327)) (node (node (lf 88255274414894044026257412) (lf 9297996761853464100880) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200686117051) (lf 9297996769550045495326) (lf 140200686117051) (lf 140200686117051)) (node (lf 128108541313192) (lf 1098994318964588586) (lf 128108541313192) (lf 128108541313192)) (lf 3375481)))) (node (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 9372080975723843518480) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 70922862583857) (lf 6641602578033813061672) (lf 70922862583857) (lf 70922862583857)) (node (lf 139104127393965) (lf 9003074032256896827400) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624254603) (lf 138549404860444) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060967) (lf 6863008534118911098904) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947140) (lf 7527136367765052981292) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974903) (lf 8560081973902582349860) (lf 974903) (lf 974903))) (node (node (lf 5435957257) (lf 139651400097918) (lf 5435957257) (lf 5435957257)) (node (lf 8929061900174174208146) (lf 864785690750451740) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729111) (lf 7822257255745224917044) (lf 729111) (lf 729111)) (lf 8658083905)) (node (node (lf 3959660571) (lf 9297915697060171284496) (lf 3959660571) (lf 3959660571)) (node (lf 12550824091) (lf 7084306415907579953182) (lf 12550824091) (lf 12550824091)) (node (lf 1990887) (lf 1144024269400817728) (lf 1990887) (lf 1990887)) (lf 3473729))) (node (node (node (lf 11074117765) (lf 878304191582781456) (lf 11074117765) (lf 11074117765)) (node (lf 11342766217) (lf 6346391613663047041048) (lf 11342766217) (lf 11342766217)) (node (lf 1613893) (lf 6863008542915004121128) (lf 1613893) (lf 1613893)) (node (lf 1144045712696983758) (lf 8707628891700623392780) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 112709673787525) (lf 109964250382376) (lf 112709673787525) (lf 112709673787525)) (node (lf 131404458746023) (lf 7527136356769936703512) (lf 131404458746023) (lf 131404458746023)) (node (lf 1695823) (lf 9372080991117006307372) (lf 1695823) (lf 1695823)) (node (lf 8523849851) (lf 9445525692740786323498) (lf 8523849851) (lf 8523849851))) (node (node (lf 3422724115) (lf 6420151563962208682000) (lf 3422724115) (lf 3422724115)) (node (lf 1482917) (lf 819754091852234780) (lf 1482917) (lf 1482917)) (node (lf 2023575) (lf 9298086853637220974644) (lf 2023575) (lf 2023575)) (lf 3547567)) (node (node (lf 87421510402190) (lf 7084333429808762830864) (lf 87421510402190) (lf 87421510402190)) (node (lf 1135012671697354924) (lf 6862972508620426952734) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 15906709733) (lf 1144027568472571982) (lf 15906709733) (lf 15906709733)) (lf 3424597))) (node (node (node (lf 11208417415) (lf 878294296514854936) (lf 11208417415) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 7822176175558769311768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302181895) (lf 1144024267790204968) (lf 5302181895) (lf 5302181895)) (node (lf 13577380159482921549904) (lf 9445795892225754628108) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 96216999387275) (lf 109964250497078) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288719377) (lf 9298113859841822457880) (lf 3288719377) (lf 3288719377)) (node (lf 1071970524325265550) (lf 9371765740242601426990) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 114852675792889672658419804) (lf 8781713125362212110384) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 117110136316053) (lf 819734300642738192) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512784544503480342) (lf 864793387331960860) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 614427) (lf 918844287360794678) (lf 614427) (lf 614427)) (lf 3195173)) (node (node (lf 319523) (lf 7084369458605781860368) (lf 319523) (lf 319523)) (node (lf 34638576148527) (lf 6863008537417445982238) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638257831) (lf 950352989795991572) (lf 15638257831) (lf 15638257831)) (lf 3309923))) (node (node (node (lf 110512261111941) (lf 98960543219740) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926672416805) (lf 7084333434206809341976) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443769480) (lf 7084360466799689891884) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727329169461) (lf 8707655917696434176020) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7600842263877932630150) (lf 109964250579008) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 106114751733905) (lf 774711497837576220) (lf 106114751733905) (lf 106114751733905)) (node (lf 1990867) (lf 1144024268192858158) (lf 1990867) (lf 1990867)) (node (lf 115457138711701987074490430) (lf 9003083094431732973676) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10268893319) (lf 900806796556615696) (lf 10268893319) (lf 10268893319)) (node (lf 12953395353) (lf 138551887888412) (lf 12953395353) (lf 12953395353)) (node (lf 778319) (lf 9371810782835944980538) (lf 778319) (lf 778319)) (lf 3424565)) (node (node (lf 8412526040113757855906) (lf 7600923328666862616592) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140200686117039) (lf 7600923336363444011038) (lf 140200686117039) (lf 140200686117039)) (node (lf 16040960235) (lf 1099005866588143720) (lf 16040960235) (lf 16040960235)) (lf 3473785))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (node (lf 30239724216359) (lf 927851484065415184) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911243935) (lf 927851485004939294) (lf 105015911243935) (lf 105015911243935)) (node (lf 16040943787) (lf 6125057697579801018376) (lf 16040943787) (lf 16040943787))) (node (node (lf 6198790635083801870468) (lf 105564055535644) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686309) (lf 9297942723055982067736) (lf 11879686309) (lf 11879686309)) (node (lf 5167996939) (lf 7084369473998944649260) (lf 5167996939) (lf 5167996939)) (node (lf 134705544077493) (lf 8781587009179482718228) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 26939175854093) (lf 954868685058244672) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 864783491727163420) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 9371900848231422787630) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141304358887615)) (node (node (lf 12282159239) (lf 9371657637358869921808) (lf 12282159239) (lf 12282159239)) (node (lf 105565197238424) (lf 1144026463994478620) (lf 105565197238424) (lf 105565197238424)) (node (lf 1769680) (lf 1144024268998164538) (lf 1769680) (lf 1769680)) (lf 3424567))) (node (node (node (lf 872488965) (lf 79167186239504) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 810731499300290584) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575601) (lf 7822194198753371848744) (lf 12953575601) (lf 12953575601)) (node (lf 9298226494919463764140) (lf 8559955859918876213260) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7453250302387237781643) (lf 864777994168983582) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 7822239225953552613400) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 918844286689706028) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114783927) (lf 9445831934216913190948) (lf 17114783927) (lf 17114783927))) (node (node (lf 97316511015049) (lf 1144027568137027662) (lf 97316511015049) (lf 97316511015049)) (node (lf 64324987297813) (lf 1135001672419213340) (lf 64324987297813) (lf 64324987297813)) (node (lf 974871) (lf 7600923348458071916596) (lf 974871) (lf 974871)) (lf 1056833)) (node (node (lf 12550627475) (lf 6862963493724590800912) (lf 12550627475) (lf 12550627475)) (node (lf 12953542837) (lf 9371702681051725103134) (lf 12953542837) (lf 12953542837)) (node (lf 1925283) (lf 9298086860234290741312) (lf 1925283) (lf 1925283)) (lf 3342661))) (node (node (node (lf 7231862348606289805445) (lf 918841536031588368) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11342749833) (lf 7084261376612771282968) (lf 11342749833) (lf 11342749833)) (node (lf 125908377215173) (lf 900822191330246696) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449976937) (lf 8707655913298387664908) (lf 7449976937) (lf 7449976937))) (node (node (lf 7527046280383705464964) (lf 927848737165393964) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781442908838841073806) (lf 918844285347528728) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967755) (lf 7527082325669036064814) (lf 131405666967755) (lf 131405666967755)) (node (lf 8523833451) (lf 9002812845468741419056) (lf 8523833451) (lf 8523833451))) (node (node (lf 1220629) (lf 900803498021683216) (lf 1220629) (lf 1220629)) (node (lf 16443154581) (lf 954862082686615580) (lf 16443154581) (lf 16443154581)) (node (lf 729113) (lf 7527109351664846848054) (lf 729113) (lf 729113)) (lf 3490073)) (node (node (lf 2080612377) (lf 9371729694952907980816) (lf 2080612377) (lf 2080612377)) (node (lf 1564735) (lf 9297942726354516951070) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 9298113888429124780108) (lf 15906676933) (lf 15906676933)) (lf 3408215))) (node (node (node (lf 79790579942186610048679940) (lf 878307490654584856) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8633859947400709554314) (lf 6862963498122637312024) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614661) (lf 9371900844932887904296) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852679219) (lf 8781695092272004923406) (lf 7852679219) (lf 7852679219))) (node (node (lf 113810124972175) (lf 864793393975787578) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288670225) (lf 783713199668314140) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 9297996778346138517550) (lf 5436448785) (lf 5436448785)) (node (lf 17249050875) (lf 8781505960878864318514) (lf 17249050875) (lf 17249050875))) (node (node (lf 7822230218758660702340) (lf 927820693310242832) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16577388711) (lf 1135009369000722460) (lf 16577388711) (lf 16577388711)) (node (lf 1728667) (lf 9298077847537477845046) (lf 1728667) (lf 1728667)) (lf 3211559)) (node (node (lf 1400995) (lf 9297978747454954586128) (lf 1400995) (lf 1400995)) (node (lf 69823216705567) (lf 7822239229252087496734) (lf 69823216705567) (lf 69823216705567)) (node (lf 1908841) (lf 950357389318963242) (lf 1908841) (lf 1908841)) (lf 3408241)))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 7822338300747308433424) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551833775) (lf 7822338308443889827870) (lf 140200551833775) (lf 140200551833775)) (node (lf 7315742797) (lf 8560036922513145774088) (lf 7315742797) (lf 7315742797))) (node (node (lf 7379454317793767399558) (lf 13422321692) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11611185293) (lf 7084360455804573614104) (lf 11611185293) (lf 11611185293)) (node (lf 13893197963) (lf 7084387488397454164012) (lf 13893197963) (lf 13893197963)) (node (lf 1103514964915290292) (lf 9445831925420820168724) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3288473615) (lf 1144019869408149568) (lf 3288473615) (lf 3288473615)) (node (lf 133602945179827) (lf 954855485616750620) (lf 133602945179827) (lf 133602945179827)) (node (lf 972894631594852500) (lf 7527091336166825705524) (lf 972894631594852500) (lf 972894631594852500)) (lf 1153061708850118846)) (node (node (lf 84122774184073) (lf 6715371526736136437776) (lf 84122774184073) (lf 84122774184073)) (node (lf 11585104751532957909018) (lf 1135023662652096540) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 106994141370981130044981282) (lf 9298113878533520130106) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391803))) (node (node (node (lf 4630683653) (lf 734173610343907344) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 109961363554328) (lf 57727649128485) (lf 57727649128485)) (node (lf 17248559281) (lf 7084333443002902364200) (lf 17248559281) (lf 17248559281)) (node (lf 8523735087) (lf 9445399575458545303564) (lf 8523735087) (lf 8523735087))) (node (node (lf 42334217707533) (lf 918841536971112478) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015240155303) (lf 900822190256504856) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323533) (lf 1144024268058640428) (lf 130306155323533) (lf 130306155323533)) (node (lf 13872528069060857757784) (lf 9002812839971183280166) (lf 13872528069060857757784) (lf 13872528069060857757784))) (node (node (lf 114908697043081) (lf 1144030866671910996) (lf 114908697043081) (lf 114908697043081)) (node (lf 1482931) (lf 864786790262095900) (lf 1482931) (lf 1482931)) (node (lf 2023641) (lf 918844287226576948) (lf 2023641) (lf 2023641)) (lf 17249050817)) (node (node (lf 1946378253) (lf 7600833256674315042832) (lf 1946378253) (lf 1946378253)) (node (lf 16980074677) (lf 7527046288075924013086) (lf 16980074677) (lf 16980074677)) (node (lf 1876069) (lf 9372081002112122585152) (lf 1876069) (lf 1876069)) (lf 3490125))) (node (node (node (lf 4765048839) (lf 1134996725959720976) (lf 4765048839) (lf 4765048839)) (node (lf 15637815465) (lf 7822131139562495524888) (lf 15637815465) (lf 15637815465)) (node (lf 8412670172896167502018) (lf 7600923341861002149928) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8657952873) (lf 8707664920497642422284) (lf 8657952873) (lf 8657952873))) (node (node (lf 1171471) (lf 918829992434565166) (lf 1171471) (lf 1171471)) (node (lf 26941189365801) (lf 1144024266716463128) (lf 26941189365801) (lf 26941189365801)) (node (lf 131405666967695) (lf 6863008546213539004462) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114833147) (lf 8781532981377116962864) (lf 17114833147) (lf 17114833147))) (node (node (lf 46732801155093) (lf 9297843639466133225488) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 864791188308672540) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777865) (lf 9371783759039157452854) (lf 1777865) (lf 1777865)) (lf 3440925)) (node (node (lf 4362330137) (lf 900818891184701456) (lf 4362330137) (lf 4362330137)) (node (lf 69823350956091) (lf 7084360459103108497438) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369543845) (lf 9372081013107238862932) (lf 15369543845) (lf 15369543845)) (lf 3391835))) (node (node (node (lf 84122371432583) (lf 927848735823216664) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055131685) (lf 7600833261072361553944) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 7084333445201925619756) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224480056519836713138) (lf 6272631656766815633428) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 113811198697611) (lf 927848738104918074) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318524526737) (lf 864777994168942620) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027432137) (lf 7600923345159537033262) (lf 14027432137) (lf 14027432137)) (node (lf 17249050861) (lf 9445831948510564352062) (lf 17249050861) (lf 17249050861))) (node (node (lf 2080579607) (lf 6198817656675055681552) (lf 2080579607) (lf 2080579607)) (node (lf 12282405017) (lf 927847081589604380) (lf 12282405017) (lf 12282405017)) (node (lf 137453047988378) (lf 9371900852629469298742) (lf 137453047988378) (lf 137453047988378)) (lf 3326251)) (node (node (lf 88253503491431971867082756) (lf 7527109330774125920272) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216607263) (lf 900822190659158046) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108541542600) (lf 1044951123436044330) (lf 128108541542600) (lf 128108541542600)) (lf 3506545)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 9371873810140984098832) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9371806279240076607646) (lf 9298113863140357341214) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 68726792233005) (lf 8707664918298619166728) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5033517067) (lf 113262784528412) (lf 5033517067) (lf 5033517067)) (node (lf 8707655931444491223180) (lf 7822230218754297856024) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551710789) (lf 9297996777246626889772) (lf 59928551710789) (lf 59928551710789)) (node (lf 974963) (lf 7010528450110397169700) (lf 974963) (lf 974963))) (node (node (lf 3288473613) (lf 116561655914580) (lf 3288473613) (lf 3288473613)) (node (lf 6863008549520194945170) (lf 810742494416699420) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 729171) (lf 7084387492795500675124) (lf 729171) (lf 729171)) (lf 8658083965)) (node (node (lf 972861642219094152) (lf 7527028265980833103888) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819325107) (lf 6420223629252828135454) (lf 12819325107) (lf 12819325107)) (node (lf 1876163) (lf 927851487286640704) (lf 1876163) (lf 1876163)) (lf 3375425))) (node (node (node (lf 11074084997) (lf 810737552788455440) (lf 11074084997) (lf 11074084997)) (node (lf 11879653543) (lf 1134990677302804504) (lf 11879653543) (lf 11879653543)) (node (lf 1614019) (lf 900818892795314216) (lf 1614019) (lf 1614019)) (node (lf 131407411798191) (lf 8707601870102859120652) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 95117487743115) (lf 1144021518340046878) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403519221903) (lf 9297996766251510611992) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062963875027697804) (lf 9371864818334892130348) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1693423836555182168) (lf 9445831935316424818726) (lf 1693423836555182168) (lf 1693423836555182168))) (node (node (lf 936828446616682632) (lf 5829855753602429288464) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12148170901) (lf 954858784151683100) (lf 12148170901) (lf 12148170901)) (node (lf 1728663) (lf 1144024268595511348) (lf 1728663) (lf 1728663)) (lf 3293443)) (node (node (lf 4228112399) (lf 6641611572038928285712) (lf 4228112399) (lf 4228112399)) (node (lf 16980123821) (lf 9371720695450234617886) (lf 16980123821) (lf 16980123821)) (node (lf 7852564549) (lf 1144026468960944204) (lf 7852564549) (lf 7852564549)) (lf 3490127))) (node (node (node (lf 13355786375) (lf 1144021517400522768) (lf 13355786375) (lf 13355786375)) (node (lf 32438747504683) (lf 6641584554839210524696) (lf 32438747504683) (lf 32438747504683)) (node (lf 8412670172895966150788) (lf 918844286421270568) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726385) (lf 9445669791436188024844) (lf 7315726385) (lf 7315726385))) (node (node (lf 43433863553039) (lf 927848737702264884) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288719401) (lf 7822347312344609701912) (lf 3288719401) (lf 3288719401)) (node (lf 936862535504150670) (lf 7600878309163263246382) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16846315707) (lf 8781695110963702595632) (lf 16846315707) (lf 16846315707))) (node (node (lf 117110136283283) (lf 774698303697944592) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544503578662) (lf 954863182198259740) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1007709) (lf 7822284278442500816950) (lf 1007709) (lf 1007709)) (lf 3473695)) (node (node (lf 4362313745) (lf 9297969740255699828752) (lf 4362313745) (lf 4362313745)) (node (lf 35738356146207) (lf 7822230222052832739358) (lf 35738356146207) (lf 35738356146207)) (node (lf 16040927463) (lf 1062965519932293132) (lf 16040927463) (lf 16040927463)) (lf 3162467))) (node (node (node (lf 84122371432581) (lf 107212987154460) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403964965) (lf 6641611576436974796824) (lf 59926403964965) (lf 59926403964965)) (node (lf 7969930299079227113608) (lf 7822203208151649861676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8389566517) (lf 9445471637450629873684) (lf 8389566517) (lf 8389566517))) (node (node (lf 113811198828687) (lf 1144021520219095098) (lf 113811198828687) (lf 113811198828687)) (node (lf 106114751766697) (lf 954849988058529820) (lf 106114751766697) (lf 106114751766697)) (node (lf 696403) (lf 918844286823923758) (lf 696403) (lf 696403)) (node (lf 115457138711704186634747998) (lf 9003074085033454960744) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 3691175943) (lf 6715326490739862650896) (lf 3691175943) (lf 3691175943)) (node (lf 12953493673) (lf 112163608428572) (lf 12953493673) (lf 12953493673)) (node (lf 8389369933) (lf 7600923351756606799930) (lf 8389369933) (lf 8389369933)) (lf 3162419)) (node (node (lf 99517413531813) (lf 9371783738148436525072) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691372703) (lf 9371783745845017919518) (lf 106115691372703) (lf 106115691372703)) (node (lf 128108407095464) (lf 1153037514493132842) (lf 128108407095464) (lf 128108407095464)) (lf 3408249)))) (node (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 711652306021744664) (lf 1384489) (lf 1384489)) (node (lf 1441222253865320496) (lf 6715389554328785485864) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 1135037413930598604) (lf 9445831918823750402056) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11476787339) (lf 138551552344092) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 7084369463003828371480) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 7600923344060025405484) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523800631) (lf 8707655926492527198244) (lf 8523800631) (lf 8523800631))) (node (node (lf 44533509398537) (lf 954875282128011340) (lf 44533509398537) (lf 44533509398537)) (node (lf 1482805) (lf 109962705862684) (lf 1482805) (lf 1482805)) (node (lf 680007) (lf 9297996781644673400884) (lf 680007) (lf 680007)) (lf 8658083905)) (node (node (lf 3959676955) (lf 9371702673355143708688) (lf 3959676955) (lf 3959676955)) (node (lf 12550758555) (lf 900812295054360606) (lf 12550758555) (lf 12550758555)) (node (lf 1892547) (lf 7822338327135587500096) (lf 1892547) (lf 1892547)) (lf 3522881))) (node (node (node (lf 13221601413) (lf 864780748316999696) (lf 13221601413) (lf 13221601413)) (node (lf 15637749927) (lf 6420178589958019465240) (lf 15637749927) (lf 15637749927)) (node (lf 55531042086981) (lf 7084369471799921393704) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144045712696983726) (lf 8781415867995595816972) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112711552868493) (lf 927848736896958504) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384938639) (lf 7600923333064909127704) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465414) (lf 6715425586424339398702) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389615731) (lf 8707718980185845383210) (lf 8389615731) (lf 8389615731))) (node (node (lf 10134659219) (lf 6641512492847125954576) (lf 10134659219) (lf 10134659219)) (node (lf 1482901) (lf 837768490630152220) (lf 1482901) (lf 1482901)) (node (lf 1108004269683425430) (lf 9298113875234985246772) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3293449)) (node (node (lf 104464276209814) (lf 900815592649768976) (lf 104464276209814) (lf 104464276209814)) (node (lf 138551351525556) (lf 7084333437505344225310) (lf 138551351525556) (lf 138551351525556)) (node (lf 16443580645) (lf 1135023667752697940) (lf 16443580645) (lf 16443580645)) (lf 3473749))) (node (node (node (lf 13356032135) (lf 810737553325326360) (lf 13356032135) (lf 13356032135)) (node (lf 102816082665643) (lf 9371702677753190219800) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893181639) (lf 7822338313941447966760) (lf 13893181639) (lf 13893181639)) (node (lf 13577380159482921549872) (lf 9445831921022773657612) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 113809185431691) (lf 927848737836482614) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288703017) (lf 9371900836136794882072) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 7084387489496965791790) (lf 1712209) (lf 1712209)) (node (lf 14020102025499227619436) (lf 9003074054247129382960) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 117110136283269) (lf 837748699420655632) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819292339) (lf 109963645501468) (lf 12819292339) (lf 12819292339)) (node (lf 1007643) (lf 927851486615552054) (lf 1007643) (lf 1007643)) (lf 3260709)) (node (node (lf 352291) (lf 900819990696345616) (lf 352291) (lf 352291)) (node (lf 34638576148511) (lf 7084369466302363254814) (lf 34638576148511) (lf 34638576148511)) (node (lf 16040911047) (lf 950352990869733412) (lf 16040911047) (lf 16040911047)) (lf 3342691))) (node (node (node (lf 92919001391241) (lf 100066497314844) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926672416781) (lf 900815593186639896) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443753096) (lf 900818893063749676) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 112434676543674628493180980) (lf 9002803822876323872788) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7600842271574581174410) (lf 918839888039215168) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 864788446912544936) (lf 783718697226534940) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1728659) (lf 7822338317239982850094) (lf 1728659) (lf 1728659)) (node (lf 115457101795695841518534718) (lf 9445831973799331790956) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12282175639) (lf 7526983229984559317008) (lf 12282175639) (lf 12282175639)) (node (lf 105565331554472) (lf 139651399532572) (lf 105565331554472) (lf 105565331554472)) (node (lf 1040479) (lf 918844287629230138) (lf 1040479) (lf 1040479)) (lf 3506485)) (node (node (lf 8412490009117514285188) (lf 7822284257551779889168) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200686117023) (lf 7822284265248361283614) (lf 140200686117023) (lf 140200686117023)) (node (lf 16846266603) (lf 1153052355081388115) (lf 16846266603) (lf 16846266603)) (lf 3506553))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 954873081829687312) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200551866543) (lf 954873082769211422) (lf 140200551866543) (lf 140200551866543)) (node (lf 15772246187) (lf 6493992579054663139336) (lf 15772246187) (lf 15772246187))) (node (node (lf 7379382255801213173892) (lf 107215269134364) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686285) (lf 9371729699350954491928) (lf 11879686285) (lf 11879686285)) (node (lf 13893214411) (lf 900819992575393836) (lf 13893214411) (lf 13893214411)) (node (lf 1135041812513980628) (lf 9003056024455457079316) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1140973577) (lf 954870336271843392) (lf 1140973577) (lf 1140973577)) (node (lf 32439284441139) (lf 109962437394460) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762089264516544363790356) (lf 9372080992216517935150) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1153061709118619886)) (node (node (lf 1253401) (lf 6346436645261274316816) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 954876376337989660) (lf 1531963) (lf 1531963)) (node (lf 2097368) (lf 7822338323837052616762) (lf 2097368) (lf 2097368)) (lf 3506487))) (node (node (node (lf 2483101701) (lf 89619861569552) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 819738698689249304) (lf 57727649128487) (lf 57727649128487)) (node (lf 17248559295) (lf 9297933724652820332584) (lf 17248559295) (lf 17248559295)) (node (lf 1135037413527748780) (lf 8707529812508821061644) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1155085) (lf 864777994370547742) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 9297978751853001097240) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724082885) (lf 927851485944463404) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781943) (lf 7010555472807673069606) (lf 16577781943) (lf 16577781943))) (node (node (lf 114908697059465) (lf 1135023662652096547) (lf 114908697059465) (lf 114908697059465)) (node (lf 1387137825643986964) (lf 1144008871808172060) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038938879508502) (lf 7822284277342989189172) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17249067261)) (node (node (lf 12550627467) (lf 7084324422609508073488) (lf 12550627467) (lf 12550627467)) (node (lf 12953542829) (lf 6420241643651337650206) (lf 12953542829) (lf 12953542829)) (node (lf 1990851) (lf 9371873836529263165504) (lf 1990851) (lf 1990851)) (lf 3375437))) (node (node (node (lf 1006706695) (lf 927848735286345744) (lf 1006706695) (lf 1006706695)) (node (lf 15637749925) (lf 900806797093486616) (lf 15637749925) (lf 15637749925)) (node (lf 117111478853765) (lf 7822257249148155150376) (lf 117111478853765) (lf 117111478853765)) (node (lf 8657952877) (lf 8781442889593360089100) (lf 8657952877) (lf 8657952877))) (node (node (lf 918828891648401546) (lf 837765199141748782) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8781505959783715651726) (lf 927851484602286104) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858300559) (lf 7600869301964008489006) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523833403) (lf 8707718983484380266544) (lf 8523833403) (lf 8523833403))) (node (node (lf 29139004497941) (lf 7526956208386795044880) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148056213) (lf 1135006070465789980) (lf 12148056213) (lf 12148056213)) (node (lf 1777877) (lf 7600896327959819272246) (lf 1777877) (lf 1777877)) (lf 3522841)) (node (node (lf 2080612369) (lf 6715425569931664982032) (lf 2080612369) (lf 2080612369)) (node (lf 35738356244535) (lf 9371729702649489375262) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906676901) (lf 9371900864724097204300) (lf 15906676901) (lf 15906676901)) (lf 3424599))) (node (node (node (lf 9740061023700435124228) (lf 109964250251288) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633913990596238000266) (lf 7084324427007554584600) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 110514274869385) (lf 9372080988917983051816) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577896691) (lf 9003056021156922195982) (lf 16577896691) (lf 16577896691))) (node (node (lf 113811198713999) (lf 878307492936286266) (lf 113811198713999) (lf 113811198713999)) (node (lf 4362477585) (lf 810734797835190300) (lf 4362477585) (lf 4362477585)) (node (lf 14027448525) (lf 9371783754641110941742) (lf 14027448525) (lf 14027448525)) (node (lf 16980599021) (lf 9002947961154144174142) (lf 16980599021) (lf 16980599021))) (node (node (lf 954862087049461892) (lf 954842291477118992) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 1144016568389681180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 9371864823832450269238) (lf 2056395) (lf 2056395)) (lf 3227943)) (node (node (lf 1466531) (lf 9371765723749927010320) (lf 1466531) (lf 1466531)) (node (lf 34638307647519) (lf 9297978755151535980574) (lf 34638307647519) (lf 34638307647519)) (node (lf 860263) (lf 950363986388828202) (lf 860263) (lf 860263)) (lf 3441009)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 96218610196615) (lf 9298077826646756917264) (lf 96218610196615) (lf 96218610196615)) (node (lf 140200551833759) (lf 9298077834343338311710) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389501005) (lf 7010555456314998652936) (lf 8389501005) (lf 8389501005))) (node (node (lf 7379454317793767399556) (lf 13423370268) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15906218149) (lf 900818891721572376) (lf 15906218149) (lf 15906218149)) (node (lf 8634004080183119200394) (lf 900822191598682156) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9298262528114529304756) (lf 6494001601647080685604) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1140957193) (lf 1144021520621748288) (lf 1140957193) (lf 1140957193)) (node (lf 102816485367955) (lf 1134999473395925020) (lf 102816485367955) (lf 102816485367955)) (node (lf 1098997070630109332) (lf 7600878312461798129716) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1148555360443678910)) (node (node (lf 10268893333) (lf 6862945479326081286160) (lf 10268893333) (lf 10268893333)) (node (lf 11585104751532957843482) (lf 1144030862041055260) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892581) (lf 9371900854828492554298) (lf 1892581) (lf 1892581)) (lf 3440955))) (node (node (node (lf 4630814725) (lf 878288798419763216) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 918817891967795224) (lf 57727112224777) (lf 57727112224777)) (node (lf 17248559281) (lf 900815594260381736) (lf 17248559281) (lf 17248559281)) (node (lf 7449731119) (lf 6272631652368769122316) (lf 7449731119) (lf 7449731119))) (node (node (lf 42334217805837) (lf 927848736225869854) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 7527109335172172431384) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 7600977387255553949740) (lf 130305886822541) (lf 130305886822541)) (node (lf 1693423836555280488) (lf 8781505954281794551846) (lf 1693423836555280488) (lf 1693423836555280488))) (node (node (lf 114910844559501) (lf 1144052854756982908) (lf 114910844559501) (lf 114910844559501)) (node (lf 12148170901) (lf 109962840096796) (lf 12148170901) (lf 12148170901)) (node (lf 1777815) (lf 927851486481334324) (lf 1777815) (lf 1777815)) (lf 141304291885248)) (node (node (lf 1946329101) (lf 7822194185559232315408) (lf 1946329101) (lf 1946329101)) (node (lf 16980074669) (lf 7600833264370896437278) (lf 16980074669) (lf 16980074669)) (node (lf 7852597349) (lf 927853686846767180) (lf 7852597349) (lf 7852597349)) (lf 3359055))) (node (node (node (lf 9597689991) (lf 1134986279256612880) (lf 9597689991) (lf 9597689991)) (node (lf 15637749897) (lf 9297870665461944008728) (lf 15637749897) (lf 15637749897)) (node (lf 7822338331541218279556) (lf 7822284270745919422504) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944113) (lf 8707718963693170966540) (lf 7449944113) (lf 7449944113))) (node (node (lf 43431850270731) (lf 927848737299611694) (lf 43431850270731) (lf 43431850270731)) (node (lf 35737416622125) (lf 7822338305145354944536) (lf 35737416622125) (lf 35737416622125)) (node (lf 131405532717199) (lf 7084369475098456277038) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980598971) (lf 9445615768031868780592) (lf 16980598971) (lf 16980598971))) (node (node (lf 46732801187861) (lf 9371630615761105649680) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 109963377033244) (lf 1499191) (lf 1499191)) (node (lf 1777817) (lf 900825490804703286) (lf 1777817) (lf 1777817)) (lf 3473693)) (node (node (lf 4362330129) (lf 7527082309176361648144) (lf 4362330129) (lf 4362330129)) (node (lf 35738356211759) (lf 900818892124225566) (lf 35738356211759) (lf 35738356211759)) (node (lf 7047274535) (lf 950352988990685192) (lf 7047274535) (lf 7047274535)) (lf 3490139))) (node (node (node (lf 92919001325703) (lf 954870333587488792) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055131661) (lf 7822194189957278826520) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595131529) (lf 900815594528817196) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007157) (lf 6493992585651732906004) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911367) (lf 954870335869190202) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783081) (lf 109961766223900) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027432081) (lf 7822284274044454305838) (lf 14027432081) (lf 14027432081)) (node (lf 16980549869) (lf 9445795923012080205892) (lf 16980549869) (lf 16980549869))) (node (node (lf 3691192343) (lf 6346391609265000529936) (lf 3691192343) (lf 3691192343)) (node (lf 12953510057) (lf 954868679756480540) (lf 12953510057) (lf 12953510057)) (node (lf 6241820749) (lf 9372080996614564446262) (lf 6241820749) (lf 6241820749)) (lf 3375405)) (node (node (lf 88255274378863047984037892) (lf 7600896307069098344464) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691405487) (lf 7527109338470707314718) (lf 106115691405487) (lf 106115691405487)) (node (lf 128108541542568) (lf 1062965521945559082) (lf 128108541542568) (lf 128108541542568)) (lf 3539313)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447522) (lf 9298113855443775946768) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1581121) (lf 9371900839435329765406) (lf 1581121) (lf 1581121)) (node (lf 110016824868412175078228012) (lf 8781505937789120135176) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 9597722763) (lf 116559171977244) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 9297969744653746339864) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 9371783753541599313964) (lf 44535388872717) (lf 44535388872717)) (node (lf 1040503) (lf 8707628904894762926116) (lf 1040503) (lf 1040503))) (node (node (lf 5435957261) (lf 138551888470140) (lf 5435957261) (lf 5435957261)) (node (lf 8929061901273753084066) (lf 819749693805658140) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 729159) (lf 900822192135553076) (lf 729159) (lf 729159)) (lf 70927023841345)) (node (node (lf 1269787) (lf 7600815242275805528080) (lf 1269787) (lf 1269787)) (node (lf 12819325099) (lf 6641584558137745408030) (lf 12819325099) (lf 12819325099)) (node (lf 1876131) (lf 954873085050912832) (lf 1876131) (lf 1876131)) (lf 3408193))) (node (node (node (lf 13221568645) (lf 878301992559493136) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824393) (lf 1143997876691763224) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630403) (lf 9297969753449839362088) (lf 1630403) (lf 1630403)) (node (lf 140203773452463) (lf 6494019602851450667020) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552835723) (lf 810740302842593320) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384971431) (lf 9371783742546483036184) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062962225558880396) (lf 9298086849239174463532) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1693423836420964440) (lf 7010555475006696325162) (lf 1693423836420964440) (lf 1693423836420964440))) (node (node (lf 936845489248256136) (lf 6198790635077291409424) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16443154611) (lf 1135002771930857500) (lf 16443154611) (lf 16443154611)) (node (lf 2023623) (lf 7822338320538517733428) (lf 2023623) (lf 2023623)) (lf 3350935)) (node (node (lf 86441664369572064459407374) (lf 6715398548333900709904) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980025517) (lf 6641611579735509680158) (lf 16980025517) (lf 16980025517)) (node (lf 7852564517) (lf 954876384122667086) (lf 7852564517) (lf 7852564517)) (lf 3375445))) (node (node (node (lf 11208351879) (lf 107212584484888) (lf 11208351879) (lf 11208351879)) (node (lf 32438747488267) (lf 7084306412609045069848) (lf 32438747488267) (lf 32438747488267)) (node (lf 1630279) (lf 954873083440300072) (lf 1630279) (lf 1630279)) (node (lf 8657903665) (lf 8781713105571002810380) (lf 8657903665) (lf 8657903665))) (node (node (lf 43433863667727) (lf 954870335466537012) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416622097) (lf 9298086838244058185752) (lf 35737416622097) (lf 35737416622097)) (node (lf 1071971074416656526) (lf 7822239238048180518958) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9372081034555501134010) (lf 9003056039848619868208) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 99516071190661) (lf 783705503086903312) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544503578646) (lf 1135007169977434140) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761883) (lf 9298023804341949300790) (lf 761883) (lf 761883)) (lf 3490079)) (node (node (lf 4362280977) (lf 9371756716550672252944) (lf 4362280977) (lf 4362280977)) (node (lf 69823350956079) (lf 9297969747952281223198) (lf 69823350956079) (lf 69823350956079)) (node (lf 16577798375) (lf 1071933684510777356) (lf 16577798375) (lf 16577798375)) (lf 3195235))) (node (node (node (lf 110510650499205) (lf 107213658325020) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403964941) (lf 6715398552731947221016) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560226109437932765320) (lf 9297942734051098345516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564533) (lf 6494019607249497178132) (lf 7852564533) (lf 7852564533))) (node (node (lf 6420178585566483398790) (lf 109964048203811) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318390276241) (lf 1134993975837704220) (lf 97318390276241) (lf 97318390276241)) (node (lf 1745107) (lf 954873083842953262) (lf 1745107) (lf 1745107)) (node (lf 115457138711704186634616894) (lf 9003083092232709718120) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10268893331) (lf 6862900443329807499280) (lf 10268893331) (lf 10268893331)) (node (lf 12953493657) (lf 113263120072732) (lf 12953493657) (lf 12953493657)) (node (lf 6241755165) (lf 7822284280641524072506) (lf 6241755165) (lf 6241755165)) (lf 3277107)) (node (node (lf 125906229502117) (lf 900825488254566416) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200686117047) (lf 900825489194090526) (lf 140200686117047) (lf 140200686117047)) (node (lf 7449960491) (lf 1098994320306765886) (lf 7449960491) (lf 7449960491)) (lf 3424633)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 756688302966538264) (lf 26940786663461) (lf 26940786663461)) (node (lf 1581247) (lf 6862963506918730334248) (lf 1581247) (lf 1581247)) (node (lf 1135037413930598572) (lf 8707502790911056789516) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13624270987) (lf 139648916504604) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810471) (lf 900819991233216536) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827885064449117683724) (lf 7822284272944942678060) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114783987) (lf 9002812838871671652388) (lf 17114783987) (lf 17114783987))) (node (node (lf 82209907429028706310520840) (lf 954875284275494988) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 29140480991253) (lf 918828887084204060) (lf 29140480991253) (lf 29140480991253)) (node (lf 974931) (lf 9371783757939645825076) (lf 974931) (lf 974931)) (lf 1056893)) (node (node (lf 10671579283) (lf 6420241635954756255760) (lf 10671579283) (lf 10671579283)) (node (lf 105015911211163) (lf 7527028273677414498334) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892515) (lf 9298077853035035983936) (lf 1892515) (lf 1892515)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 878307490117713936) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402121) (lf 6641539518842936737816) (lf 128104447402121) (lf 128104447402121)) (node (lf 11953940561512599404548) (lf 900819992306958376) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1076488969238724782) (lf 7010555458514021908492) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 112711552835717) (lf 954855490918711336) (lf 112711552835717) (lf 112711552835717)) (node (lf 131404458745999) (lf 7822284261949826400280) (lf 131404458745999) (lf 131404458745999)) (node (lf 100948774286038799349235726) (lf 6862999539014284247086) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389615723) (lf 9002866885365735079978) (lf 8389615723) (lf 8389615723))) (node (node (lf 10403094675) (lf 6715299469142098378768) (lf 10403094675) (lf 10403094675)) (node (lf 2007221) (lf 864790088797028380) (lf 2007221) (lf 2007221)) (node (lf 1777753) (lf 9371900851529957670964) (lf 1777753) (lf 1777753)) (lf 3293453)) (node (node (lf 104464276209806) (lf 7600842263873569800208) (lf 104464276209806) (lf 104464276209806)) (node (lf 138551351525548) (lf 900815593589293086) (lf 138551351525548) (lf 138551351525548)) (node (lf 15638241477) (lf 1144030867007455316) (lf 15638241477) (lf 15638241477)) (lf 3490133))) (node (node (node (lf 7305658333200028598407) (lf 878300893584719896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102815948431499) (lf 6420241640352802766872) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503794375) (lf 9371864816135868874792) (lf 15503794375) (lf 15503794375)) (node (lf 13577380159482921353264) (lf 9002677718788222386190) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 87420906365063) (lf 954870335600754742) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362477613) (lf 9372080980121890029592) (lf 4362477613) (lf 4362477613)) (node (lf 5436465229) (lf 900822191732899886) (lf 5436465229) (lf 5436465229)) (node (lf 14020102025499227619420) (lf 9445795912016963928112) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 810731505810817156) (lf 864770297587531792) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282388647) (lf 918836583665713180) (lf 12282388647) (lf 12282388647)) (node (lf 104576584825608356753915930) (lf 1135017069474971702) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3309861)) (node (node (lf 417827) (lf 7527091316375616405520) (lf 417827) (lf 417827)) (node (lf 69823216705591) (lf 900819991635869726) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040911015) (lf 950356289404665892) (lf 16040911015) (lf 16040911015)) (lf 3244397))) (node (node (node (lf 110511187435657) (lf 107214597963804) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 7527055291976643887128) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 7527082324569524437036) (lf 1663051) (lf 1663051)) (node (lf 139104664576213) (lf 9445525680646158417940) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7600842271574581174406) (lf 918841539252813888) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 864788446912544912) (lf 810740295393411100) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 9371864819434403758126) (lf 1744981) (lf 1744981)) (node (lf 141304358985967) (lf 9445831974898843418734) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10671546515) (lf 7600770206279531741200) (lf 10671546515) (lf 10671546515)) (node (lf 105565331554456) (lf 927853678659469340) (lf 105565331554456) (lf 105565331554456)) (node (lf 778271) (lf 927851486883987514) (lf 778271) (lf 778271)) (lf 3522869)) (node (node (lf 8412526037914533249156) (lf 9298023783451228373008) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 105015911309487) (lf 9298023791147809767454) (lf 105015911309487) (lf 105015911309487)) (node (lf 15906726091) (lf 8707493781512778776584) (lf 15906726091) (lf 15906726091)) (lf 3539321))))) (node (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 1135017066924834832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551866527) (lf 1135017067864358942) (lf 140200551866527) (lf 140200551866527)) (node (lf 9224444023324234301610) (lf 8560027915313891016712) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7379454313395251101828) (lf 13422059548) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906250925) (lf 6715425574329711493144) (lf 15906250925) (lf 15906250925)) (node (lf 15772262603) (lf 7527091331768779194412) (lf 15772262603) (lf 15772262603)) (node (lf 1135041812513980596) (lf 9003074038853966594068) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 26939175854089) (lf 1135012670153392192) (lf 26939175854089) (lf 26939175854089)) (node (lf 92487031319405306755432466) (lf 918826688060915740) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102762974726248130400632852) (lf 6863008549512073887796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153061709118619838)) (node (node (lf 1677893641) (lf 6420223621556246741008) (lf 1677893641) (lf 1677893641)) (node (lf 11584834533905444192282) (lf 1135020364117164060) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2097360) (lf 9371864826031473524794) (lf 2097360) (lf 2097360)) (lf 3522871))) (node (node (node (lf 2483134469) (lf 79169333723152) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 837753097467166744) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581233) (lf 9371720700947792756776) (lf 1581233) (lf 1581233)) (node (lf 1957999) (lf 8781316788803793485836) (lf 1957999) (lf 1957999))) (node (node (lf 24740957921293) (lf 878307491057238046) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524510351) (lf 9371765728147973521432) (lf 97318524510351) (lf 97318524510351)) (node (lf 112713566560397) (lf 954873083708735532) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144050111280365750) (lf 8560081975002093977638) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 114910844559503) (lf 1135023662652096579) (lf 114910844559503) (lf 114910844559503)) (node (lf 1387172460461703188) (lf 819750793317302300) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1777875) (lf 9298023803242437673012) (lf 1777875) (lf 1777875)) (lf 141304359002305)) (node (node (lf 837756402512576650) (lf 900814493138124816) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16980123835) (lf 7084324430306089467934) (lf 16980123835) (lf 16980123835)) (node (lf 1990819) (lf 9298113881832055013440) (lf 1990819) (lf 1990819)) (lf 3391821))) (node (node (node (lf 2617319431) (lf 954870333050617872) (lf 2617319431) (lf 2617319431)) (node (lf 128104447385737) (lf 7526983234382605828120) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377247941) (lf 900825489865179176) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449976913) (lf 9002803818478277361676) (lf 7449976913) (lf 7449976913))) (node (node (lf 918828891447050372) (lf 864786796906020910) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 954873082366558232) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967751) (lf 9297969756748374245422) (lf 131405666967751) (lf 131405666967751)) (node (lf 8255332411) (lf 9002866888664269963312) (lf 8255332411) (lf 8255332411))) (node (node (lf 46731190542357) (lf 7600743184681767469072) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443154597) (lf 1144013269854748700) (lf 16443154597) (lf 16443154597)) (node (lf 14564368585) (lf 7822257256844736544822) (lf 14564368585) (lf 14564368585)) (lf 3375389)) (node (node (lf 4362330141) (lf 6862999522521609830416) (lf 4362330141) (lf 4362330141)) (node (lf 35738356244527) (lf 6715425577628246376478) (lf 35738356244527) (lf 35738356244527)) (node (lf 16443547845) (lf 9372081008709192351820) (lf 16443547845) (lf 16443547845)) (lf 3490135))) (node (node (node (lf 9740061028098951421958) (lf 918823944382414872) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8633913991695749628042) (lf 900814493674995736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912455614601) (lf 6715398563727063498796) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443662515) (lf 9003083042754686468110) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911371) (lf 109963646361658) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524526761) (lf 819741997224149020) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027448521) (lf 900825490267832366) (lf 14027448521) (lf 14027448521)) (node (lf 141304224719085) (lf 9003056047545201262654) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 954862087250813060) (lf 1134986279256293392) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953510069) (lf 109964048203804) (lf 12953510069) (lf 12953510069)) (node (lf 1663131) (lf 7822347328837284118582) (lf 1663131) (lf 1663131)) (lf 3162411)) (node (node (lf 1351717) (lf 7084387473004291375120) (lf 1351717) (lf 1351717)) (node (lf 69823216672815) (lf 9371765731446508404766) (lf 69823216672815) (lf 69823216672815)) (node (lf 860261) (lf 950367284923760682) (lf 860261) (lf 860261)) (lf 3457393)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 100616656707719) (lf 9371864802941729341456) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200551768223) (lf 7822347315643144585246) (lf 140200551768223) (lf 140200551768223)) (node (lf 8389500973) (lf 8560081958509419560968) (lf 8389500973) (lf 8389500973))) (node (node (lf 1138699) (lf 112161125400604) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 7527082313574408159256) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 7527109346167288709164) (lf 1679437) (lf 1679437)) (node (lf 1135041811574325428) (lf 8560036937906308562980) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 26939175837705) (lf 112163609403468) (lf 26939175837705) (lf 26939175837705)) (node (lf 102816619585683) (lf 1144006672784883740) (lf 102816619585683) (lf 102816619585683)) (node (lf 9002984002601856041108) (lf 9297978767246163886132) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2105473)) (node (node (lf 10268876937) (lf 7084306408210998558736) (lf 10268876937) (lf 10268876937)) (node (lf 11585104749883086422042) (lf 1144052852273938460) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1925349) (lf 9372080998813587701818) (lf 1925349) (lf 1925349)) (lf 3522875))) (node (node (node (lf 9463472261) (lf 756694357259911184) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 927825091356753944) (lf 57727649128457) (lf 57727649128457)) (node (lf 565315) (lf 7822203205952626606120) (lf 565315) (lf 565315)) (node (lf 69826438094895) (lf 6493992581253686394892) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 80999653353768227677749252) (lf 954870333990141982) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403519221927) (lf 7600896311467144855576) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062963875027697860) (lf 7822338316140471222316) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1693423836555280472) (lf 9002866883166711824422) (lf 1693423836555280472) (lf 1693423836555280472))) (node (node (lf 114910844559497) (lf 1144052856904466556) (lf 114910844559497) (lf 114910844559497)) (node (lf 16443154611) (lf 918829986595848220) (lf 16443154611) (lf 16443154611)) (node (lf 1728711) (lf 954873084245606452) (lf 1728711) (lf 1728711)) (lf 3252619)) (node (node (lf 10478164980977407000588) (lf 9297933711458680799248) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953493677) (lf 7822194193255813709854) (lf 12953493677) (lf 12953493677)) (node (lf 7047258181) (lf 954875284611039308) (lf 7047258181) (lf 7047258181)) (lf 3408207))) (node (node (node (lf 10134560903) (lf 1135014318145765392) (lf 10134560903) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 9371657641756916432920) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412634141899923931268) (lf 9298023796645367906344) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8657936489) (lf 9445588726642895208460) (lf 8657936489) (lf 8657936489))) (node (node (lf 25840603766799) (lf 1144021519413788718) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719405) (lf 9298077831044803428376) (lf 3288719405) (lf 3288719405)) (node (lf 131405532684431) (lf 900819992709611566) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114816755) (lf 9002947953457562779696) (lf 17114816755) (lf 17114816755))) (node (node (lf 99516071190675) (lf 711647907975233552) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307680295) (lf 918834384642424860) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564270233) (lf 7527136373262611120182) (lf 14564270233) (lf 14564270233)) (lf 3522845)) (node (node (lf 1946361873) (lf 7600869285471334072336) (lf 1946361873) (lf 1946361873)) (node (lf 35738356211743) (lf 7527082316872943042590) (lf 35738356211743) (lf 35738356211743)) (node (lf 7449927719) (lf 950352989259120652) (lf 7449927719) (lf 7449927719)) (lf 3318163))) (node (node (node (lf 110511187370119) (lf 1135014318682636312) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416811) (lf 9297933715856727310360) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035209) (lf 7527055302971760164908) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852679253) (lf 8707601874500905631764) (lf 7852679253) (lf 7852679253))) (node (node (lf 113810124955783) (lf 1135014320964337722) (lf 113810124955783) (lf 113810124955783)) (node (lf 97318524493969) (lf 918821190502694940) (lf 97318524493969) (lf 97318524493969)) (node (lf 14027399313) (lf 9298023799943902789678) (lf 14027399313) (lf 14027399313)) (node (lf 1153060609606975724) (lf 9445804930211334963268) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 3691175955) (lf 6420178585559972954128) (lf 3691175955) (lf 3691175955)) (node (lf 12953510041) (lf 1135012667535654940) (lf 12953510041) (lf 12953510041)) (node (lf 8389369941) (lf 900825491073138746) (lf 8389369941) (lf 8389369941)) (lf 3506477)) (node (node (lf 88255274414891845003001860) (lf 7822257235954015617040) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115691405471) (lf 7822257243650597011486) (lf 106115691405471) (lf 106115691405471)) (node (lf 1049465172316979368) (lf 1071972721200316458) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3277173)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 9371900831738748370960) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362592305) (lf 9372080983420424912926) (lf 4362592305) (lf 4362592305)) (node (lf 130307497500845) (lf 8781695088973470040072) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10403029131) (lf 116561319460892) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 9371756720948718764056) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 900825490133614636) (lf 59928551661581) (lf 59928551661581)) (node (lf 974951) (lf 7010555471708161441828) (lf 974951) (lf 974951))) (node (node (lf 3288473609) (lf 139651399835774) (lf 3288473609) (lf 3288473609)) (node (lf 8929043885775664726162) (lf 837764092583575580) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974937) (lf 7600896326860307644468) (lf 974937) (lf 974937)) (lf 1056895)) (node (node (lf 2080612379) (lf 7822176171160722800656) (lf 2080612379) (lf 2080612379)) (node (lf 12550824107) (lf 6715371534432717832222) (lf 12550824107) (lf 12550824107)) (node (lf 1925351) (lf 1135017070146060352) (lf 1925351) (lf 1925351)) (lf 3440961))) (node (node (node (lf 10000375941) (lf 837759150552727568) (lf 10000375941) (lf 10000375941)) (node (lf 128104984289447) (lf 6198817661073102192664) (lf 128104984289447) (lf 128104984289447)) (node (lf 1663171) (lf 9371756729744811786280) (lf 1663171) (lf 1663171)) (node (lf 140203773255855) (lf 7010528436916257636364) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 95117487743109) (lf 864783498371137576) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384971407) (lf 900825488791437336) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062963875027648652) (lf 9298113870836938735660) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056315) (lf 8707655929791062081578) (lf 2056315) (lf 2056315))) (node (node (lf 936845489248239752) (lf 6346364587667236257808) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 134702322573461) (lf 1144009971319816220) (lf 134702322573461) (lf 134702322573461)) (node (lf 1630359) (lf 9298077846437966217268) (lf 1630359) (lf 1630359)) (lf 3514795)) (node (node (lf 105014032031887) (lf 6862972500923845558288) (lf 105014032031887) (lf 105014032031887)) (node (lf 105565599989932) (lf 6715398556030482104350) (lf 105565599989932) (lf 105565599989932)) (node (lf 6778560549) (lf 1135020369217814606) (lf 6778560549) (lf 6778560549)) (lf 3391829))) (node (node (node (lf 13355835527) (lf 878288798956634136) (lf 13355835527) (lf 13355835527)) (node (lf 58827831894059) (lf 7527028270378879615000) (lf 58827831894059) (lf 58827831894059)) (node (lf 6912860231) (lf 1135017068535447592) (lf 6912860231) (lf 6912860231)) (node (lf 7047094321) (lf 9003074034455920082956) (lf 7047094321) (lf 7047094321))) (node (node (lf 87420906365067) (lf 864791194952532022) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362477615) (lf 9371873814539030609944) (lf 4362477615) (lf 4362477615)) (node (lf 1071971074416623758) (lf 9297978763947629002798) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2072701) (lf 9445777897618454413360) (lf 2072701) (lf 2072701))) (node (node (lf 117108257235077) (lf 810727101253779472) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512780695877238806) (lf 1144014369366392860) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1007691) (lf 9371810780636921724982) (lf 1007691) (lf 1007691)) (lf 3178789)) (node (node (lf 303139) (lf 6863008529720864587792) (lf 303139) (lf 303139)) (node (lf 69823350956063) (lf 9371756724247253647390) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638257863) (lf 950352989393338382) (lf 15638257863) (lf 15638257863)) (lf 3260771))) (node (node (node (lf 110511187370117) (lf 98959536447516) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055082509) (lf 6862972505321892069400) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262138234951729288) (lf 9371729710346070769708) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852433461) (lf 8707628896098669903892) (lf 7852433461) (lf 7852433461))) (node (node (lf 7600770206283894702214) (lf 109964048228416) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 106114751766673) (lf 1144001175226662940) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728707) (lf 1135017068938100782) (lf 1728707) (lf 1728707)) (node (lf 115457138711704186097745982) (lf 9445831971600308535400) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10671562903) (lf 7084261372214724771856) (lf 10671562903) (lf 10671562903)) (node (lf 12148088985) (lf 116561655005212) (lf 12148088985) (lf 12148088985)) (node (lf 8389369885) (lf 9298023806540972556346) (lf 8389369885) (lf 8389369885)) (lf 3391797)) (node (node (lf 6641602578041397330052) (lf 7527136352371890192400) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691307167) (lf 7527136360068471586846) (lf 106115691307167) (lf 106115691307167)) (node (lf 7181262891) (lf 1071984268823871592) (lf 7181262891) (lf 7181262891)) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 734170311808974864) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 774702701744455704) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575601) (lf 7084324435803647606824) (lf 12953575601) (lf 12953575601)) (node (lf 1067481769849749676) (lf 6051198665889813790732) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11476885643) (lf 139651063988252) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810447) (lf 7527091320773662916632) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947084) (lf 9298023798844391161900) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577880247) (lf 8781695104366632828964) (lf 16577880247) (lf 16577880247))) (node (node (lf 79724190736521) (lf 954876383787122766) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412517) (lf 927836086473162780) (lf 64324987412517) (lf 64324987412517)) (node (lf 974919) (lf 900825490670485556) (lf 974919) (lf 974919)) (lf 8658067521)) (node (node (lf 10671579275) (lf 6641602564839673528336) (lf 10671579275) (lf 10671579275)) (node (lf 138001528610987) (lf 7822176178857304195102) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990891) (lf 9371864829330008408128) (lf 1990891) (lf 1990891)) (lf 3178821))) (node (node (node (lf 13221666949) (lf 109962102702096) (lf 13221666949) (lf 13221666949)) (node (lf 11879653541) (lf 6715326495137909162008) (lf 11879653541) (lf 11879653541)) (node (lf 11953940565910645915652) (lf 9371765736944066543656) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1144045712696787118) (lf 7231916387398939181068) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 774698310208405636) (lf 954870334661230632) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7010555477762724118670) (lf 9298023787849274884120) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929465358) (lf 7084360467899201519662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389615675) (lf 9445795908718429044778) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013707411) (lf 6862873421732043227152) (lf 12013707411) (lf 12013707411)) (node (lf 12148056213) (lf 109963242799132) (lf 12148056213) (lf 12148056213)) (node (lf 729173) (lf 9372080995515052818484) (lf 729173) (lf 729173)) (lf 3457297)) (node (node (lf 104464276177038) (lf 7822203192758487072784) (lf 104464276177038) (lf 104464276177038)) (node (lf 138550948823212) (lf 7527055295275178770462) (lf 138550948823212) (lf 138550948823212)) (node (lf 15638241445) (lf 1144052857240010876) (lf 15638241445) (lf 15638241445)) (lf 3539285))) (node (node (node (lf 1122313) (lf 878304192119652376) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 6641602569237720039448) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512007) (lf 7822347321140702724136) (lf 13490512007) (lf 13490512007)) (node (lf 13577380159482652917808) (lf 8560081961807954444302) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 96216999387271) (lf 1144014371850010678) (lf 96216999387271) (lf 96216999387271)) (node (lf 3288702993) (lf 756691601501437980) (lf 3288702993) (lf 3288702993)) (node (lf 44535523155985) (lf 7527109347266800336942) (lf 44535523155985) (lf 44535523155985)) (node (lf 14020102025499227553884) (lf 9445804919216218685488) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 954846693886673028) (lf 109960826683408) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819292327) (lf 927843783054671900) (lf 12819292327) (lf 12819292327)) (node (lf 1728715) (lf 1144024268729729078) (lf 1728715) (lf 1728715)) (lf 3326245)) (node (node (lf 1351843) (lf 7600878292670588829712) (lf 1351843) (lf 1351843)) (node (lf 34638576082975) (lf 7527091324072197799966) (lf 34638576082975) (lf 34638576082975)) (node (lf 16577781927) (lf 950352991003951142) (lf 16577781927) (lf 16577781927)) (lf 3285391))) (node (node (node (lf 110512261177481) (lf 102265520603164) (lf 110512261177481) (lf 110512261177481)) (node (lf 11068532859376786292748) (lf 7600842268271616311320) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5302231115) (lf 9297969755648862617644) (lf 5302231115) (lf 5302231115)) (node (lf 139104664461525) (lf 9002866873271107174420) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1187857) (lf 927847087293972544) (lf 1187857) (lf 1187857)) (node (lf 864788446912512144) (lf 819747494782369820) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 64327403610181) (lf 7822347324439237607470) (lf 64327403610181) (lf 64327403610181)) (lf 141304358985919)) (node (node (lf 10671546503) (lf 7822131135164449013776) (lf 10671546503) (lf 10671546503)) (node (lf 100067639099544) (lf 954875276826345500) (lf 100067639099544) (lf 100067639099544)) (node (lf 17248755921) (lf 954873084648259642) (lf 17248755921) (lf 17248755921)) (lf 3359031)) (node (node (lf 8412526040113556504708) (lf 9371810759746200797200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015911309471) (lf 9371810767442782191646) (lf 105015911309471) (lf 105015911309471)) (node (lf 16846282987) (lf 9002677715489687502856) (lf 16846282987) (lf 16846282987)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p29262 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3fce64b85f3038a2692399c54d0e663f7a7f8c6611fdf1fd43fb87e48e6707142c189a509de325a002c0050f9e1cca7d4c6811f513fb60c9817b06f5031e2a7807d026e04d404a80c7007600dc2398feb8a6e064a7efcfdf174e3fac0e9896c9fd717cc5d447f98d6618a43f3c7e70ff11ef63e887bc9fd315342c24fe780ae03e23d6c8130f593f7e7ef8fe703a6074449b85f314cd3f9e7ef81a1130a15340bb8f5f0b063eb42c281b90786100c26d870f05c23fa40e98fe69fd33dcc0bb812503260cec1bd4fe7933a17a44d88fdd8af61a547ee4fdf9fbe26127f2c3e71fa93f7e7ef8fe394ca073c4d28fe18be6325a7efc54d1ee63d7c7d685830b0a320c1e184031942136c387869918d615ec16985e91fbb18ac32f86f91fb73e0c3f04fd98a32145c1ac4fd789e614fc0a686770ae2141a7c8c4f51f21178627a85e08fcf197c284c7e90fcd110e22185089d4b101c7af4e0d9c1a3a9410f8e969fab080c1ac47718fd21dc27e9c0f319353f463578fc19f8220127e7cf790f293f362a1857709e6051c33885071f97307c3574fb189e6051c7d84fc983023f1e0d081c09f8b12142b54fc38cfa16a23dbc56f0f6d3f0640387f28f6f1ae434a84f30a7e19c43db4fbf8d7e3ef633986dc9f771a8c393c72717213ece2798fb18ce2141a286c4f50d0214327adc4011eb51ede28387b70f7a201c3e887f3102a203435586f30c861b6260fcf250fe52be6039806b0041294633b86ae930b2be44c28a51039e3ec24c2c9851f660dbc60f4fb983363ed61aa8fab87163c3e3c08c25900e1e2a611c6b91efd1dfe409877e98373e0c3f847c190261f04292469d8d3a1a842d4479b8f3a1e6a60cc8190f631fa43d84b918d961c1a4c2caf9183630644c28b90984319cc3574c1d8d323c3a4c2c1c70386307c528854d183a071c60f81c314a215347db8c25038a261438b86b91efe2044409880318421d447d38c22984313bc6104fa78aee309e33886dc983330642a58c2098332be460d8fb51832307661387290b09306634c857b1f6e309435c85770e223e9c4c281cf14a205dc7d18c1d07ba1bd440888151026201c401878b0dba3c6433686711f5630627dbc72b0b093c661828f189f6b2be460f8fb383a63ec67d389849f5f101c7894fad8e4a16127d5cc231f5313d40ac850c9f4f17cc6104fa58b7e07e27d1c3ef1e253e8627685829f3f0d543c1c7f70f053e763068efa9ecb3d944084f9b8f26106a7ccc3fb1f2f1c1c2b481ba8bdf16e42f74f958da2101c3864f9389ea14327c8c4410a113e3e27a8508811b04fc189408b8116001c04646358c4e197a318c6310c6a16a27c6c6bf0db93e2e1f98f89830206ea7c3c19f01ae06e23c3c79d0f0d3e167b587b69f07204c4084f818af61a6c1e886f49eff15ec34d83e90de93df634d83d11edd3dee22d84789ef3201c4024f7790123dd428347b98f721b743fb88089eeb1fdc3dc4f7387fe3dc60c08f129edf15ec35c87151ec61bd47b6c8051ed7201c40a4f698ba61c127b3c55b0db91d563e887548e93201c3a44f6590261e4a7b1c7151ec31ae436e4f5f82ee3c4a7aec19f037507b601681ec8bc31104285448b89163c722efc5e10bbe14ea7adc6d106c71a8c383405b83c20dec1b1853b0bc2016a7acc037018d3d5e1a186868e871f443a14f55806e026405f4f5384b60f027a8c5d91e75188e37685c10c45032604f856a818b031400480c89e9707947a54f4f8b8e1a1a11bc2ad0bb208dc3ed4f4d838a28a27a5c13f066e3bd202dc05b042d3d2604c80c69e8f10541bd47678ece1d5a197c1e5065e199c18b47a18f9e1e827a2c7610ead129e253856a9e8706141be442388460bfa7a0c45f00413cfe2178501087d3cf62a3853a9e7716e42f641a5834a068c0104773882a0df2256c03903be1dca229c433095a114a3b9c33903fd1d163ff87728e731ce43a24f398866114a3f7c05b0a751f7e3ef87ee9e6f077c01c828b03ed1f6e02a82168fab17240ef834103f11dd62c5876310021f523b0c7ff0ec11d960ef80410b9607f2397c72f0ec91dae3b587358b161cd43ed44cf886a015c26785db08c117ee2fd85fd0ad51da63b188010ed11cc639887749e6b10cc02085cb089d3cc621980410b9611423b3c7ff0ecd1cf63e7873c9deb199c18c4dad83be01042e581fa84cb181405082648ea315142c1462585221886310858f0c4903f6409875081f703ec00880fc940336b450084dd140536b627184e11b59191677a8f311de6191477b4ef59e623bd2799c0470b9a081a798cf310c9e190c77e4f319df2192c77d4f2f8fea1fdc3cb4f2d8bd22e6a2f9c54b09de160a2f8c5f30b1a17c2795c4f50a8a14ea703c225043a381a794c4e5090a134a15ac2b50c0618f2793cf17038211ee0cf802088eb11ec29484748bff18042ff856a9e4b201c3db4f238f721fdc3a5449b88fe126a3d9c48b09b11cde39b87b29e43096c17382c49e3f116c26b4f1d88b6139c2694f1b8da21c22320c4eb0b0118fe32085970c7d3c660cc838a87370e6c04f82649e2f05f40ce81c09e2b16ec2f54f13834206ea788c3c51e1f0c141aa4f0d8a6a14ac04084769e170c141934f098a861aba783c19300f60dea782c1bb033a057204cc097013215aa781c5a30b1e00f40ff4f01827e0c5a77fc1d703d9) (q (ReplayFast.packedGroup 6 0x39e07380ed004141f61b88c828cd701ec177813086230c44335502b8d3640aa83dc5cb1e71322e7c187ad0d7218a4379851f0981187e2fc861e974f3f8c314869b1ed61be464583c307d23d7c5d35079887219b47c750158e4a405283bc40d03753f8e7f18b18a0eb1ec440c86f8a0e73f2c2835071a0922062837c4bb18321bca836c5570db141ae2b7814b0cf2141a834c6a3081a1c32833c04d0109419638e86b920af1a5482b5063880e4172830c08520bf004c0ae505d8da21c1a3a9c7b10ea5416e31586f6a0b3148c35750578c521bca82ac035005e12da829c487095d0c2e34f830b0cd541462ab86f281870264061504f8a8a1602826c8151ef23cca825c54318d541263d884bea08f1ae434a86f2a08b3dfc60d8f088f8713cc23c847508aa10e43e18f250a05410e00c815c8e6f1cdc40650418fc61972266c5ff099a1232245c0350899036e06d848aa07f3f2464b467f9f22110433f503d8f921aca81dcc1909751eee3d487baa0731dfc60e50378982306437b50358aba206a819c5451f5940c625d86590fd71cdc3f5502f82fa0082816c69520571ae437a50298ace1362813c1b903421042812c60d0cb9028e05180208d1f171c22746898d1e16443444fe582fa05027eec0cb09791f2e3658708800b00143e5450d8a8a14327b1c6c50de93d363928f5a9e6715dc7c64e078082172c0ff48138d961c12403c47f097520063d684ba8fff155c36f47f7807e113a3fac62b07ce1be23f4c031006a142a0c1c1830fb3014c29d47d78e2e3f723e9c69b1fc91ede38b87b68fa307247a641ed8b6e07b23e7c5771ec51e761118e06887b089c799430783ba0c1a103c1d9040d09660ed8258885f10bc21e443f885e10fa0f8c1d703e112f62bc84bc8a0f13cc283450389e6140a37ac57b0de906d62be81b48def15ec37b46f38af61bca37dc57b0df513062bc84c0897715e425d44bf8af212fa0f7c1d703dd07ae0eb81ea8f1f1e743c7477d8f3a1df22aec7d10ab91f1e3e887c68e831f443a0475990021d623d4c7e90f511cfe3f4873e8a4b1fdc29247c98fee1fd23bcc7f70ef11f1640387c48f4f201c3d34777900e1dda3d1c8130f911e2640987888f231e443d1473b8f9e1cea3e6c7ff0f99162e3eb858a8f9b1f4c2c547cb8fb2162a2aec7cd0ab91f263e4855c8f8b1f2c2ae45258f8a14923e3c7c70a491f0e3e18524841317340ec82089f23151c7c8500b82ee06ea37cc57b0df13c2634c8f089feb153c7fa408d83ca02323edc1e10fb53bd60f28ef4856b177415a41ff83be07fa0fec1df03f9112e219844a88a310cc228466b89f219aa1cdc1e30735050627d814083f3077c0fc41fb83be07ea0fbc1df03ed08660f0821884bf078c12f421783c2085a10ac1e10429084e0f082128a2313d4288450b89ea142a287c4f50a1d123621b848c889b10cc226444f8866113a230c43508c1099e0f1826684c3078c130426383c6098a18cc1e506310c5e0f2831686270794189431583ca0c52780c1e51e013f262a5900a87ff0ffc7e44fbb87ea3eea11bc1e1046d09960f182648c83152c320502382ea064a810c54b0b09407e22e853aa03b11fc24c501b890a12ca80cc0e1202f068420181bc9ed3306c357467f8dce12da221c4f50cfe110a350c6a11ed140563658e40a027116c29d4c9f8cf2327a808c6291936403e27385829fff0b8c32f4fe1901a1eae3e887aa993f13cc2bb8c9e9eef1ef44064c9f8dba05347bb4a659fc229944c282b1193e1c742f48c97201e327415889850ea217cc27589a506020b8c7ff500f8a8619c47d88c1f0d69403660f86b081af035c06e80209f63150c2bb8fb09fc30ac47f083bca01713ac2c14fff934a327c64c8621018a18340548e429fc33ffc7528fe0a00b1a643574fff8562327c65087110d2a40145328fcd193a15147ff50099f821b72802cfff0a9e325a7ffc2b10e5a161276bc4e5095d31ae34a87110d7215dc3398fd10db9298e3f986aa900b1a5438886b90a7e19c435787f30e67201c4028fa6856331ac4c2873314c60b8429586cb0e4a152c39185e90e0e1c142f882b11dad3fe6797841a9f4b077c7d24a639f5a1cce6358733130a3fe453181d114e21c648004ff98a9a31ac7fc898503a640147ff85f313613ffe36283cb0b0a1c3c7ff50079eca106a802cc6b1ff226142c2870f200232aa801c409037d400636283cb1fff3fec408c81110261e4c7fec2e108353fee2bd86950de93fe6635873303a6160c4d184ef19191d3e3ce874e9fef074c0e8893694c707445314ff582ee01f40c94ff38d661fc4409857b10221bd27b5c6c50af60f7434d86f48f173dac3c54fd38d8a0f7478c406b826a06e40358073033a11ea635c733191626146358a650a8617a47e98ca10d961c947fa8ba71c820e027e9c57b0d8a1a5438b86b30fe2204c40886f507ba0f8c6418ba703023f4a635cc6b1fc33fcc5d34c6b98d632847efc7251fd13ea634c86b29cbf15247d44e41881a0d8a635c1770e66322c4c286951fd21c3c2f4854d0b06136c7f089a506020b8c7e9881110261f8432f862b0c5231ac64d84e701e613942f88e5f018a04047204fd38d8a15ec37a86f307860f8431481bf1fa631aa78fc0f31e3d141627985048e673f7c0e3873285630ac417d47339fbe1ccc7fac1c314c9) (ReplayFast.packedGroup 6 0x1a640a48a310cee14fc3588a350e2e1abc3f887f301fa1dfc7c18f79216e289c1638a1b1f4614b47db8a330ade3d82163c36d06f228941f48f7f06b21be42ad82010c4e18ac0da8a2101960bb41f682c68d631ca40b5d0211455059e0b3836d02921ac40b59045a0422dda0b5c36d0292059c358816b0d3240845a6416b86da059c0a486b10cee052c881904521fa161c2c290210a5605ac2b68aed16e613b40e4895e82d7052c33b85430a0e41cc3da871d0efe2de45768b4d074e1c9c0b58b5b07863072881c58720421a542a1871720e61abc2a9856d0fe23e0c379862916e613945ba5045a0422dea358c70f084a1ca439586b10cee052c82290e38d321a545ab50458a8641cc3bd856d17023ace7e48b788d63150c5a990bf171a2e2c0b686730d721abc82287f115e61dfc7c190b720ca1bcc5b08b850c5606848788b3282cf10a475990fd0d6205240a290bb06da438c0e785870b0a14b47d1910313c2285c4f783dd02cd440e87e84e9220a18fc8818e89220f37243168d02a20b0fdc07081bea20718fc74491018c5618a467f50fd8b0a3e66295852d1f311f1e3e386b2a1c73acc35887170b0a14ac2968f9921b340846de50b1982a412c6094eb38d6205240a2854321760dcc0e18c050a963edc3448c1318d619cc38e8c150e523a2a358c149028a150c1b686771fae3c943f984291d66070c85886b11e12073c327865521b240844bc50d9a1760dcc17c8e791cf61bb434450b1838640845ee4eb38292051485d837306da42c433b86910d321a547598e8b0d123edc810852d1f32357a858c1490a8605142b8867706da41cc759cfd70f7e1df433b90210b0a14ac2968f991f46436438b8f0b1b053a8e2a584ef08f1297e38b871d14311f362bd857914251aa61fb81be8293438c29f842921760de41b9836d0d521a240a485710f9a2a5454386710e3a1a6435787f31ef21b84799860f15120e9452f47cd86e60db43e64e1b89de01fc2a584788f9b051c3e68d0f216221e638e8e8a8f9b1a6443b81cf0f9921de38e8fcc8f9b34c44e985af8a9613bc2c441498a7e086c5a28b3910ee21e4511856f0ce21c7434c8e8b0d5e061c0a487f31c363c947bc82490472090c12685031dc23acc7518ef70b5e194c2e681ef0db21d5c35e86bb0f991aa6214837320422cfc214902121c60de41b9836d074e34245468fb70a5a14ac810858706e643f40e781470ae214fc2799103220a34cc88085070d5215ec68a89cb03323dac36284ed09d220546958d2d08fe1f12880c7b51f064402882c53f1f521c5c69951038fe23e0c69991019a2a43fe38b8f6aa01b14fc8068506a1fb3e640e18bcca1f70fc436887070a56161287cc41d0e4d43de2768586a1eb1afc879c60d0dbd438e1b9837915262d0c87181cf13a143c607981bca1df2934876c17107b63072875c55d10191d7e28383278ebe0c9a874c6130dbd439e34c86951ad943962968584a1c717cc69750ad8ce642b22ccc5990d15438601e90df8b9207fa1f5d0df07d60f845ec50df976e0f8c66550dda1b60f741f48bb8a1b70f941ec83e717e5436638b8d5ea1af01fc23a50d5807e3ce2740c7171d01434e60d86b28baf15b428345d58bae175429d42c38c720b0a868c56d183e141a3ddc56d093e1eec28350cf83b609ac0f6428f8b8a0a3c0ff50cd8d2a1a644f250cb82da3072864c53f218f19dc2b69072a18b3ddc7b050c38cee274a860c6731ed31ae47b486f4a17f1a5434c8d6aa17b1a5434c8aa6a1770de41b9800aa17310a42c2477b8a7e19c42b790728ebf1ef43bd47358e6a1d7a85bc3dd183942d633b867315b142ce60d8f6aa16319c468750af9f063daa856cfd11f7d42ae0b68f9f8d323dac1ee83051f3e205a854c71115b53c3e0b6830507ba1a6c7e98f0f06a9429e4e985f31a613a067b48f6a82cf10a420e8e8082c31ae41f18f331eda1bd2005c1670016058284ac6710d5d41f684a8baaa07f18ac37c503b85b218ac32f501180e200827f1c6b9193d3b3636283e10de9328621b856a993710e42584c998a72070264bc3e120b5320e34a86ae974f17e42d44b1987f21c1a532c2bb0c791e463c8875e934b3b342808e7c8937126c3878fe91fc51fee2e1844e8d631a6435840e9833e03a40dc449b992e3f8c2a68a650ff63eb46508b19056240fc64c875109b6139c8088c9b08fe0dc424d8c830a2a40ec5d3449ba07e32647f18a65163217cc4d280a90ea2139c64d854d0ff63eb465082b10aea136c1b88c83174e205440b87a70f92126c83c907c8ff73f8c53287fb02b20f02645c6290d723e0c64586f7214b032c1e181be993b04340d747fb992e3f8c2a68a650ff63eb4650903f16320ac464c85750a1610e43a884db0be6139c4d28c9b0152126c1b887a519063e0c5d34c7988c214ea532cc9d0ff62c647f1854d1f5a328434a853f14ca31e433b8fcb1fad428e40186d8a1431eac40d509f8a06307c355509d8d7e1e8a532cfe316320ddc53247fb9fc62c64532837707811f1e3e387faa13710e425a50998b321a1a84bc5c70895425605490938c1a3962848c38b0f1f1e3c407508f812a02fa846c6d10e1941f683e8fe2a117116c268508980da05e40c9507d8d5e1a6483e50878bd21ad2842c557093d41b6306906d0931420e23f87a2a103171c228507f8382))) (q (q (ReplayFast.packedGroup 6 0x18ee7bb86da844f164c2d080890c3a186c2198437044e3a6405d84ed0961089e31d85930b3602242d0861b1f9217ac219800f002e3fa48b2854d0a160dd4322842d02920dbc0fe8219044e20c40e288748c8b003c00b8149010d18ee04485a10b26186c21985a50c8a1ca431d85451f1e3e84343879d82b23a6231dc1431f9215f431d89148dcb227c0e288528c8b003c00f8fe9228e057a31dc9130f6e24620c5c18b0a750bc6040918283f7039431d84d0811310dc27b801b003e06c43958fb70a56161c7f48e9909d207ec04483a7034e15ac2cd85a10c72152c2c985eb0a8a16941b3868b0dca1914178885d0cee21b2382c3670d1507ee2cd86cb16321c12044c72b1fd23edc2a5859b1d32161c274879d0a8a168431c8089029207ea17bc86505e3070c44641fb90b2070c43a40898b26166c2f5800f002e086c04485e9002e166c10d8219001e164c70582f705e207ec70b862d0c52233a70bce171d62087c74f4e0b802e166c10d82191d1e18a47054e999d3221540e488289d33070c0e288209d1f227c0e188709c17385c75882231da51e7644981c310d5089e1138e990f3a3a3c1148e0aa30710cc21a854f08ed0e761ce856aa1671d3c0d7502589ee10d47c0c6a31f013a9e366856a9d33089c7078e99043e3a9a7c0c17b0a751b86271902487131c547c043878712156c1c3460385be180a36dc6db0aa61b82301c60f0cb9098e04d860304c5181e2a190b31f51114e01d85c308a510f630385a883b3076421e5181841a01728b9c663060d08f611e9172a2ff125c651517d96a62d841ee8b8ca2f7070c45851798bb208628bbc1c513fd45d61958364a2e717640288218a2e3177410a516f80aa084a8b6c051042d45ae028821285473d14151516987ae0f441e58bd8a2cf06b405745cf808e173a532c5dd042d0a8e02482a30b9f173c1034767928225dc0e1895c8a4717743ed43538ece09621a8c3530a460d4215bc5f90bba132c5324263856e098a0b3c3f702cd45962a68fa0a2c718bc37b513b8d2a1c5c3794b198b4244ec58c8638a05b1c44816446d88da16f401a8450992f1b1464b51618a9201cc0ab8192a23b1a5488e4e0984063a9a701c5e91609089e113822b044a08bc7014227844e08b41108e08844f089c702515f93462c5c0548c8e8d3b005400b869ca2bb17a457f515b89ca16028acd159015a029c4f551538cee454a8acc95b01562d728abc14906fd4556895837e8e4f1c9c2958fb6a2a73f5c0a690ed8f7e1df41944e8d84ca180c1cd856a84c3180c1304227844e3a32120c24103ed1e060cd90ed07b61e028a8d1111eba00828a7c09908f602fa806c677201945362e281f8a29700dc0b247818f0230941c351498aea02b40d751478a8a16128a2c6f12179450e3398ab29ec71a547b1514180760254060513f83c2077c12751158bc6445289ec03d0082142a89dc59b0b4218f289cc595001a169c0ae86871f2544de89b860f0c1a31f289bcd370c2231fa89ac6371e3541e62b990789a17155c25d4d099a163f246845133837e159c29b84d8a26317cc69950798d7218342a285850e1e1d4426d847f20ca20543d38f79093241e436c512f88fe18a424f90a10de544962a291230cce3c04892512d8b821a1a895c1492253151485c51278a8a44867c791211f25449634385c70a15448e7c98f8f027e448601f815ca23f1c4435c911d8d5e306c379511b8ace07022f0c5470bc111ee01b803b0a15035e88880d701bf44440df81bd02fe11ea06cc0d901be0082147c039051d446604a80f8a22f06840de51158a5a14dc23b51138b3e1a2a888c19d02fa06ea886c791085d3f960ce8fe4a213066c35f8faa8f0b0f6c0b890ed03361e143aa81b4a2070fbc0de50ff8d5e3f043704327864e141a87ec6771fae0534193c305064d42ee7e9878b1ed540be23f84be9dd71c7477542c782fe40ba0b3c0e1037905261bc836d0292059c163910321fe443485d90ef9f6e14ac87c50bb858e05241b6837306f2059c88190ff0cee15c40a6910921761a2474590ef0e3a2a92877c14906da0dcc1bc8167058e440c87f86770ae205348848689221a43f47eb87b50efe44448778ab2a2230b1c0a4836d06f2059c88190ff0cee42ec2b8814d221221e2886c14d0ae214fc33b90bd20e6442488650ff95462ac488890b51f6e14ac87c8adb1fa6309440a90fea2232a8c8888ad90e564084563511183321afc7d58a4b222220543588adb21523daa888cc251ef23f4c7998adb0e1e43f27d5c30507b63eac876510382ce0de4881911114963e8c29690b8a223440c163816702920de41b6853f0cee15c40a69109222243f436883f1147e1c1c34c852b20e63edc38e8a4ca2230db41bc8167029219dc1638571029a442429f90bd20e64436810910ca21314fc3878729217a41ca881c429058e059c1bc9109158e152c2c484ef220544261bc814902ce442416390bb06e60534888854b1f6e162434484ef1d16071438e894aa2230b1c0a4814d0ae214fc1bc816722120db487d90bd221a41ca887c4e90b0d443638b8aca9cbb053472e81b31cfd442e29f8ac6a2130e9c85a5103838a2522740c1c512890b1e0a4816706f228c433b853f06da2894163816902e2286c7d18a2705da28d4358c72921f90bb634c8e80858f0de40b3836d144a) (ReplayFast.packedGroup 6 0x137432684baa3ff138c0558611093d47f628d87c4a3f71fcc3d38498a3f311fc85151f781963c728fac43923e719b474f51f189d21d423dcc14b0f7147be39691468bd716e42f551ed88fe1fe2874c57321d140f636290351e7940c626e80d523551f962f487e48ea7137406a81b50ea646aa3f2c65920621f9428f903ca3d7145c7f78658a3d311fc3d687a323cf146c40345a78b2a169c34350998b1a4262848d0911f1947962c985a50d0d478e73d8e870ca63a128f0c59b0b4a1a9c8cf42c383c20b0a8efc6711a7941ce29f9072a3bb0f0c7b1507b8afa066c35f84928083010483d51db8bd243428ecc6952315434e23f87f91029434634a86c507c63fca1c8d0d1210d085619f803d03f9077623785f083b7076c0ee839083ff00f40ff42138d2a3fec2f490d280b3084c10a80590bbd475e2a291d59f261a3c7e8444f88d61fa422751d38c22399616f80ab1c850996132856a89473b9c0d98e64893b12742a884a2a1f71ca487d4ef98bd23152619cef910150cb62f48c32827f04fc19683169f6714fc7d951d1898a15aa2e2c5c503f9473e274848ca39b163c2cf8686a25b034425e45918b2244b2372c6b90dc90d8e39483f506c5468e2c7859f0d09430616d8ed0860f164418350a38d7e427485146e58dca40b22c8c5910b3e186a84ec57d213907fe2e281fe8ba3468c35744d78b9207f226ac69521810c1e2e0868480cf0d541ac83070ba2019a072c0e509a903c612d82c081d703ac26b80f10041472e1f88f1aa1d31afc87451c987c63d8a8e3c3f120b9471630980ab093d43562e190d489273de479285730a7e19c428187f909261b62889c58f2225470e1fc8726a383094c1c651bf8fd2064a8dec673237746948dccfc10a2d46de16b83c70c5a106c32f91b58a121e628d9c5e9132145a61e783c91a9545668b4915917e546c620d8fcf0db546be31691ab0fd619728d6c4e30c5a46ac3f586e0a35718b48174f7b8a96139c7bd4ff19fe21aca8d4c2e105ba26128d3d0850dbd1bd63f087e31f061e9c37a90858aa64212808c54b09ce116c2388479006a40428d2c6730c1a1b6a5c8c7251721468e7e086d8a3431a6434a8d568b3b167433986711a49167669386771b4d0b0e2ce81e30b460b0a8cfc43509ee14ea8c0c6110cb944fe2ca859d0bd644fa059c0b3016e0082811c54902a2408a8a6c2af05561c32876c30d0281175e87685d682eb391c2808e20828305d40a0405d82f2017222fc45f23013fae8a681f90b921bba70fce251c3e09e471045298a523faa8acc3c922b1467623c84730b7a3ce28cdc04d005e021a8ccc54f032602041bd4a518a7e294244acf3d0d8a0c1443ec815184a0e2a3fcc4f30ada1f12398c895112e008235ac87d10f60082356c62900d2197c28a88010fc1162e81787eb0cbd01a634a87f880cf1cc42c5400180ce000403445178d5a145c35a51978d2a465631486f9183240ba88ac6770a7e0b842f487e7210d42760cd909c8f6714fc33885030d6a10e488a40eb81d61eca383c5850a561c1a8c6c3cb2319439687281be8e0f1b2c20787069edf1a541eb8f6ea32719c429f869507ae3da28c8c6950d8a18a4837518f85ba106a8c6c6950ada19c47b7500f8a96403a8c5c5430296431a8c4ca4d039a252a8c3c1bf0a5a160a8c2c3cb078a2d5a801c1812005460e7bb8502a2bf039431b84d68c1711fc31486f9102e20643e487830f62142425d865f0cba148428a845708b217a42f3860b06aa0d6435786630eeb1dd410344d389d2160c294852d09a6159c0dc5159878a0f2c5f3512fa2b2457a88fc695223d1e061828780a1eb15cc87a4fab83363eaa86ec543210d1fd634d87f487d70fac37890dca217150c7d447d1839a1f4279ec7191e790e2635c8388848300cc12050778a86442a835c18120ed07b62a0906a83af075c0f647b78af61eda870c1771f453f462a2850a9f9715347db434b86964382221c54708853cf636283cb1ff5342e3148d0b0ded3be628486609de713d479e4ed78ce23f2c28144cd8ad602742664e998d2a3f447b04e6980a6119423048cf83423a9a42cc1a10371211e39591468f7319e43dc48319eee141a3dcc7b90a0d1e763388efa8dcb20547bc86d885ef13748974227811210cc2d2859305ee089c34286870a8a1e74285422785ee02242d0801b0b36005c0d8822701ee20c438e8847119e071444980d11cd21ca442c86e4919f022441888471d3220a442288cf0dca399e3948fe8919f15dc38e9065117320547bc8f6090b318e43148e66844f089c74782f7119e022441888b910b13a3e21984371dad22e617b88471171233e21984350b36164c2a584e708e211cc2f680811d31211e2198e9f0ce2211c0e288969173164c2cd85eb0c1a10cc74f82271de617a40a488b885ef089c04488cf0e5207ec7058b191c2e243c2198e8f05ee244c74fc5451f1d0bde2c984330b4a1a1434385450a16056417b4e8f8b4a164c27e86851d1d07ee21b85a1086a166c27481fb09a53a3e306859b0b4218e448c89110ce218a477c4e1796322452705c433086e13b42574b19886610d42cd85930a9613bc238847300fe17b2467c5a50b26451c87b85af0d0a2454487860d122619c438e8efa90b322440e288429063213c0e2889a8c8b10cc2d285930a92142c7c781590d0d)) (q (ReplayFast.packedGroup 6 0x2dca0b4d1a7245a071c14d81691d8f050c0ac85f30a532d3434c877b16ed05a60e3922d234e14a414d837702d241b42f98e031d8e0e5a836c54d0ea23e4c277866d1c060e5a7b3c57320d914a61e483cf169105a68b2854d038e0b2420b81690d1e13bc03e80c7026e14a405b919c8d1f0b845824169a2ca15343a88fd11f2613bc2e3866d0d1e380c901844f22c2145c09881690fe21fcc06580fd1ef206d42aa8f66a46b14fc2b78671200a48ce7e08f8ca46314fc3389004a31346243a8522d85360dac8d3c1cb038e07348d38930a44f3f2451551a78be628aa8c4c4ef145543b60d190eca12b0b5c17289c0a02713b43a84fb38ce23e327b7c3d319953b9e29f90949dcb183c36d4ed5a00a3b1e3388b7681eb015407a444588f60302021c4450fd211ec89e80429d5f1d343a787a9101e469a318c63108b511d617282d712710a6e20a829b1d7a11d226ac56f1f6511d623a81c70396288a23ac29b082a3af423a8eaf0362072c8c444759d5e0a6c20a847509aa3af63968fe889ab10548f78fc920ee13540e681cb129911d67578475039a071c4b04eaf88ea03fc75e81c703963aba75ec415053647bc3398ec722ca071c0e58a311d7a28d2763c415053647bc23a8673038e2e0c5bf8ebd8ade3dba26ac3d709a90a6e14d81c7039a255c14d81cb038e3af48b28a229d7b11d40e38b4105370a6c0e581c7039a11d4757cb8112ce45945194df9817612da251cfc10db50a6e14d8475094537d64ee910913d5128e0e381cd09463f248b281c7140707344af44a392c217cc5b9429b85361dca1cbcff90a2d0a6e25183970d120a6c7e48673039a37d42a691650b06136c2728df907a60b5c91891b10f261e543cb87ad1ef21f2491385170c86280c06a84be9bf307344dd817b0d4619cc0e6840b06e217c48d985171dce37e43f887f3079206cc29d87ad1ef227b422a9227097937d6251839705363f2433981cb1bea48c43ca8f7915562b1c730c56f1f1937d625183970d120a6c7e486730396073420a838314f6102c4a184ed1f9210541778df51dca3b1c1dc865701763b9c12681369beb072c1e48aaa89470e5c344829b1f9219cc20a81b108023af42a6916502f6160c26d84e509460a541e980fb1bea39841b8805b05fe3abc14b8ec68947100435186d10e1a189c0e684a3137e44541b88986894707341b885f123663b9c20b84a29d7b072c7e48b07838e28aa1cbc29b1f92071c0e6875109da257a14dc673245a2bec34486a30396071c23a86d108021c3476a829507a637d414d854b145a05ec1b8853b2026176c31e858f0bda3b9c2f48b06853737d414a8415158615340bd837100b614ec1b28eaf099e0e5c730829b1d793b5634481c7039a11d476a85f312c13b560e381cb19e6100435186d10e1a28b476a837105c22c1a76ac3710be2128c629c5e918a5128e25182b31da948b60e381cd08ea48b45b9523187a648be16b841aa45b1d442778960a45713942c1522989de1d42223c4471d3d489e2ab85511f791fae32f87eb0981473e4a184e1158946f627691ce8fcf485c17085e90fcd464e4b184e712bd3d3e2858f4f1f2511d623a81cd038e255c2f98b3ea03f1e9c7bc880123ea1b6a400c5730dbe155c24c44bb8a12202a23ad01f08ea07340e381cb0ce615cc3a884db0976464c27784e712b2258c34c83cf0c1a46948de847f21fe46c440185150c9a20028c9c673232618348de864d169a0f3c8d8519389b619cc8d2880310122d344af87ad0f9213a48028b750a2a201a25dc751097613bc49891bd0bd20dc44a850598a32416280fc475039a071c4b38f478ea213bc5bc447588ea2bee20a83ba897746f47018371145511d623a84bb038e2dda25dc4750976071c0e58a2a897711d40e38b79167e19c40e3856d0a7e12ec5a687b38d32183487f44bba37a0dc47014475897611d40e381cb146111d625d87b30ce207340e381cb1262288c27791a5237a20342f185e90f7a287480f807f087211d23d9c1c7039628ca25dc7b315f607340e38965168601f47a391a5237a0dc4401880f0bc62d4c3d6879b1ef63a8c1e7841b170a115425d4f47a4462c2a57dc7b3038e2e2a3d9c689244e07340e387b30be6255a3d9cafb0f6602047a347b38ce215b429f8415234a203440487bd0f92141c3d98b098286466257dd193038e073420a8afb0e5a16bc4b44afb839a071c1b8867116120f4c20b922924462bea914c371082a0f04914922d24562542916c6a3080242343139229222948ae27782eb1d9d48a62a784db0b052c263518401211a189c1b8867116123b94277911512a12c260bd86a30a9e10046fa901306e2488c26e8b08a44f07340e385f312cd489623f82e10d59488e2f491bca44317a4623521388fe484a80fc53f0ada140a352c6a5203d487e35184012119487634c8f8d10062024407877f0f921e6c1ac8517044a106a7e7cfcf0835486e34c90fea4333cf47b2918ea13f14fc84f45818a96139c2c052178bd2145a302c605091941663e49058a307460c36d52158fc61b82909c4df097912868fa84a0a4233d048ce520f8c1a18444d7520d8b1a18f2905c5451f25482612483829e8310d47a051df8ce6477a903c4e305b246ba902c4390939480e2a2847b23ad48060558e5888b71a8c205870c81d7116c07544bb88fe) (ReplayFast.packedGroup 6 0x3e283ac4dd20e9465e26e9196a45b42cc3df52258c521302911d0f508fe13cc875521d8e3a488a82ec4070342417478d853904c60702901c6950d3234428fdcf33237f20243e48ee6a37700cc8d5c5bf03f9469e04d825ea33713ec27a8164a30715240ab91be80d705dc0355181833605c41ed81b4a2d3002407c4c99899a3262021c547008513063d68f830981135e394914686830d0426b429780920a5c1034c798a020c8c69a45df8bbe31e28acc69b06b1455e09e815c8d1b13d427c868ca0a30f5481f502782ee409c6384ead882a1c6406a4c75a2aa0df2639c6a30e19130626084bf0a3e4142269c0e309a531c60bb81be98df0f9c1018eac98db26740e78b1098d317cc6364c6783a62c425d2c15924150bb68ab8fcb18ea0bb4639875118de41e463884e718d90bb67e58c750ade19c429f836f18ce45645d290e105da31a28acc71307d21b943068c6f22af3f24636445fa2ae0df2038c07108bd1c1e3928706a29f13748d54fef9fde45620d1c72121e905060d18140a273047c8cd509f89ea453a00ec01d2271322e3898c8a87a70f4c4da4fd5880a4232685c6b90dbd328627d84f9062d23de37c851f1a1518c6351840b204618c247ac3df1a8118d62f482e30c691f5e27b8ca0861f164c2d2868a82830c3c0a047758cee4012361c6bf0d83183c36f405d841a0172224c4490a151a8616f91808ceb1a8c1fa870a81ab1a848b280d488b319dc7eb8f250fe6145a06cc0d90261115e7ea881481ab0354350860b053615347ef85f30b0636646c88d9509d21a5429f8d9316ce18a422b8d4d07d21be440a88171e4a1f247eb8fa91a3e0ddc62344578a7e1a541b5909f1a3d03568c1829b0c161a848b4857d1fbe17cc3a891a11b32364447a88f71a9a136c27483e916ce05c46c99075232e065c2ba862908fe145428d845708b2035437c8815102e1f143e487830d861b048028fa906b219d43ba42d385a61f5a8cec3ad2292126a8c1c6a106e20a6c3058fdf0be61d446cc8d91188e136c27485e91b2611fc35682db0936467428a91912305467662385e90d5a0b6c24d90d123070eb46b751699cbe431e2f98d1ea0eb18a483a8806a13f0534863503d8d8a221a7d4c5e91f513fce3148b6a801b003400e815c8d43182c2f98ab703861a82288cf930a22151c79a4fd5984a0e3278ac14303111a8630586ba8bd71a842f58f150ddd3dbe0598130960f0f3c7b7488b87920f5c5b248878d2a3fca305c1c7160e15348b483710536160c27484db0be63f7c8b28fd5110e222c5bd8b7316ea427c5a68695232e035430582dd075a2c6a7eac3710afa3f545ad8b7b16e62dd45bb819b08fe15b4279903c9fab3f5472f8b5b16f62cfc5a6819b112945a614d8b070a9a160c27484db0be63f7c8b281c716f62c147018b73244a2dd2876c14f21d9427e1e783d716ad421e12d82bea0db153c0ab8042a04707940f08364a03f0bac0984fef87ae45a27eac3c907ae360a583c1cb0be62c1a626c40517233eb42958b90862319f41884c498446173a1cbc2e10bd20e5a09ac2f5026919ae5a3814b17190a6e14d866b0be6365a3c3c75109de365a335c66b22ca1e1a3e0c37716051e1e335878705361aae7e48ab68cd71e1c14d866b0f822ae46cd86ab1b21307e27485828e671ccc40a46ab8ce215bc3558b691a9e0dc41b58c49183e34823e0c5f30f811aae03e84ef0a7e13cc2a6857d02e21a6435547c19faa313414d8b670c1a1f046a64fd58cd60a6c7c2c5f31b293d9e2de85ec9e8f02b47284c4d9e8e0a6c62683710be619c45b38c4706d6347c60fcfd7183e485a626cf4706e219ac14d8c4d0bd20dac2ce91bb1a493d1e3c3829b0f8717cc55b47b39eee3f5a335c29b0ea213bc6c8875109d213bc26d8787053615f42b987c31e8e1ecc289851516ce364c0cb860d08fe3d9c68f91a5203e200c40687f30f5e1e8c3d59217206212f48428c4719ce032c052866a9ecf1d4427784e91b2611fc26d837702b2311c7e885e90a2e10e48fd47b385361e1c7a3875109de1f0c7b385730f6635327b3c75109de136c1b88c470c1a421c80f87f29e8f1d442778ab68f87151433686731f262adc0ac8d1e8f831a6429f86710aee43fa355c7c30bc61aac84f87f108721f0422a84729dab02940d74ec7a0460082413c17107ca3f52411c5c30b823e3a3e3c67320091e1e0e187868f733f245b3478785361aee2f98b668cc31d442778b668ba3182421c91828a5340b47c284d48947183c25143558ade1ee214dc1cd038e019c4b380670396071c519829b06d62d541e7835488771cb42d7435586d62d541bb8b0d05c217a47a38b8b0a7e3fe47d44169809a0082033c1c7039a0a6c91691a702d2256434c8067028605643bd896480cf25640b883cf0afa019c7e4895e80cf256434c8823104e0c6c4b085730c1a0d544b2837709e614fc338877b12a2401476b85d1243a17a403343558a9a1d447c984db0cda0ddc4a882e10bd219847f7851682d3469c91681c705363b1c2f981c7245a469c14d837702d20e148b2831b0afa3d9c7018529169a0f3c0b88b730d3215cc306888711162ddc279853f0ce23b5476b85d100cf1f1c3fe843b0d7a1aec3c3806702720d527b3c1c7234e0a6c1bb91650a9a1d447e88f9309b610e43368e030a2e1fcc3d38f791ece)))) (q (q (q (ReplayFast.packedGroup 6 0x1c7464451d1839205828e2c70f20422c6a861c70f204229948618fbb0e2e32aa806c571201945e60e18b1aa2e7071449b50c38e3a430c38b8cb8a1871c8c24d836f22f21c743589173218545e638e8a6ea2e71c3c2d791418e3a32a2861c9af03922ec27dcc3051f71421e8a3845ea0e30cf437750698e1e0e4c5324f3f83aa254a532c7230935129e3878fe88727451c0a4431587260cac18a40c3855e299201dc03b094e030a015c02b1e7d04e609c91728ff700d43fd5039a072029c0568944a0b302ac0b0503d92ae19cc4b35039926202ac5164f278c9a106a6d9c0e71e4d1e465c187910be636ca81bd0050ffa1e6c917479183a6283a07ac2ad01e910fe2db843f0f22075a7ffc72301a93f86835856920d13ef607090028c5f18bc81b4fb588fe47127b4c6710d2a3da27bbc4031ebd14160a385049e1f038406b847b0fd204c2748cfaf080e1b4429c9253037938067f086de89431d343a787a9101e1b7c36d8557094131de06581bc8f7715643dd404382b6010a636c72b0b0d1aa60bb86a898d30f8440a8c252381319e0bb8f87246e2be2611c6bf09e619c42ae880d1cc12f6631b87088c03180424644a989524502386c4cb0c7d159620780f30e1a15942b484d90a6e0702583c6d700cd297633b9072942f17a47ff4a1589c201a24f0c9fb13c128460f281e307411e360bb81b88aab278c033897287171afc33983050d320e2c2aa8fbd215a200c28c903887171a641c58fb520b21e32502d1a909360b6c16f898e93c327845ea49fb8ce619dc60943c9879227ec5ec83c7176d27ee1e283cd177127863388bd293a31a8c29d47d98c1a2fb20bcc1790fb10f261e48b0684eb09d474849bf821a265e4cb8160935b119c0298460933b19c43398bd28bff336c5dd83db199912ae2558624898717fc261848c932f19c486149658d2a29420dbc1b723a10bb61768a5d18d231b2176cc69133a15342c282ed12c925fe065902692cb319c24d42ed85da1ca463b49498ce23ccc7bb84d487e312ac062436187e21c9a0fcc23b22f1016e11f81f880b301641b0805a904f05dc42c47558c5e034c83886f28c2f18a427086b90dc21f8428fc7ad1f0606d6403851f0de505860da8a0513f6058430b8a1707e21c9c78741b587da274450289fb02c2185c50b83f10e4e285433981b50d12052421383a5132e3b8416d89ac8c2f0fb44e88161140a27ec38b83a7142a259435c8673209615dc36e8949100643847c1897f184649421f6ca0513f60e8c0b041b592ca185c4f08a0513f6058450890e112fe1c3c3958a150e52285c611881b0eaa205c3c188151ef21ae41f481710d32065c0da80cb0d8226b492c8997104e45644df820107da0ba484346c18aee1b02508c949207a28547008a10a07b281439589fa942328144fd8729142e1ae430b89e10a861a6438781610d66221c3f883e907ce3e0c4bf89bf20ca06848788a108c2f495c30b894893df00c40b2461782c2185c7b9897e82c3058492a903c82c338044f788170f92495450b86950d6628144fd81610a864922700d2590bd2265a4f7d255142e27bc50289fb1c02058292cca05029227ea92aca0513f605844b286b112fe070c924c375129138067b5836713c105860b08e011e1f1c7450a4e01940a27ec700897f1f963c3a0b0ce0112fe27bc4e881611e1f185c4a44161940a27ec0b08e67142d058650289fb1f962854339869502c22592700cf0f140a27ec92a86b1142e0dbc4b289d1140a27ec4a4800b2096051450a872b20420524924808b1c01495e502836f13f5495650289fb0d6240f638b8a169e1f27444f78a0513f62784787903d12fe25940cc8fcb0d62285450b86bf07ba1c4443e503d93c227bc78789d1140a27ec7e5910914293c3e4a4903d13c225244e889ef12ca28144fd8f0f0d62285a43ec30510fa3daa8e0c199238149461b789e0a49f1afc8e04ec9883a10a42138ec8a0b71ae482d524b9c8215a48354a05940a25fc0e38964940b493c5024a0b8a963eb2502ca17249627841e8857b0e461a64502896524a206540d089ef1e7a1b1440d8fc9201e282c508857508fe41d428d855ca4a3492c4f083d10e4628144b281d112923f248078177141628440dc80cb232d493e39189652496495450a924f13de101c7af9250a4ab25943928fe924a1494e266870ca497494c2a68f7313de495450a8fad0b0a285c3878f3d079620743cd841b05c2492a92ad2531ee6105436b8fe786d60eea264c54d03021a8c206906b18e23d742b185830a7613247f3524f93c20f141c2841524aa282c0d1880f0f36106c170899724a60ddc92752559f922812929c94903a22592928c1d11291493e36b83baa1231afc848524d8d7e0c14848524b86e2265a81ec97f0c2f070c4b2430986120e820fac7e923ad02f635c87130de502d60fa8617052602d405e80208e070f8481e42bd8e060af431f443d89ee13e42af8561087949265638c5500c228122c4c54d0b1107e6141833903f10a8e10e82a303dd491e05f8097037149160e6896700cf1c7c03352438022002404352418b6207ba91fc7151a15458e2a78f41004201bc23950f187ee43c260ccc1922c548f61fd8726a47720547bc90f4a473183416b91aea46f04940ce81b8a32b05e406e81b89e0313748ca4337866e3c02009c0130032) (ReplayFast.packedGroup 6 0xfdc1fd83c31352336465d8b27029a14a47e58cd69353269c1fb83fb078614fc4d48cc91f96331c4d5c7111ed126a64d383f707f643f459b89a721fa14fc1fb89a90e223f2c59a49a99ed6306c3ba49a787ee268e21291470b5e33d24d0c1990d8a21f24cfcfb70a5a3e8a47bc407172122568da865c9037437c0e681d315c117ae36585ea8307060c3f480828f3b05142b88a5c87ff05342b8869514b90c261ff81a1243e1b44131830907811bee207860b81c231c2249cf830f5a18a427088f685db0f4444a410385660bf2063c49302060bb4063849b0c16074c0e68ae11d4a3d7c4138f73164a0f0c0658b150d363f2458e8a651e021bea305c0c7093629943ce81c70c16254a3cec79d1d4a3d7c4138f730786032c2f98fc914ca26a44d889a10d363c04657479d8be625b22aec4dd0c1a1ae491f86290a3e200a063d0e10aba1e74063896c8f3b3f24870855d17563f2c5d88a6501fe2b8406289a7201e1ca45d68617176515762be8fcb1f922994063855d12a626a44d78575032e1e7439489b1195e1f3635c869509ba11fc832862918ee41ba3cecfcb1f92031c2ae89a9241e26bc3108a65228e05841d1899f0cf21a2477d455d9f923f2c3108a65038a2c74591860d201e2c7c30b8b250e52135c1ba8b210d121e72176c4930206157417646178d72185a2aecfc91f96299450f87cd0aba2c7458b8b23164a1afc30b86fba01e2c7a30bc5730c1a138c23f86290c2e147c08987a5093d157650f87cd1f92031c0628fcb0c4229942ae8c951926323c89785770c1a1ae4271836f1ca23204273869b05ee32422aec1c51f963f24532855d0ea2403c26d881b196232cc5d58cad02ee0dbc3148c8b190e200c1ee86fb1e6631f43368ba4903715743a884db201e06647e48fcb0c4229942ba89ab197232d42bd86c508fe18a463d913a8abb06647e48fcb0c42299480789a30aea26ac65c8cb5196e15ec362847f09e60dbc2ae8c8910363daa4d5c0a914ca183472c842b1c860b8c08b8985010237f24d1cfc9196632b41b78629190e0f7437d837518f91f3606389a312a6403c7e58fc90f9a48a44d489b1135e41e44d547cd83323f2c7e48a65018e26a44d889af13561f340b085750d8a488a533d0eb21e9031e7e484ef0b5e10b40634a1f8e5240824d3c62114ca071483e8bb085db124c08182ed1fbe0ef2176c9a70be6126c7e48953039a2c7458b849b201e254c2a6858309b629945928b1f15c21a5479e83cb0d8a11fc31490751e021d5440b88190a42032c17687830a12400c50b8b15130a42dc1bb8b12934f17cc24d8fc90a9a074c4d489a3077a3eb44d8849b14ca3cf440a8c251ef243d44d782b106e20ddc4d08fd3133d124e0818a651636124c24d8a67195615ec50f8ca30aea071c0e98ba9134e134c5348ca5191a137423f8f3d0d8a066463dd19118ef47f440a4a698d2a299406a8ba91ebe209c26983c301963c046524a1f8926126c58d810322ca287a533c1031fbe32a4249849b00ce2ea475283bc943f074c4d3449382063f2c6548b1b14ca124c5d486b121c232ac6468a1f10063e0c7b5836f1909287e2bb8a651e663efc336867118f62e9465344938206124c7338caa8927040c7e58ca9143e124c6524a1f963645040818fcb19522c6c2bb8a6522ca13a465187510c1a329c33886e506de0fa464244938d722c6c0cb857d020629948328815038a269c8b28ca3092641e46534103943e299c081849b03a22c6a50fc103093629a42f98a1e94df14fc338921a943f3fdc50f4a698206126c2f98a6894d73d140ec4a6983a23cfa081c10320690fb623f86950d7215ec823906f102a206428d8a688207040c2a58fb707da29bc2f9854b1f6e430a534c7c50f62065463b902e87db040c53485750a963edc7e4862122e61ac4532860d07da29c435c86951e3e031449b80a909c60bdc72884e714d53c7e34a86b90c1a15d4532922909a629b453587b7035a0bda1f6c6b10be6073c4d8904b133e45e41f69079195f403c4d54a69820645cc7e48a690d623f24659854b1f6e32c45328caf20ca411c65686270c56139c78f82ec995f152c7db8fc9196220547928fb1195e48a491741039f922c748b9854b1f6e2c8c3588b250d2a183435c85730a96299480785830be62c7c26d895320ca11fc31482f70c2e20640819048a2e745cc570920d0be6254a906c1c9143d45ce9068a390be645ca906c1cf038625b490685af0e522eca906c54b1f6e25b45d89229175e45e60a387b6a06b299c58d920d163645e45d486b109a632ac65290351952419440a8f251f62329c83c9013194540d63588cab0af6134c6528a651f6e1cac296854521ee1a547d19105194e328c64682ed09e615c423f81990d8a40d4766520d839e269a86fd23712a5413e273904e8c3f17e4906861e8fdf44f486f45df8fde177a91bc1c712d91e2e0e289a88df71a6c3628fd30f161bea7dcc1711f710cde33383368fa705b43e95061806241828b8c35f22e1113601f844ca187073c4d741a78036007c0d387d6a01b1a648065069a1ee31fe0e7816094cb31fc83490c314ca3f2c1d8837ea45f073c4d451c5838a05828a0c1c5134d31fe53291c50e1e451c8619069130a48bc91b91410b5e17a434c900d0e3a31fc4d78375039e29ba806c14d201948de38e8cb6a45f)) (q (ReplayFast.packedGroup 6 0x3ccc35f88031f06415c26b8870834f0bc40b184f3034e210c43586bf0ce21b5442a81991e66236440188691f06415c43887290c82219236ac4fd0b4a164c43586d70d0a19c435f853f05e2058c49188350e521b5241ac6d70b42164c41a88910c363e72435c1a705e221ac449886f1c2e073c4274893801e13f400f81a702be0bc41c281630b42166c39587f90c7226a443ac875028e219243ace890c522462435c89b13522232421c56d0ae215bc448889b0e5620d6320888c834f069c17846d5913e18a488e41a78b4a3f2c2a683850b420dbc73386d523c205dc0d347f9a47a24821fdc3fb2015151e8df8fb285e31fe458c87f911d6058c2a382f1033221ac391854b108620d444948438af2214c46d86c51e7a434c4214835a04a3f7c41a9235109d21ae0e982f190521c8c29f8579001e007c00d801710d6224423f856d05e2226c48886711cc2308c44f8809032a23343e4900520d61ad2178c2f103aa2152178c4e105ca1c8c7ef889f0796124c31487e1142e197c43a85e305e1151e47581630a8e225c41484331d3e3f442d285931eae0b94391890f1fbe227c1e584931f35151e47585471203074c0b0486b8866003c21b801b09d612c42578291017d151e47585470c8a21aa449c1d11041151e3fc854708663e3c37491468ff323ac3fc88931201298e7e88e9f06860572480c9011119243e219800f003e3f4474f868102b9224e7ef87230c8a224a46cc6bf0af211fc5334893886a13dc2a68f811fbe245446c923512251fe647587f90e5a224c48c87231e7a20547bc888d228e24547d389128ff3058c21b84f7162a15ac0ca89190d8a3cf45318815111a2b842bc84330dd61ba47058e9f0ff2243a58bc1d110e12c5644686e315c33fa44804a639082074c44649119e7a20547bc87190866003c00f801b002e46342b98f6123e61cc23c6c0e10f1921ae0e8886a9203074443248eb91d61c3c488883d1fd22402475ca6311d62b840bb854d233e3f7c442869112121914482867123f52b864888a69920220f2475c91111d620f2531c8a7122220f40e288849247051c4a449218d96069a48fc71701a90d2e7e8834b1d3d244658c88f89203218c0e7888491fb1b747bc8a6291d7058c48686290d8a44ec47c88150b42166c31c80ff0af2003c00d88850332236c47e80c108fe02a42ba8dd50f89236e219800f086e006c32084eb0e5a12c42578619017d234e15d80f88eeb1dd474b8e9304da38c2466c19b033221ca45dc1cd105122b633c8f7c91271b1435f892e90d7074c41048458e361c8449747f988fe1fe448946f78d8a18a437b47db83a2225a343c6cd061d058e0b189011126074c4888b1910890c3e0d087d682c7058c18789210d9a1f6c43587d71126068434347db82c60c3c3ed8920861f224c36b8163086607f4435830f23ca070c74f88ad1ee6117a187c1fd10d6058c18788db1ee61a1e0e188ac861f10cc46181fd10d61a6443b891e83fb153485c4163912607f445681c310d6058c1ba88d283fb22ec49081fd0e220c3a0fec16311a61a1c45d8921112607f446d869902c6234c2198fcd123e230e7e883431d3d22ee395902112211a1e1ba886a861f1ac449141fd82c60d9c46941638b4a164c18d8163123e07f4423868683fb10cc74f4163803e169418d831911d6003c2cd8593002e13f433b830f02c6236c1828149117608640fe8eab1d3a080c10e81e9119a3b0c17488c282c723ac0b189210d7e14fc1b7886b13431c741aa4163863613f41878677001e007c2c9814906de22ec0fe886b02c6052c1d98e7103d2230a123c24723751f6e870808911591dd63ba827704e23ad23bace3d04d638da36cc3a7074a18822d6c2ad0fb514a62d6802a826b01fc09a434184860d02212c377130d0e4e1f983f707f60f0c21283930a963edc2948d0519ae1c5c7b188170f922b84680853f0eea3ea46638373186114a657084250d7e14a41f983f707f61c744d08cd91a0633f434c856f0ce218348df86d893431c74212852907ee0f0c81688151ef226842b789a30ce21b943068b2e93431c7487a8cfa872714a421283f707f60f0c67c8cf30e2e3d8c40a8f79072643d467b4393878610941fd83f719f21c5c7b188170f920fcc1c98cce8a5310941f983f707f60f0c7e48ccf19f21c5c7b188170f9214a467b83939f6e1cac29e83928a530f0c21283fb07ee3f2467c852919ea268c5964529878610941fd83f71f9233e438b8f63102a3de41f98ccf0a5226ec59689a11e66073c660866d174a29ea4d4c54b1f6d109621283ef07ee14a44db85850a9a29dc0e78b2882cb05940039168934f02b4055895493471c448168671209914a626989a90a520fbc1f983f707f60f0c4d18ccb19b2334c36287130c52269c37b49a3935214a41fb83fb0786268c5344ae1884a451a4d1c6990e3a3f344d14a69966e1c4c2a18f69135f2cb49148b3293530fdc1fd89a91a0a3edc2a58cf893531c5c1f783f71352338c7db854b19b926a6362852907e60fdc1e18ffb134f205c3e484250b5e150c66783939f520e4c61645298a520fdc4d38a831f6e152c53d49a787f60fdc2948a8507de29dc1f98a750e223dac40a8f790e22288479990f50ce229f48098a808a530dd44d383ef07ee0fec2948ce5197a14fc5948c6b1f96338a294c9a707e6) (ReplayFast.packedGroup 6 0x1064195833b1bc6376433185010cf5106627a84531bce13e43ee8dd90a0219ec69d8d250cc61bac6f18df3062a10646f2481389ea0c6c18f83231bc637644098ca090af04e41c283bc8b7313e427b85b9174d215627a802d004e379c2298dce908b14046f84107808a041c03247dd806e466a2e0c6ed0b8105a601784f709f602540b4477b8a4e15aa3b4c1cb00c509b63b4827704f609b474a47698ed238cc1358e388ed309bc13c8e2c8e5f071460945f58f22367a2e0c5c10d190e7e38f877a873b16ec345429d8e5e1f7211ac5f5053a173c3b4825882230e7c1ce40238046044403240c3846a030a421c1751c7d0a1e14382fc907b003c80788c8906b025409084cb00aa234a2ffc3c90bfd0e2e38f838a872f1c8c1cb46e585b21b92350c56f0d41143e016850e844f15cc11342f18e2e0bc2036c71720ad0176036805c887f00b421f46d3882a3ffa282c5410a0916ce2a281f486b71c6c82842b9857245c209cc32102710c561ad831489530484254402b8b6600aa302c711208d0c46369831083f707ec007434180660d02050c0a10c092086747800e90270dc400547db874e4672034c71700d11ab638b86ac8faf15e48f4473389ba46ba398c71723211b9606991ac8b1713742c546b58e464452350c53f1dad1a7e27186a08d0b150c61045a581a6481a2d0c7110dc9166e38b91968b271c748d245658e46485a188c69f0621153e0bb916101ad148e017908e85030a04062450f8b6e44340eb40c380a2030a19fc03d067e07da209c4110726104a285c2bb0a450fb64d28ee0868715ac29981ba85371c7476e422789be3ed20e0c54f00ee064a0d3c32f1ee63bd20b1c72107aa416a044c6370ac901d631b8177081e03cc2b281c10a6a40a2033c07501ad007e27691868037129c06a400f801e007c033801b038e07140e1883d10c6129c14d40678036221400f800f00ce226a00fc00f003e058c0d380891109069e0078089038a243448f883c82c7003c0e384151ffe22ea00fc01f0b42166c6268fad0e4a18f4060c52b1025007e0d3801b11ca225c007401b844e003e0d38163001e168400f859b0182143c00d888107da23cc285890f11da057c1a190210e650d0e28781a70036217c440850b0e560d0a285c01b034e030428783ed11e6220442f88ef0a1645e4476450b834e006c0b180c10a1e0fb4479885f0a8610cc74f866d0c52447a1f6c88110be1ac41a1c1d111c9006e0608f7302c6030428788730a5a0684456850b0b261ac41f7834307da006c7e4888d10ca20d48bc891287db21bc42781cf1135006e38e801b10e2208442a88690c5213842bb83ec8037003c00f801b002e169447086b522f223722d2c543001e007c00d80170b4a227c39886290ce2447a2d2c6990e3a15dc43b892b123a058431484df07d90d0e21983428b27142c2c9850f14d1142e2c980c10a1e2c6447c850b0746117a2c9c50f0182068445687d7108a10540b18433001e16842d2801f0b36164c1be88c30d0a18e4396815f10ae1f6c3148efd10863bba3edc7db10d91f5e06081a10fad21ce0608faf0182068445691e10a7a15144398fa31e262424482890d078626aa439c0c123c215142a5853d034222b42878f13122a0f0c20a88570e3e003c00f801b002e3da443681d10e61143e06081770a1e21d42a6887290eb0304752850f8182069c28788e511d222042f981d31071143e0bb854d233e16942cd86b106de1a9a285cfa30a5a10cc343834382ba0d0c2198f8e86870d0c285415d8866003c00f815d23ca143a439cf7323c1215e4868b17113d210e2808e888f9f1f3c7ca47f9a0c61f3e29c8fae818321cc06088a703a620b42f988a88c3719c438f8695237e1f3a060c0c1115e186c4588fcb121d186e06088af08663a7c7e885a50b261b5c7ab40c190e6030430d88b08183030427e8873034e22840b1800f0b42007c2cd8fcb0e560d840af864111661cce31c871710e9186e0d388a102c61c7487d88b30d721ccc83240c189fa21cc00785a10b4a006c2c988ab11522c6441680c10152210c458861b0ff21a143388e56908722ac4398163034e228446088a9163220b4054800f0036030427e85a1003e166c7e5836110ae057c31c88429183189c46086291165230639491ca915b10dc27b8ea6912f071c44048938c521c6c37c48918ade22b2435c0ab1ca1185e38986169087051c71347f99156183445847d78da21f5a36ac1a122050bc63629056834f0bc40d384a7070a1c7438b86d511361fe444f46d58e2e1c3c1c286d50ff2408448c4835839e214a36ac7170e3a21bc49786b122f5069e1788163001e007c00d8017034e20d436a8731121e135c44d8545113e160c83c889109d6223236ac16305e2069c41a86d5001e168400f859b108621ac31c88931252057c495872b0c523a240a283b111a9224e0b182f1034e20d4219800f003e298a435c84302c60bc40d388350daa0e1435887f922f5210e0b182f1034e20d436a88430d62135c0e188ae90871afc0cc86d50866003c00f88431fa23a7c0ae866d1e66200c4048f830f92415c86e83731181210e2bb8579125641943e68815123a3de436f8609039e382c0b048358af23f2c3228897125206642bb883512561f3448e8fc9122520d63588227115d1b56219886d10aa3a7c487866d10de))) (q (q (ReplayFast.packedGroup 6 0xc740d38de28007079c09c8001005637c40238029004637ac2d8826909f213d427d80352102171c2358f391bd2123c02a8249000607c418d831d0d1a378c1d683188007000401a80231bd61d7439e800303c2377c1108063105d000e0008003011d01560118deb0002378411581d7015e377c32682390211011e091811f005b0b14149402b8002149c016802b024a160a015c02d027209a401480231bd616c419181f10eba1e846eb804700aa00ac6f34055800204e42b1855f09ee13ec01a80af1bbe078402880b30145011e01680ff027209a401480231bd616c419181f10eba1cf400081291b9e02448b3402d827209a401480231bd616c419181f10eba1cf43ab8761000200b46f3803500aa011c6ef82210b9a02bc1248095105e023c6eb804900cb0194103408f800204e413484f709f601340b480211b9e023c05840af804637ac2e68221000200d43ab87610272079c27a8de1052e375c057845108d6195c6f440af8b2a170c0b48292812b008c6f585cd0442018c6eb8049052e081c6f08065852a0a842118de480c7000401a80231bd613d4026808708d637a408a86511b9e114c6f64047800200d40288239008e021a02ac00109ea123c245804788d60c52016c13904d200a40118deb0b62011a011c001027209a427a846d1bce00b42db80231bb201146f88047864607c43ae87a10055011619e823c8047008c000824d0a4e063c045846f0b05008e0f38139000216e46ec84f508da379c2db802d049a01146f4812f08de049401185ef1bc2375c16285d90ba637c46ef8def06460a8a022c001008e16e46ec8dcf09ea11b46f381ad0abe136c24a84b1008a2dfc19e8844808f0004293812b0b05011600084f508da379c11e8c791be1008e097812b0525000e0b481151b9d00066e6802503ce008c6f0822903ae1d7439d8045008e37ac08380011bae093c02a8835000501566f0813903ce0a4c15b80038c9a37ba000cdcd0046378402280250452075c3ae873b0e7a04e41348527020e375c02a80631b9e043c85c80650002311c00181d1015d018e0908117132101560118de11b9a08a401281d70eba1cec0838dd7008e0114297852709de13ac23b84a9004a378411481d70eba1cec39e813904d2079c27a8dcf0526043c86a8065000205846ec8003028e02ba023cde1008a009411481d70eba1cec3ab87610ac6158429381071bae011c6f780631bbe08ec2ec80550432085c1af835d08b637941d080fb09ce13bc04a8dcf021e42e44c7899b0796263204ac0250452075c3ab8761008e37bc0318ddf047617643ae873b020e375c02a821906be158c2998095037603da07dc0fb1bc1011e114802503ae1d7439d81071bae046c6ef8047022e019208dc23b0a1504262858dee81f7009411481d70eae1d840318ddf047617642f786491bd9018e14c8c48808b37a432b8deb0236009411481d70eba1cec08380651bae011c6ef823b0bb2142c79d8def0c8e37b2011cdcd004a04e41ce80450436092c17382f50466075c6f58ddf0eba011c39d80631bd219440118ded0512373a031c109004a075c3ae873b0272018c6f685630ac2157c0328643020a37bc6eb84cb057a0d0c07d4109804a075c3ae873b027237cc3278ded00c70a246e7810d00c901161648dcd0ac615842af84f50a5e14c4299806305fe042426d8045045a087c6f58ddf03c2176411b914d055e0aac2f88f51087a375c0dc84d91bca11a42dd81050366379c6f88161130625f427f8068808b00942b1853303ae1d5c3ae87610e7604b46eb81b9008a04144b58769131d075e09c826903ad04266e68025027209a40f7810903af3bfc0f585b50b620c6c6f8823d1bd504266f487570eba1d8439d812d1bae01140848064825b0a5415982ad1bde173c6ef4063825a373c07f8dcd0ac614cc18a812709de13b40dc8dd7008a0244031822d0be237aa031c025027209a427a80630eba3bfc0eb85ab0896379a031c73d0e7602bc03181c303a22e6218ac5270b0507be6e6852f0a4e08b410f8deb1bbe17c42ec8418827314bc2938139077207bc10d83151b9a08b410f8deb1bbe17c42ec830109de10667b38472862b07bc10d83b902720c0410ec527025e160a0f7c1ef004a00a46e685b91bb107be1dc821d027213d40f784191bd6170418082fd049208cc14a8dcd1bbe07643b1875924820c6c18a89bf1b9d17062e080ff027208742da89851dfe0924119875d1b9a377c39d804700c9170609c812d1b9e07bc293827d1bda3e843104419849617c42f9830083df10641dc8139018e17046e7812d060209246e6824b03de37aa096c527025a160a0f7c3b9043a16d409c830105fa08cc40982951bbe29ac0f745c184fa1bac6f645b989ea13ec19d89ee8833149c2c243b982720e76293842d0b090b1619e85c0843b37c410e8138847b13e427a839c843b0cf4213852707821ba42c2413989ea378409c8df1067a17046f6827914ca37cc374868882733784063827704f2373c6f68139043608ac10e82291bd6377c6e681e10bb208f48b681690b720d7c1624139862a149c85c8138862b0c6c19187dd1bb104e627a84531bce21542da84f903de1d5c3ad87450fbe106436b86630fba0ee46ec83850a0204e46928de3082e0c546f2466386560cec6f188571bb1106627a84531bce) (ReplayFast.packedGroup 6 0xb60518115025a01940518729010604540618055005a1b3c365867300821a24058814510f102c62bb871d01ea20243e4921702922962032c0a3010602c408a80c300aa13f400580650d46117a032c6cb09fa1a240a686790d621ca41fc85770e161614810852d0a7a117c0a4875f00ca0c0c09182bb06c902c608a80b10016020c051802d0186015408b811b038604240b4d1091545046e0e183f50d961ca4344811b029a2a041ef86731dd5046e08d8a8107be19cc73f411b8cf221e208bc1150162020c05180c3005a015408b86b1149604260a68108822f028c08a80b10016020c06180550d96051439486b113f61a2443c4083822e0454041411780aa1c7408b8115014600b406180550e52046c2f98a8c8237070c8a3892317a5045e08a80c3023604540618117147904e62f4810e800f423c0039118825b135c0054129800e417a091c6791cb9046e0e181c51275045e0e78970822b399c051410fa3723cca084c71d129100260049042820f1d9c0e780fb838a290a07bc17b0bbe0d9207ac71d1f7d00b602a80c30aee00b436886b701ea344c339871d0dba203440487bd0f923f5c6ba80f717d2151436885690b0a41ac37f8d4120163c2455440f783862aa40e2801b13cd03d607a86d101861ac47338bc903862a2207ac0550186399c2bb86d10d6e19cc38e86dd101a1ef47eb80f50d62135c5f740f58da2070c26b8ab0818703d43948fe9018605aa07ac0c300aa00b4368856916b22cf451480f70dfe03ec5a5910901e903ee0168055167a030c5148371160648743dc8b6881ef00b40618fe9145103d68058aea818700b40618b3d0e521ac457286d11676015436584d70e3a1a245a1867122562bf42f490dd1dee1fcc2f8907b0c822d02061c0a30d621b2c0588689030a002c05180550d6e150c06189a115e5030e2a186b7018626848e840c38ce61ca42f9887902962dda058c4d7014502be0c28c7480ab01543658b7900aa1b2c0168a1f16dd02463168ee280ab15a402a809107f6028e36586d10775024602a86cb005a0244733801b012b07144fe40918d96399c5fe40638b7a16ec7c7405580aa018c394867509ae117a02ac08300aa00b4365808f83862ff2041c6b10ad241ac1be405580c6015401686cb157e020c3588a4c81071b2c3688ab30d6e1ca433a8fab1549018e36586fd00c63fa48108ac880c71bf48a386fd00c616bc0c2800b00aa051436586d10b0a1a241dd8f99210e0db40e180658be227ec7968e8480c71bf436586d10b0a0eec7cc805b839e070c4c04055805a1b2c69380550d622f5202ac6cb168a0154365802d1cce349a02ac1c3152901263388b42808f2be40c9404583a2074c3a8893309de2912020c5451e9d00e60e88a4c805b1b443658afa80572bd40e689668053183461981a28047183458e400388d6122a000c0011bb600a40018339048d000e0008ddb005200cc0018de10abe13e427a84fb1bd600ac6f380231b9e0d046f885b90672090c6ec85c50a0237b425a849718b634d411283211bbe378c1ae83168047008c00083391bb500ae0008ddb0b9600ac14584ac805713d40008ddb1e6200a423580410abe12cc14683391c0d00a60018de10002376c01580011bb60ce46e680031bc2157c27a85bf008a09140148df11e6e3e943b28215000e373c1468de7096a37646f684970a02316c69a82230642377c6f1835d03f100ae6f5802d051a00aa016cdeb005a00046ed83390a5e149c7038477008e0b140ff8df100723762023cde71b9e000c6f0855f1bda12d413d917e807337340008ddb0672381c6f380031bc208bc27a85010a523154653879f029208c43b08d951bbe0b340ec402d800637840008ddb06720a3c015c6531bd9008e0008ddb0072008c014c2452355008e0018de10002376c1478ded0ca637aa001c0011bb60a0c0008ddb00061f54000823f1bb5000e0008ddb1be2000c11f8001067e376a001c0011bb6000c6f585bf00b5000e6ec80011bb608fc6d68de70a02000c2998527032614bc29380030bc611dc6e684f5030e2b1a001c0011bb6000c19c8240800700041418dda8003000c6ec85b90001000e0118deb000204e40f3856309ee13ec2998029005637c40018dd7037201246f0802d0456042c0eb87570ec2011c6ef81e104720144059896b036619346f282b91bdd0126000821d0ac614cc00181b91bae00ac6f88001027215842af84fb0a5e14c40248ddf018637bc26c805505560ba48a68de50366018c19783a11fde2fe43148bfe80c700040618def005637c40118deb0ac615841ae83a10c960cf46f986e907750156028824909f213d410b916b05fe16343824049800209240018dd70052008c6f582210b9a01240eb87570ec20192023c5cd052d000e0f38139000200ac6f88047009a008c6f584f909ea0154001821b045608840418de11bbe0ab42d6916b0b1a0dac3454003805637c4000813903ce13e427a800304920cf416282930d1616540b440038052075c3ae87a10006379c000802b1be2008c6f585b1085e023c0b480631b9d023e0158df103ca378c18e833d116901560018de7000200ac6f8802f1b9e0154031c497058a37b202ac0090006379c0f38139000200ac6f880470052008c6f585b104d213ec217850f0f4208ac110875d1bc2377c0f880f50636)) (q (ReplayFast.packedGroup 6 0xae40e78a4a8647073c563432195e643dc18ec2b902c10c667e48b76862f06642bb82aa862b31a464b4307838a305217cc3dd07c62f8a103c367040d0b6e0e18c04859b28c40e48af285973f2469742c595e642c452542b98392071451842af855e35aa108d11101ce06fa05ac2110d4631cc8a686310c6e0ad405a42b78b460082159cf6b055f325c66a42ad8d8a1afc6e542ab8d861e3c92742a387b2470214cc37516850a5e7b287f4851f18ac5e0428b87a20f5466a42898bf20a4a142c71d15b10a0e5f781c31561053e147828b18160a0c6e1891b050a1ca46cd8b7f052e2b342a6828902ee3a946b08d85078a0e2c69a81d302c23e1c6d78ff500fa13bc0aa814f24210a5e14782850e520a5a142cdc5050a366c1418dc316fe0a8c566904b1a6a0a641b38d60853337141518acd0516302c14c83dd07ce361467d901918fd0a661518acd051e0a146cd82831b8637148258d350a861ae438788870bd20a62151c28f050a366c6e2870f0516302c14490e11ac2361485d83751a690a161418284822f1b4408b428f9fd22b3414b85870516302c7f48acd054633ec1c990e501c20a3a151c2831b860a2c60586b11b8a1c4c7f48acd05561b548728d8507e6325c6b0881721561e0c15142ab8516302c3588dc50c560a541418dc30e261c341558d851ee60fbc6b083e71dd10aae1458c0b0506370c3588dc50e2618ac14a870d1fd22b3464b83e1102e3ba43c183f31ac242ac151c7d31a6a0a661b98c5a851f0a640b0428b851605840e28b7e85070a3c1418acd0533073c5bf42839f96366c1458282852f366c0e88b7e822f06842039063022e3c6a147c161051717cc6d742899ee60dbc6c28d9b06e2316c1478dc305160a22147c54d1f5a3fa46e2870f20010a364088f62851715340bd86b10d4610347f0906b1b3606fc31385630b060dc406584cb0e3e14ec26d8c5b1b8211542f482e10fd50a2636b8285882a2dfc0e88ebd15990a0e0b081d316fd0a0623f8dc904fb073c0e1816109a63052088c0a10221059635c8f7f02ca205213dc3e30ded09e61d280c684eb184486042738af61b142ba827185e211fc63b873083d715142c88823022900d67c5856707e60604269800f1f4243dc276852b2046035c05c84b1006a10b409b41338636117a01bc54d03d500c601b80310265063e2a4818f03e909b627a847b1e91099621a843709a2003a0ddc3b103762c4a122c57923d908be1178e6c847f02dc098423d89ea15aa0fbc14d1fae3c8c8a44191876210a40dd823f0489062e0c8919b031506ee0dd83b105b607da0ddc265047a06ec1d88ae507c61c5c7644265a1de0ec45a3823f1f962a5a12fc14d0ae2092e9168fd6848f039c06f42338a9208ca122cfcb20422a3211fc1bb0762070c3959021179906ee20e83b10e56408459f872b076206ec87280e120423f2c546872b20420ec40e789ca8377109c7e5823d074e0ecc1d881ba83ef44ac57e41bba47a08fc3958fb70a8a43942c3852d0016469c89581bb0ad23fac122825303ee2d1c69e8c37028e0b2c73a42458e56408466041f784a60f847498eb50eea07dc09083f0847f288c54b8a7303321a5438b823e805f00bc291924683af09b40eb4241833208fa04fc25f234e027c0dc423f8d8a094c1f084571d9908f61d383b10e56408468a423b8e5643da119ce07046508de0a6814515b508ce3f78f8e83af075c119827d04e908ce71782731c6908c61188cbd07ba32ea118c3e107ce341a117c22904de39ba116d19b0ad507de13c826b1d7500ce01981f6845709cc73c42299cee39d413c8e6a844b184417b4223809e3caa060c0c10b0908867f0850b037d087e069914e843b05c43a942198fc2197210bc6b911723fea10ac1992121081e016836283ff3d6c1bf41f981a618ba0b2cf790dbd046e91d8f6a8187004c0b240b186f20dc405884131fbe0ddc1dd40b18a9a030c05885851f6e17cc38780d5177902c61bb80c306e20de408d80b101a9046e08d8bb917762edc5e1838b1769030e1bc8377077620f406185f300f644fc2a78fe90e1e0ddc1b891651fbe08540ff82071fd21c3c2a6807b02ee064c1bc837103f20f2c1ee8ccc842b337c67e8cd1165e42ec66141ff9fbe20f406185f300f644fc2a7837706e207fc103cce519b22cdc66490fd1a0507fe7f4870f18e2032c2a6807b06ee05dc0c984d306e207e42cd8b31198a42ec66940c38a9a07fc0618c7083ff0be42f9801b177907e61b88ccb0d360de48b28cdf118a20f40a18377197a03548648bb90a9e33820f8c4e30c1a028a0f7c553223907ae0bb8192817b02f47ed865883cb13942c341d98da20e820ebc26d1d363adc1388e42836715bc35c87150d2a069e33890091dcd04b620f872682470e6c132411b879217fc08d83d907ca2fa208dc8f517b5045e2988c98822b3a7c3fb920a8213183439086da8137026c07c40f58b6208b477f40e5944218b451740c3824e160a058c7230e3a33ba051c5590ab6380424f4083839e15dc36b871d0106138c87a860d015220343d59147093a127c240848301461c7436b80b11cb20c1c3108e5b075e2672058c0ff09560a04062828505163b7475f82691d420b641718353219d028e77886251ca5020e38e86bf148e451c605853f193e0dd45e740658d063e4a02ac4e901c9) (ReplayFast.packedGroup 6 0x3ebc2968fa0850b13748174283880a13a431b915f0a6a4232140c65d0fc21f8c3d68f790ffe12fa13ec40703421b4488b8faf0f9e14b42998fa1099905963eb880281071c8c38e8da6806b10340c086a309d641ac7f081bf0ac615a42678e410afe14ea00fc083006a007c7e58b8a803f09f4041801f029e18342b9803502ca2bcc87086b1171a45f42d086730531059601a8fcb01062e2c00f814f0c1a15cc01a871d05020dbc5a9816521f62e32140c083171600d45b0836f06ea2d4c8848b42817b17a41694083806a3f2c01a808321c209f4140814906ea0a3c0b0872f029200d41ba828f02c20ab404190e1003e053c14180bd05090a0e00f814f029200d41ba828f02c202a41568283085a0ba417c42838106007c0a7803521c20a3c30683a505050a3e00f85f31b76053c62a921d1a5d02f6271860d217e17a40e28c15051e02f2142c1c5173d0a0e0a781610152188406281c51c860b7c5d74281a1f6020a13ec36f0069020e01a8fcb04fa020c6c582810e261ac46c64281803e053c13e8d8b0c1a020c2ba80350d620dbc6c68d470d721a6c15781610152138c17b8d89050218ac16c83e70dea1b82140cce101e60d4a13ec0351f96007c0a7803501060a1437882ad003e053c01a836f05061bc413e828101e61aa2162c1990aea1834151ceaf035d0a163588dcb02920dd4631921d1a790a0e6b490bb06ea34ea041c28502c20a0c00f814f010600d416282a31f96304a162d1c5050b00d47e58285055f17cc6bf4285806a020c00f814f050a304c151c71302360dbc5f142858106007c2f9814f0de20ab42ba86c51b76183436f827f9eda4722041c0351f96020a0b3c0ad0c22094c167827f0eda1dbc3c487ab210a0a8a041c01f02ce05840418283838a2fba041c3070e5e1ca40e2808283570fe45ec4167806a17cc7338dbc806b00d40b38b8b0e5641120b3c03505061ac45c6801f029e06ac0b081670c2e403c5c24283806a2bcc18e81ab8be6059e5bb8035803e053c0b38161015200d40d58f73133e0684358857509c60a0c56c828515b62a8c30686b90d360bdc56990f115020b6431583e70dea1972141cc7f02cf007c01a81ab0342059c35884d30c7e07fc1f78f130a5a1b540658f73133e053c2f985831b7a136c0a4916f050633fc62f8c6f1acd0a0e81787b1103218146dd421d8c2239520d5c1ab074e00d20ffd101220d06ae01a81ff1496471456c81ab21522b640d58adb0d72292c0a485f314b217a483b8c6b110e2a4c1f48367154506ae39481aa83ff31fc0e181b58be630120d5c3a3029207fa01ac1b5006a1ac40d5872b2042087201ac03503561cac14183211495087638b8dbc806b0b140da81ab003e053c1418a4b043a00d2141cc7f055e06aa0dac1ab0e560a0c8108d7f0e5640845638199003e053c2ba8c7f1f6e14b439590210d62134c882863f1b6a31b426d872b0af211fc16586c50c5237ec3e287af102a06d2165c72b21b10a0e0d582c505061cac00f814f0aea0b2c525831906432b4c887831c863315f423f84dd043a2b6c362862904f60b6e40a88190f8a1ec48f3421d9f761c9c8e18aa30786087454042cb98fe0abe39585af05b506ae15782cb03550abe1af871d0355081e26f87d68357081c358801f029e15d40d58ab115b22b6c0cc811b0af643d4551880303020fcc7c181bf192e2a0407987cd15a509f608d90f51eda0aba0d5c2070d620c640d58d8b1ad2372c30385e9029231820d5c01f029e09f463f86b90af6007c0a7857509a60c846c486950c1a1f340d582f68643007c0a78281833215ec2ba811b0f9a359a13ec6b10aea3634140860d03321afc13e86df1b9236f440184dd11b21eb43eb81cf0a3618b40b084bd072613bc06591868633081c358801f029e3e2c0ca81cf02c2134c7de85f3057215d46de857b06321f346c443198aea15ec87a88031f06325c3e68cfe857317cc6dd4207840e2b645588a4b003e053c87a88031f06472456d8729057205842d78ac6840f007c0a781c317de304c18c8c15040e046c5f143198386073c0b087290b5e3012162c19703322fba103c1c3040e0b1217cc14f0c42031484942cd87ce166a159c0cb229d007e00f870f1fd2007c38790f702c20c6415982f905990c6601a8285247a0d02166cb8b0e2e2e3491e82cc85f3007c387906885971ac415642b38e3a007a156c71d0e2e372a01ac71715b5007e00f8fc9006a0ab48708c04855b3f245bb80351f92007c1598fa30a5a3e8415642b39f92301201acfc9006a45948e28b76806b3f245bb8fc903862b1a00fc01f006905a62148e8a806b3f246bf401f83fa3f245bb8fc9158e0acc395801f018e0ebc63f81691f9236f4165904b217635a40e1803518250ace7e490f7055905a639486411cce1ac400f90f702c20acc1d983af005a0d8c69782cd06be073c0b48a4a85672ebc0e48a6c803f07f418c8fc9003e08ec156c32302c1007e1908fc904d20e141df82ad065e10841b38343003e372c7b58d68803f36f47b582b31546073c816816105f2038400f432f855a161c87b84e502c20cbc0e78ad8865f1b0440181cf1f062b4c1788ada86431ac439483210e521ac487b832f02c10d7e60981c315b10d7636084bb0c050d4e1c98c70868720547bc86c11b750d0615c8a4a858b0b141b38bd2865f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f60be8d05078e363a201c3c5079a26da1f2c1c717d50f4e0e3897a86970d2c0e383cd12dd0d2e1e98972866b071c52043339c0e0d2a0adc307080e068436884f502b63f140a983e4861b113c7e842c79d4a1cb20ecc333066a482a0adc4f503421b442b584870912101c508830f0a8a056c16380211f8e015c795869d0d06111a0a9c40303421b441878a1108063ddc0d0854509ea1b440ec856b02b61224163907f02a60c32226c4a51d3d112e0d08e90861b0c347f241d9a24a076221fc4dd08fe224c850849883b310147a981d882b7056c224443d89ea1904220906d09d619fc04c91628817082c20586a306ca0da489186671e963d3a0a0c151028110de2f18e1a886b10340c085f31fc2133c0df442f82f610b62048210884711ec89e8292808f05dc7c38046884305dc783441da28e058220cc0e72005104e30687a71ef212641fdd1f502110fd64c690bb13110fc617a8f6e87df103c1778f0e842b15dc10a425d85ae46c206ccaf901b1055e0ab8448834b0694010825d03b1060e27a818287cb004c78b42b7887e0ca2073c15102ae039a0bec3d502f9038e0bb8f8703421b3407191950ad60adc24642bf83c2078c15f43df9a3a3ccc69f43b98bf61872101c1d104050d7e1b583770822409c88880dd024a049c8b7835f03be38321cec0dd06bf05dc7c384d3001e0d7a1cdc33b006d0dfe2bc908286e7319c2c1435f95f200840aa803686a70d4c6a583c719b10d4e1e683c519c9038e0718826852f0f5438d82d7052d0d0e0e8893e84331384314849304310a5e14b841a8683071c4c043318a5e3ca2197c1d312990c960e8894a8647073c50c432183a607444a6417d8796338a0afc4ed1bf103be2048f88806313f45278ad10e42134c80c860d15ae18fc54284dd0c5a0b5c91c865d01961f8c565885901de13bc0be8e830062057a18ed0c50a0d0c6619881d686131e5420d4307881a0ea418442f985ea0e0216dc4e520350b4e20780892222003c1234089881e02240798539037d0b16295852d1f2d0abe1578f948583101c78d42b9a0c60abe20385391f8d0a8620381a107410a7e16b82e11725094612882c08533275c1e389b48517103c108420383a6080a12ac1d103a6252a101c1c7126507fe2068f70836b183432d40ef9ef21e9c30681090a022002074c0e901de0082041c54d081a41ac7f08c710be6158c2678f8080d711fc26e85750c5615ec0cc8c970d8a0b6a02cc299003e020c03580591202153460f81c7040645940a7854d0e4618fc0ff825505ae06d4813828b0e5a17cc2c18127024a048401b8e45089a3b2c24b86eb1db10a2e2c481271dbd09566818cff17820a2c4bf859a840745940a7854d0e463eb410184d317822f8c60982d7079a183420d91b10f261e5c4f0877f0f92009c1bb8b9e840715347d69165029e080c14f8ea5055e0b5c39182a11a8e362c12a8d8885430b5c39183c708361e4c3ca87970efe3de43e482a0855f0b5c8b2814f0e4601ec01b837702860abc6a38d8b1a320ace1e6860d0ce646c2157c2d70e460f1c20d87930f2a1dfc3c487490eee3de40d18d69124a249c69d869900090a8639183c7034635a40138c60853f0b5c3918be31826303c12ac3cd0c1a137431688950835080e2a68fad22ca053c3918cff1782340426e8ea50162338461782e102df17a4014405980d60a64041801f1202071c2a6872306e205bc2f985831df217c426d84e90c7e07fc67a82d70cbe3b4c3f681270f36398c6fb836b00b23ac4150841a82df45940a783711fbe0abc12a88090f92080c269836b02dd080e1b89165029e3f7c157829f04050abe7b9836b173e304c90e8bd2853f0b5c8b2814f0e460954401880f0f5a1e6c20d83c3078e2fbc6c482b318e109567ef9165029e0ae439190f50b260dac68c42038e4634046178cff17820b842f484dd1ee600a4670406b853201ac7bb8083003e240439180d5036901ae04182991202071c8b2814f040601ac5f78c450df6134c17085e91b1a362423f84dd0d5901ae8b2814f0aea066403581b50df6182c1e185f30e46106c3c98f831e7a36f2035d165029e0b241708b9f117e22f437d84d301c201ac6318c5f040b136c1384203838e06d4098c07b05de05dc0708037037204c41bb819d229505ce01a858282df2e7c4f08564804f080c7ec8fa8800b06641e683051e223c641928f0b06a20e1c0b781730aa61b1c36485b5040a09540d780270009087e34a835a81070a6400f80831b521a5438b829f19da3e140b08319029e07145fd82af207e20646ca87b1201e087c6d042af87860f847af8d74853f0a642a6801f010636a414f8bfb1eee160c6ba84db03320c640a7857504e236848078d94853f007c0418da90e2e0aba041c0831fbe0a62041c299003e3af414c801f05a62fec6d380831d4a35d40cc86bf05f233b4183816105b213246a983d90632053c27180a921ea0b14401880d1016050c3c487410a1200dc1c686e100be0a7c08e43199f923652183c6bf033215dc8b284d3029e368426e90f502cb18b40b242f9803e0a641698bfb1d4a05dc4828903081e08441dd817702aa07046ca42d3803e020c157c0d523890a6614c82af03a62b1c2f98160859703cc88d8f1c855f074414c42ad876a031a14cc01f157a073c7c2816084e31b142bd8270851f) (ReplayFast.packedGroup 6 0x1a542a283410be6403c1e9897312fa15d41e890751126145440b881d0f921e6c35786b3083619b43298f8f087210fa1a0c0350252074c197844f06822f748f886950e460f446008c0320ea224c2908515102e20743e487830f361abc3599159083619b47968201059201ec00843418252074c4bc432f800a15147d681d3025204ee4c185f3181104a600286cd006a151427a86871fd205dc0d08f731ebe209c75291830ad61d440db809d00ae123425286e91f1d015e27a85970b46167c353853b00ae26b4763403583a2001401a8681025204ec0e381d30ea2136c19783410406290452384e9033215d41388a488683001401a86810252074c197875109b604ec20985f3201e251449f8341128d104e00280350d021d4409481d3065e136c09d894309a62b0c555834115890cbe2a28f911f42250a14bc7a9093904ee00283ab006904a6002903303a625342f98aca806b04a401a85f3040500d60e881290be600d409d8297065e074c3a8900f128a24fc4a384db068315d42094297a066001209dc723025217cc01a800502760cbc34a81d3201e3dcc4a28947127a0f4414b8f011272032c80b412983a204a209dc725022d04a609481c7148904a601a812909a61d4426d813b15862b142ba83411556104e0cc8270868340647b98a7b052e2a7209dc0050a8a3eb4565412983a6250a01ac005121e151427a83410c8213ac22185e11f22110433f80090252003433e86e7095e11ec0108487027600d21a0c1d3202607444a14043a02a0df201ac5a908ba175423840118a8a3e3c08a8f350b7a093a002c415000a451c3878011006a1cb402185f301aa020c6034043a28e10543968035000a05ec8c186450022074c4258341007305ec150840d042100d600891470e1e001420a872d0086035401c86a30a8a13d40c084350a7500460028011082a3f9c01a440b86e225aa01acb07006a010c1f7c5f302a5010e1018035a28e00142a284f5082a060401a872d086a274201ac0050302451c3a880110a8a13d420a872d20d610343518fe1006a067c0ce81bf204614ec26384f100ae3d0407c804308160e0a163c4dd058d0ade2b782b684bb15cc12e416587b605920adc6c502b50f962af84c28543020c26440f78ade03da0ddc6d1054103d61d981ba81831c940604025804a03d208fc11f0a450e2e2b8850486ab007c5b641578a92055a192c57309410c2638b8a14858f1c8491c42b78e3e151a132c56f14dd097638a855c82cb1afc7dc415b87ba21f2075c26501d503de38f8fb2810f15041aa404582962972002d1470e1e10540028045245203546038005082a451c387804501aa48a45ee8087000a004420a91470e1e011406a922907ca0f141c58bcd06ee2e94796866d021d021e0028415228e1c3c02280d52452054a022c0050022074c2aa81c7130225d41e2838b03a225c40ad82c7072e006e1bb896a800b00442a28415003605dc8c18005202648a48ea81590775001600881d3003605dc8c18645228e1c3c20a872d010e01144f1884b109221344f889d30d320b4c1e290951382106c3c987950efe1e243a48777000a2c2450340458036191420a91470e5a021c00881d302ee460c387875109b615dc0228fc9201e03dc4eb89dd13be27140cc860d11b219cc289851d21fd03de2bb80f703321afc1e2838b106627344e782d321ea05944d940f7906e27ac4e382d30c1a19cc201825d136d011600d8645082a451c39680870022074c4ed89e913960f141c5401b83a2011400d92291591011620a914700361cb4914801103a22a740e885770ea213a400792292026451c38784db0a8a1a6455581990d7e0f1402287c915862b1423f90f511b2104c40185130f2a1f5c79386b2808b0f143cb880908363ff40d182d710ce29f41f78a568037074c19287730022074c8a3870f0ea2136c20a85770e5a074449f893d103e0f144a18fc9201e010c4a2894705a611fc23a84130611004615b801b008a451c3a8854509ea1054809922909d21cb436886a3243e10047c080f70bb611840088601073215aa15bc01b1ee6074c1a0801b008a3dcc0e991470e1e1d4426d8415160e0b1c396921f0c4e0dc43f3896a82b7252c5838932808b451c387801b1ee60114914841501aa054e0e88a44808b006c7b981d3056e006c7b981d3160e056a00dc415008a054c22884572452006c603445783a60d02228c04502a6451c387841508a2035401c445183a60ade4c081c312950116022845723e2074c0a9845102f248a458385770ea2136c27e8c0118062f34306847f0ce6164c90e880d10121eac3bc849f093206b405682b688af074c2bb8153008a114420a91470e5a2c1c387875109b60f4c2aa86990c1a0b1c08490ff1006203440485150f5a1eac3e489790aca145c807896b0bc625f423f88070932189c316843912de3c347ea4451960e113e8b28fc912f10b1e3368673174a25c2022c153160e01120adc1d11265054e8a38415058e451c27a841502a6112c3964153a28e1d442a2922b09da1cb40ad8152874317a462b41538da206847b981531f5e101c0de912502fe026c1d04179867a2e92043c1591fa2451c3a8854509ea05dc01b918308d60ddc043801502f20134222c70101bd054e27a844b1ee6054a04cc0990889111e2f083491f210b564f982d519c9)) (q (ReplayFast.packedGroup 6 0x41cc15b8143006e01cc14c813305ae183466f429987860f3406b860d119503ae06c867100ba03ac14c89c5072e07fe1bb898a81d71c7c338853f0d32100c09982b705ae26da06cc1d1036a03ac19a80d9147d03ae0e880eb05ae07fa075c0eb14e90a7e34c82b7155507fe26981d10e3e19c42b8853f09e607fc54c8a751542066407b83c7055615e44068a6118461ef446c847d0a060b0c54f41ff8e3e19c429f869902660adc1e68a76836b24f406c893e803700c401a81d10ce2074c2b8805d003606d4752836b12e245941b88bcf172a04247e08564836b487c313871f0ce214fc20a80471ee628ec16b81ff148e04244068809101629143de87c90a1213bc2818565036a10e451b85e321ad07fe7b98fc91489011e49d83071265006e0e8805d008e3a9400d916504fa07fc1688377053d0b4616b8bb484fb19c45ef8bc7021220243e4856506ee2e5a0ffc71f0ce214fc1328133079a18345df401b80ba07440238ea50e3e19c429f896f12e60d2c4b8813305a2006a023c71f0ce214fc023827d147628fc1e69036808f24f449c83cd08ea04ca018c1d3006a0174018804705aa0bbc0ff803500ba0c4440687bd09aa050c1b58ff51a650c4638f867106d60f7a177c36b13a90b56018803503a219c40e985710a7e13cc4a68071150a2ad426981990d7e03dc1e38ad7100620342bc878906fe1e8c3de924f0f2211f42818a71058713b405d8c9a808f1c7c33885710a7e017420a809106a610442a682c30d3204cc83982b705aa050c5f988f111e6444402342c393ca2f9c68888df204e44441ce4031882a1cb47f484150e5a00d40e881d3129a43dc01841ff86d62f5a0abd0ed073904ce7fc900481d729dc06cc699056d02460e890bd056e2ad2038c1d1149d01760e3800503a601c4391805908b200842f4869900ba074404886991fbe03642f98c5906e2357a06cd0cd06e2266a048c091149e282c5224091812217cc54e901515950246099901512990176038800500b23f5c7ba88090e46008434c84590bd205340e9809100ba03648b280eb06e22e842c98b9c81d72f942c98bde81b325ac1b8897280bb0c6c20a805d07763dcc752843b1abd017618d841507763dcc752805c81230c6c002868900b21c8c33b814d082a002c745838306fa0eec1e0872d080239fc048820305ea105c73d4091882a1c8c18d80050d12016433b814d00163a2c39683bb03fe0df2038c0050e321a54010805880bb2864866839e806b001402c40218ae2053452e4005838e074c02e802101d6001401a8e5f00e202440cc80d90be627342ba8751201e136c13889ce81b300d40028e5f0042074c5e680d909a6272a06cc035000a397c0e9805d00421d4426d80eb00e202440cc8d2b0aea09c46964091938e17cc68a40719cbe45947e489ca80bb001401a8e5f004201742f98fe90e4a074c4ea405d8042001401a8e5f1fd21c946994021838e024434a8719006a074c02e906d0be60d6c010819902b63cf41e5881d0ea23f24807879b09b6003c20d82e100e20dc44c3882f085e25aa038c19913ba09cc4ef402181221a5438c835b006a01742f9906d03a603ac0028e5f082a20e44ba8837136e05dc10887511f92403c20484db13d627b44eb919908fe0544073841303720fd40cf8071004101760e980910d2a1c6401a835b01b201740cc815b1e7a0f2c40e879b08360b840ab8bdd06e22e6a0abc75109b605dc8c191d702ae47c41618fbd06e230b2161c1991ab209cc6ad415793b6210441f84191375017606c81d301d62fac04886950e320d6c37880eb000a00d472f81772306475c0a889e923e207ec02e8fbd19b9017634a871906b61bc420a81570c160f0c20a86f10d2a1c641ad815701c205dc7c3918311ce35ec6be802120ea0dec22a805c82af1044462854e827720e441b8211136d036604886950e320d6c0e980eb006a00148b2815707a603640cc815b089e05dc4ed883f085a26ea06cd16513d102460e380eb006a00142a281d301b217cc09d87230be641b472f8fe902ee1c943a8900f13e6214442984db142602441b8899b0bd246dc21689c28123214c42889f302ee10548cc89e502a2023418283c5012204a607381b9033e3d04010805d06f5024650989c3082218fc04840d983a6001401a812901b23f7c60440d9806a00147f4872501b2134c50440d9806a1d4426d80051fd21c9439180eb09e203647de83711b0636e467c8c59028317a48db40d9806a05dc3a884f11f0e003c8c191d702a2050c0028fe90e4a1e442ba80eb1cbe10540a0878d01c2182c0ca83c301b21de448b8d831abe319c0108f0b06f619b4177820d0021036600787230f2e1d2c20d81af0592029416180d88283003c20a8411122e153a094c1d3025104ee7d689828253001401a91651fd21c9450440eb838e1c8c09d869506b600d4197817b0a8a13d421986a5000a110c2f9906d03a6050418881290d9a20ac416896f087a25ec075897d08fe137420584138bd2104a219c1c70276074c01a832f0252113c3a8843323e225e2219c4db06e23cb46018c01173611fc209c2e10d590d6e16b835b07aa401a1e9c5450866003c4108f8f0dce456a09dc1d3065e001409481c71e9a04ea075c4e70b5218cc075432f838e0cba1a0c9710be62f32197c03502521c8c0e9832f089e) (ReplayFast.packedGroup 6 0xd400d83ee808f00d4101801b8af6017400280470a9a160c02c84f30ae2006c03985f309a6459403a81990d8a3cf41e58815184a1f140ed838d086217dc0498f3d103a1e6c40b87c9079614fc34a87190d660d6c641918f0bce1794048407589b634546be8d7b06ee11fc2098c4280e70174023854d0b06136c00280590036074c03a82950ae214fc27987190af601cc0cc86c51e7a0f2c4438815102e20742f385e5184a1f143e4879b03b60e3421885f70126320c8c780918cde1dac12c40738a9a160c26d89c713d2403c7e4837713da27ac039898c80eb14fc03a86c507961a5438c835b110e26cc2f4842480eb271c4db83d5017a0ddc4c6407388fe104a00dc01b008e1a5438c805d1ebe209c1e180cb00e617cc2699165075634ac7808d2c80e71054002805d008e05dc7b988271eee074c2a680591ebe0f0c03980cb0a7e160c26d8075201e3f241bb8091017a0b842f48069137902464ca859b132501d620a800500ba011c0bb8f73104e3ddc0e9854d1ebe0f0c039858309b626ec05e8377132101ce4e5900f01864662023c00500b215c40e981d1008e01cc2f98aab1e7a20743cd83cb00ba2a3438c801b231e0ab2039c943127e152c8078fc90332160c4a382051289011e0e881d30036017402385f307562a32023c3ab127500d601a804700363f7c2f9800500b214fc02e8d3306ee0eac62c8d8306d6357c1e280ea808f00d400d804700e61c942d78152808f00d400d805d0be601d402387250d96390438390f70b0e136c0e88ac3153a2a3453d8167055901d601a801b0be601cc47b81d1155501ce01a80478be607445654035803600d40238fdf03a601d403981d100361c1c499407580364054101407380ea074c0028059003601740e8853f0d961c9420a893908ea24ec49e83c70e4604cc33686ef076a0a1c4a180c700e6190481c407583a60d0a039ce490676114c1f64047806a0174002832100b214fc0e989f313aa0dac4f283c501d60ddc4cd4035803601740e980351fbe0eac4ea403583a2074c00d820311ee2532013c53f0ce20c7200dc02700361bc40394027804e04e412a80278036001430d80588037071c03a8047003600d402e8415004e02c405c8bd517e202441b58be4812314fc1e2809101d71c8c0be40b98df63af2058c0350a7e074c00d8075004e011c02e89d31432213c42589f1130205dc1b587230516278c0aa837703821a641e289992366055c359402780ea011c00d805d004e04ec058808301d502c602e801b008e01d401380b117aa2f0c1e48be505ae1c8c05c40b180ea129c2f984d300ea4594023801b006a14fc02e8d81016234c41bb8db11b6e315c26e8140816302c466b8c31078a05f67d481579e5e3ff209dc415182e34fc682817d0e5a0ddc16b858906be3192013c05d03a6006c023807513a628644f88981138242541e382a10e46278c20d87930f2e1dfc3e4802706ee266203ac075003604e60e885f3159101d600d8254808f071c023801b03a600d429f805d027201d47bb8981182e2f545f291650506303460884dd01221a6439185e905c23fc430883a9018d01d602e801b008e04e4391807482733dcc075c36b17a901d6023801b03a6017420a80751d4a2f545e18be5079a0b5c05cc41b0f261e5c3bf87c9004e02461bb8ba080eb286460b892d1a7e055c8134047838e006c0e9841503a22b744a58a4d0f9e3ebc80c8f7309a6101c14787230c4e14dc5418ad5222e2b3c16b80cb0b162b2421b83808037071c00d40319ef203da00dc71f006a074c29f805d003600c4023854d00ea05ec04880eb055645941b8871f06d60a0c90f8bcf172a2f44313860d09ba11fc3f24091882a3a947f340758e3e017403a91650df609f434c8265056e1f64306860f179e0ea45d540758e3e017403a897312e21a6413282b712ea183c1d4896c80eb0a5438f86710a7e103c7528075012203dc40487c9200a15940ff89c48123153480585830ace31c40bb871f13ae271c09d869904ca0ddc0aa81c10d42182401b84f1087244e425a40478062006c01a81d10ce2074c02e8091008e3ef451e82150e3e0da41d48a371472128c2b240478e3e105449d804706d224fc09c893481231c7c04880b9147e1a6413286a10c1210e4306860f148e057c51c40b9881e4064070918709de0a7c54e40918e3e24ec49e81b5075209943078936806300c4039c4151d7901c630682648063006c01a81d103a6253403890191f7a024200dc71f006a074c02e8031003601cc05c854d054205ec14c82ab855625240a1836b032601f45e642ab86d62f2214cc03503a600c400d807301720a8402e80eb86d625c205cc03503a600c400d807303a219c402e80eb017228f410aca4101ee20243e4856506d228da05cc6a303a21c7c33885710a7e060420684d32046003c835924b037e035c2b185670be610d4065853b0afe02e453d8ac3058e2b1205cc0b90962174425940eb8d46074438f8671127624cc49c893f030210341e3821506060d9406cc369044101ce38f86710a7e017406c80eb22ca01cc1e4827d02661a6415b82d7177101ce8b2854d0ae2017426980730e3e19c420a82991292043c0a185e91fea10841bb8c3c8533332c6a28d431a0e18b426e860d06ee47ac2f48c3880e7134c00791650e3e19c429f869904ca))) (q (q (ReplayFast.packedGroup 6 0x5dc8c1854d0b06136c7e586d7000a011c025819907c2325c05e88150e92034c807922b1b22475c2ba8143035e134c05489f481a70dc4625404b9ae6403c6b740478a9a160c26d8005008e45942f98d6f00d63642023c62b069a001409c81990d8a0f8464b806b102a206461287710a12011c02589f51f9227da025c0bd0c560b6406981f920760864152804b0bce185414e82088273279c6b782d901a63f241b88d71188217a42c5411382ee460c2a68583000a409c20891e102ae032c386900b22223d742a7819506f603a407c8141009a42240a181131a46354485d8d72822718ac34a84db000a13043a381130d8a0f840358e15027227dc27589f482731d542a88c9c822735046b783e71f92166c6b8405d9f960014694805d00b203c605c8fd70cee3c943f9921706e2314202ecfcb000a33c42a6858302ee13d48c180f11b32403c352922906e218fc6d289ff05fe314402e862d05b217a476940f19af224344858d2919e205dc81384111aae1c3488883d9060a0c4c0748ee30c5a369204ec021197d015e7b9882703421b341878f5f0a9a160c0bb8fcb000a02e427a9183047a06dc04e8057091a13ac6cc40b1876602c40028a8b1582290c34a83ad027603c40108abc81e310242a2858522221ba489040b1800a02c41d98a4281630ecc0028a7915162b0434a803515521b141f08ecd102a3c947eb8abd156e403c9148fc91576250455c80d3016100d67b9837c803b031c01a801c81231afc64f406982ee460c2174035812203c4034811306de29045268a3d006a20343de820282270ba47de836f200603bc0798195027244a400f800b0d12056c2b88a951296053485a8fd71cf61efc08990b282b715dc35c815b1522309c4018f8320c9056e29f8fe282730dbc09c8a9680d300140348ebd148501a6002818100d224244838dab1a4e2afc34a842f0042460c6d340699d7a00145548a8b006a20343de8fd700d1055627181f1054503c604883a507fa00147b98bcb17fa2ffc35c86950ce6055440188091f061f24379862702ba03c4105815a82bb0b9c0add21717310246048815d05d207f40ad817d036a15dc35c819f003e14fc6138fe310062a1c8578a88836b2acc55290bb1529067e1fb9111224e19b48a286b902aa200c7c186f30c4e06d40e08f6b033e2a220e0d065154106d61fb90f101e644ca0cfd0bb20ca2aac8078aae82fb0fdc8888add154e2ad454b857703321afc18290bd004200d4856801f10061464893877f0f120d5c5659099239a0e3c100900f0c7209420aec0910775055e00288e311ae42ec46841558aee3d820a9c00502a5024604883a51d79046e40681430f5648147e84091874a00145608a9b0d362a2c0108069a3de2af200ec069003a0dbc75e40759af200146d58035101a1ef47eb91ef1b51007603a8005003a2a2c51e8a7315122a5c54a8f8b07c206740be81550185007603a811b01223e2c0c083f3033e06740df8139003a2acc54186c507c208547fd41558cda449c00f401d8aee19cc7b08803101a3e0c3de86051fae007c2a2815d0ea2449c00e91cd04ce18ac53b82f1084e29fc27280e9201e07ac211413995ba2ad4339803510121f2490b836d14b5046e0028aa9157e29e40e08ac080eb001408d8f7300ea0dbc5e5407586de3dcc0028bbb17fe00147b9807517f9046e08d8f731479046e7b98091949a293c51d80758aee19cc7b088031f0618ac302406980ea055408d806902ae0fac0488be5036a2f52048c091027106d685d81b517e1055e60b8be7178a2f5c5f9857721b606640ab406983a61a5403481ff1a1e32ec6838ecd102a3de487a8d0883ff1a540ff8d4919ae3b3410ac8151e4a080e8948fd7003d07fe2bb86731ec2200c4048f830f92181490b862b06f230a2034c1db046207fc6639129003e14fc0348379186907fe0618671038d076e34a81d083a7074c6a58d111ada19cc01a88090f92485c1bc8c3e83a7074c69f8d1d0d7e15dc34c9129003e477c29f894911fa050c69985e9006e020461b41d38d32074601081c7a252007a08dc0750235056e51f8a4f147a42ec520411b82b6046c54c8a75150e2a940e0c3e1036b19cc061411b836a2a2454a811b151e3f2454641b5a176450c5598a7707ce030a0beca8913462a520adcadd150a2a9c55a8a970aee06641ec81578ce649320aacebd0275054e5ed8be917fe42ec5e54141999a336c0ad8cbe827700145548a8b153642ec5604075874a01d2048cfc901222ef41f38bdc827315dc35c902d018620543398f7921e62f3a048cfc9180e030c3398bcc80eb01d40488f5f078647bc00291a10b3a02e40618da70042349a061c577042d02e600291a11a5200846d440b19832453a049c60d157101d60028bdb17762ff45ff8075179502460028abf151629e454d8ac100eb15dc33983e7117240aa039c181081a1a8c8ba40698d2a40fc60d8fa880c706540d7405d80c617b2023c6c904ae0e3201ac5771f7d00160e38004803715c42ba814e800b00d4023805d0036074c1a08377008e01d401a85f300ba006c0e983411e5a2e6c1b580470a9a160c03a84e909b6001402c853f006a006c170807300d22f8203ac0350036011c0e9805d06820ddc02e80350036011c0e9834112d601cc1b5897280e700d41e8800500b214fc0754047808e) (ReplayFast.packedGroup 6 0xedc374920b1d3e050c21c81c513ee1f6c30882970e99038e06a80051f9207144fa40b9a2b61bac16d40578e5a3fa40cf404b8c1e18446ce4001808e003400280570a9a012c2c1805909b602e40008bcb17ee053429f8677014702b40fb86110f750006006804700ae02e4051800102ee3e1c2a685831fd209a41db86e31ee6209c0d08f07024e048401ec0951e0600f48de822c800309a4062806b0001001e0cc8140800315342c18fe904d20edc37186eb1ebe3ddc413839505fa001c0db80011ba209bc6e9406b800a01aa05cc04b00b200147e483ff1a3d001e7f48269000a0edc3758f5f1eee209c1ca82bd05fa04ec0038e551c8a09bc71d40a384d20f02035c0a7015a27da025c54d04d2001427a91ef009645940fd922917ea05dc8c191d502a2038c1db404ba3de09a41998751228e001403580c500962f2c4bb8bf7014e18444bb82df04d21ba4375920b1d3e395c7218e33063e0c047258371031a04fc5fa866908c63bca025c269018a47bc199914700960bf404ac269076e1bac7af839503ad01ae8f78751228e09a40028fc900d62fd2025cf77009501ae27a83b70dd211344674057800a290c1348035076d011e006804700ad0176308849c808f011c035805c80eb184c72c406b82d23f2c894801f032e07140fb8075143245946e3405d952e011c02e8847003e0e9c05c405d952e011c56e91290129015e0068057152e2f5c0028d2921c2028a02bc00d00ba015c035801f01723f2c03a8d8f06de43f46b640b9829a15c455a8fd7033225243df81f715ba1d3c56881af0476029c4a640a384d23f2c1df406b80ae151402e82691f6e0efa031c0a32291017602b806b00c6017404ac01f00eb19e40a684d51eea2024772406b9f96267c5274063982e438456e405da252015e0028ac1000a2ffc02b807500ba01ac031805880eb001403a80579ee6015c8f780b8801b00340e1800d012a031c1d98047017a071400280d5038e07467e489f4838f065c00280d513ce27dc2ba81c1828206d64fc900f13e9026627a8098833f001406a81c5128103a621e81510bc10256006809501d2003489481c5033e429c1ff801e834f1ae434a853f0ce223f41bc832c833f201400f417d952a15dc35c86952252069c00f40278ae2009a074c00d01d205a689881c513a903a6006809502d205f4894836f003e03a40cf9165003e053426a853f1e4a3dd43f988090f8e164c6b2419fa19a00820bec1c5001905a604a8add14e244a400f823712920e9455a4095812a00140aec0d5038a272204ac005008e1cb404a8577228e01640a6802682b7451c02c409581aa02520abc6290509054e0e289d8813b001404a4047800a03548bb400d813a003400ec3b3018d003600e8005001a431c0028046801b0274006801c822715c42798f250f8a0e2c23e909a801b003407880050be62fd2006c113000a3d0c7b9800d09a617cc8098d99000a36442ba8d6f033205046c9400d800a126c0c28f431ee6151427a8181000a054c352800d039e27dc4ff89e70aea06640a0900f13f10036221890f0c3217847c88157001a3f0a0abc44109d6414a0a9c005039e27d2089c059022617cc07680051b31044e076811282831374138413b8c5618a467541398ea204542c791bc822700140e789fe81e30014069c1cf12ed02be00281cf13cd027600e809d015e034c5ea811317ad034e0a280af030a44a4005868913c205a2057c0d301e234fc0578f731f16346c0ca9129003e15c4698854b1f92403c2c18d37040a34e2094d2031f9903c62bb80d301e23dcc894801f028e009c4a48d1c81e3034c07841138aee44a400f8147004d03c69018fcd038d034e06981130be603c4191409b84b6026a089cdbf01e344a400f80ed8d2a1e72074d0e703a1034e0a281852252007c00586890cf205a2058c18522a9027600e809d000a2f2c5fe904b17fd02767a18f730775011e0e789c8803b0074063800501623f2c023809d17fe02f47e5800517d206642a6858309b62fd48078fc917f209cc5fb40bd875a031a04ec0c7075a012c02c80c7075a3f2c03185710a9a160c26d8fcb000a0ffc68981991a3e403c7e48d2304e23482031c00501e234a2025c17723063f2c002806b00c6012c04e80bd217603a205ecd51201e3532031c177230615342c184db000a02f40318d131a3e06647e482731a4102f625c800f0c523ef4801842f019620ec26083710fc2285c45b40638972003c314869502ee460c2a6858309b600140ab821107861be440a8749017a35bc03185f313cd02f60028199217635347e482731a9d018e0bb80051ade3f248cc8d710286039c2ba80a900c606e204ec4092006444407980ed001e23fc6d9406b82ee460c002890b121a01a46cc919902a204a2023cfcb0a9a031c002804717762ffc1d68be902a60f842c1837109b602f45cc4047818e0eb402e804700b23f2c0028695013a3f2c002806b01a6325c40a8f251fae03a6691900f1a3d034e002804a80d715342c1800501a6325c03588151e4a3f5c69084eb1a3d034e34a80050042344a023c0c7075a01740bb91830a9a160c26d8fcb000a044c023883d118e336c0cc80d319d6134c807922b137233a48eb85750152050c0a881af01d21d1c6388f8323b9034e31482f110321424673922906e226e450b8c2a808f)) (q (ReplayFast.packedGroup 6 0xdc4146c005039a256c146895082e300140b881cd12b63e7c4ab4313800a07344ac42eb800a0a7c20a870f0e5a0bac752828685d7001420a83bb07360a1a174c4e124490a7e20a829f05de0bac174870f053e0bbc17586e90e4a00140ea813d0be62d6c18983b50586031a189c5f3000a0c465bd830f800a1a541ad83cb1e7a205c3c18b3f165a432c7de8b4c827b001420a896912b61a541ad8f3d055a032440b80c70f920ed415189572416449c855813d01de2562181cfaf0a66112a131c263065606ea175c00503aa0a7614e8966847f0b4c17580e1047d0bbe00284150e1e28cc39282db05d30eac01a42db800a28d451383cb1e7a20743cd8005083628ac17285f312610a7e14f82da85cf0b9c576429f853e0b9e00284150be607e216dc0050e1e286c16ac005082a03540fc42d185fa075a166c4e30c2221aa161cb7b057b00145ad82ad87964862155c1cb15ed0a960028a2a85430a847e4800503aa257a151c95712ca0582150c005244d0a7e00281cb15d90a762f98b7885333c5490540b183860354058429783aa25a214ac66d0676482a143caf501aa0812142c1d512cd0a0e29f86710ade0c72139c27313f909f65b7827b838a2ff213bc1cf158109ce55f81cf16dd09c602c835484df15bc6134267800a25a4133896684d700140fc426783660582088c56f0ce214fc74c40c9937200144aa40a181420444064425b92d21c644ae425996de1c445b8422b965608ac5ac425781c2103c8724255879618a45af42519fe62dc2125c24b230a2d941e88b4884972d645b883dd169509160ea895a846f091411b8b29078a2c9a122cb5916560f645a5423b84760f1c1ea8b6484772ca41e58b36846f0f1c1e68b48846308c459582e512a908c616c82d712b908be5958a2103aa255210cc219145108b60ac85b28457094c24d422994522bac10cc1c901aa257210bcb370c5a2e22064c0c904cd08564458b5907c62dc2105c95d01a22daa104c67106a908164b381cd16dd080e33891b883ff15cc68541fd97ee18345fe41f983ee2bac4a781d5143507de3e881f192ba072c49840238046031c3088b808047183c01141eb92ce2bd40e48a3283b728b457781c912c1074e56781c31819071e05380ad1419069e1a383450a21067e0e28a4c832f00146b78199032d027e7de8181013d065e0028d6f02fa20543a491491b21063606a8bfc822715ec0028d6f0d8a05f40cc8113102905f63628f6b00da3542089c1470ae21d2476a811282d308bc114826b045505760028ab90aea001455c8aa9015a184434a86c505ee2aec26980d5148505562868e25028e01620a9c00503a104e62b884d50f7e3dd43a78809035e156c61341298d8a091440a827a824315dc30680a902a903ee002815317b503b60028be9038a279a058c00501f62502013c00512ee02a45fb401983862fda006c9ff038a2ffa000c001001a09a40028019004e06441db8f431ee6070c5e5402780020034058801904d20f0400f81470ae215041df81c3039e03b40138f7313c22f5418e8bd6804f007c0a385710a82048401389e1063a2f52013c6d51f46134c80c80cb0a5a3e840138d0f198e34dc1668d38824304a469f40ed932e275418e89d2816300341349129078100660008185001a051400c80b1024210a409c801f0016070c1b684271cfa0574076915303d22e8a0aec2691f1606542b48feb1ce609dc12f4139a2520062090c0b1003200040a28185001a09a41df84291ee6451c00586891d16070c4f040f190460ee2058c0190162000200cc001001a03c4090801901da016200cc5450b0a057413483c1076e1b340c286e9224e482c00c813d047a17cc809813882bb038c1348f73076d048613483b7000a3dcc0e18bfe81e33d0c00040e3838603c206dc26903220efa023c1e906510006023800d0002036c09081910e563f2c0cb815d108e007c005814d01c616bc0fb8ac282bb1cac320823b1f960572090c0db0242076c0b49129003e006c0be85f3034e34c20bec269226e18840e28269018a1a244e68997015a395a0b4c1db0a9a45947e4922b1a621ae436088031f06071403689ce824305f4894801f00161a24214812082bb07144a140db81b6064406d872b1f960574423801f001605340718fb718da4084274852d02d2441452241698c7e3a24315862914fd05763958fcb04761904423801f001605344a182df084e39f2071c2692072031471540db81b644a40ae81db04d2188489b868901c627845e780ad1cae2f342f980c482bb44a42a691651f9248ac2c184db02d234c435c86c1100605747c1817721c20dbc6458d171ed634320b4cfc9003e05a40a687b682bb05744b84169980e3f24870836f1aba42ec6c0415d8d720d743148c0281c709a487083be81b744a400f8571001609a434480e30c42057454a885b10ba28f454791370d721a54338853f018602b447e82f70786395c54685e30bd22a4488880c501b64044529415d84d218840a690b51d0e04fe3078611159d04860a690b51d15038e7e48a8d003e3f24344800b04d2053485a8e8b077e10ac73d82df12863e84296853d1f463f8c52640579f92250a000c00d0002015c07181210036016406a800502ba01ac0cb814d0495048606a8120827738cc18f8e4a82431d4426d85450b0a01ac1348197000a) (ReplayFast.packedGroup 6 0x1b5c5f48aa903c23f3434c8d40842f1b5c1cd836b17b607f4132421184ca2f6a087c385021e0dac1bb8174841b0ea40dd82fd05520a9c157411988521b5c39680110e1e0cf419d920b02320d54104856f041a0ea45ac8f8d10121f2477385170d3217a4107cb4b06d22c0a106c6d709360ef4307826501ce2d2a08cc33d0676482c02c820d02320cf419d920b00b208441074119867a0cec90580590232126c108c3a90422043e3388aa91e66043c40485e90f92295477383690d322a6a108c39b06d60ddc07681758ce23ccc08788090bd21f249188c3a8233482c02c86710a7e15dc36b860f04ca1b6c40687bd0a0604644a0836b13b1046616f80a71c223b6c0ba811909563b3a107c49b0602183c1b48265153627641cd81c517b508360c286d71f9a248c34c81cf0ece279c18389d883e7444412341ed873609ea099c6c5062903860e289f681bf032c167873281770c0472140b7828e053a024c7f31e4a07b4014403d800a0b7416b8b108053404c57940118022012401485f3041900a602480110dae1054396802922ca13b414783bd077602ec0f082f9026d00a638780110dae105439680490052004436b84150e5a0c0c1dd40298dae10540f0819d09a6003c36b8005082a0ef401482c905ae04cc34c803d16520adc4d7403d881e038401e82bf016e037a099c87b047e2c9a014c4150dae0ef41cd84d3000a00a434c81f3145a2d742a183c5056e04cc14a814e83e7001420a860d04ca07cc20d83c5046e21fc5b0803d05a6151423d41f3800a1e547bc81a316c248a45ad4029800a2d3c5a48b5108fe137401490f50bc617a45a6880315fe13bc75187ad026a11547ee41e189a6003c7b98fbd00e606042068fe1077a07842ee8221041e0ad4888863d05ea07cc05982888263032c16340498022001402481311f920842106c005042104c600886d7082a1cb4098820d077504c60248011000a3f240988211960e2bb2098c39b0541036619e830a816b10340c082bb1e2e02d2024c0110dae105439680050e1e03641dd821103f22c1c572894f15de19cc2c9921d05ca15cc306810909c601248d8880d15be189c3f983c30f56145c84685e315da3c347bd8439203a04c2108c415041b3a9401a4201800a2c1c577410985ca4854024cf79000a138c2c98109019a012206cc0110dae105439680050e1e03641d480230c4203140b1819d03f2031c583894f15de02ac72181ff86ee0c020cec3a90327101c3e78263222d039e7b9819c81b3001406c81ff07362c1c4a78ae715d2064c17280e683ff0014079896112b62564498860d21ea1a641e2816d0a86200c404880f04ca03ac3bf87c90f3605844a883592216106c0d382010bc60b2412740f3800a0b940ea8a25145a03cc51340d9800a105406c819d86d607e206cc0730302103406c4195824e00144a78aef15d22b7c0b7c4e302dd064e57790f515d1058e00282dd05ca254a098c00512c607345784127800a0b84172895080bb134c002805d04ba200c7c1816307122cc47de8b50811b02344ab40cd8c1a3de41fd80cc81e743d4073c3c51f9d03363d38f79100102360f6816080d318a4270860280bb18340ff403d81c2407a008c005082a1c3c14f854d05d61bac371872500ba0e6c0088b47007a0eb47b98f771ebe031c87183c3072a0b7420d87970f9229445bd8b8d0be608cc84f82d0807b00141cd8037082a0edc1348069007a25a42f98b7a80d300145a3889f113a050c0bb8415078608ec125900b2222084403483710ace452c01f8b8d161e12d429f867707222e0a01ec00505ca2d1c44f889d0a9a160c26d803708361e4c3cb87990efe1e243d687c90a122dec8078fc917122e0c01e8371161e0e5c50b8677042e10645c6403d800a2d945a3841516ae02341bd90e3060a307410d8351070e146429086b32426201c32180cd046a384a008c2eb053e153402e8583006e05dc1cd87250dc61ba420a870f01ce45947c38011075a068441380c71eb2049c01e4011873600dc07381fb082a0edc2f991650a9a160c26d8037000a1a54079835b02e20b241708b2d11122c143c680e1026200440ce820d07e1039e2a6858309b6001420a80e71eee3d7c41382310786032c20d87931f064894002821f1662403c59640e78a9a160c26d8177000a1054079817105c20b94118895112b6255c414882506e23cf44ac881705da1f240ca82a301ce06e2079c005082a0f0c11d824b079631c41b8887f11022cec07380f316022d8412a86b482e31a54002841b0f263e0c79e889316be403c5ad405d85d61c94002870f00ba0eac1da80c702e205ee57b82ad15d105c620a870f01aa0bac1d580050e4a0ed4063870f062600140e6810d855a256a02ec2eb0e4a1b8c374829f0a9a00143878171075a031c18f8af715ca01742f98aec80bb001416e8415129e017420d83d115ce05ec0c98371067e2b7c18081e91bba38147aa810d1c5d01763ca87970f4e1f244b28af315da3e3c220843915de138c055805c863f105438780d505d61c94002831305d60eb4063829f0e1e0b741eb854d0d2a0c7620d87931f06224c18dc005039a464c2c1417185d61c9414f80050e1e05c457b8ae91e7a0f2c40e879b08362bb417285f3129d05c620a870f01aa00140b88313839a25a20b8c415000a085438781710626)))) (q (q (q (ReplayFast.packedGroup 6 0x42740408b6b08fa2c0c273863521150556214815502eb111c5b341558d7e10a4387820906aa13cc29f856f04de200c406909d0f7a11f4281843902aa13ac5b340ed88521b5c39680090e1e03b40db8175021f043c6b788e311ca35c403b860d007209946a041b788521c3c7e48175021e35ba076c429001203b40bac17900b103b638781b7010203b41b58174836f048c0e28120832f3f240c3c9f5038a2fd20bfd16500fa08b20abcb6909360b344ae4155895e0a44258413b91f60014447413797f60014579413593ce00144ad412992ee00144a7412397ea0014576412193ea00144af411b8246075a08cca711246325202ac62700a904160e18c0681f7073c56e406d8d7209bc4018f8300da300c8e48d7c80833f242a2844924163f44020922b010a42647348665044503c60cd812881df48745cc40e9838a293a06ecabd04ca2a6a049c21117f50186101826e806f024c55f40258c222fda008c4f501e10026008870f00c210a4012803700121c9401fc3bb06fa3dcc11440138e860a62004c025002210a401b80610e1e1cb437486eb0dc6004c1d686bb09362cf44ae80990a8a3e3c3a8920b213e00fc0049157047a2d9c252900f16d20f9412880ab043902665b88695145209c404c85530089004e35d8a2916e22cf45ac90ab1696086457581810d8a026427a85451f1e1d449059127007e455c78281b901de06dc009409981f609c201bc01108520184012870f01ba1ba437586e30e4a2dc42a68b3d0b06136c35d895d006e0d547c7920b01d210e45b4809902320eb424d8333015618446fe849d1cae04143d2813b05d238741cc8b6b098a08f208ccb710d7615342c18b5902360464575403796e21a542a68b3d0cee259407d87f10fe6154c2ab86c50f4e41cc5ac8143075a3fb401b849b06e22bac8ff8b4b16d20fa4915849316d5046e5b48b3d16e22d6436280fb06aa136c34a8883110a25745b3900f16d60944178847f102e41bc3aa87830a422cac85b8419169503a6441888501d22d9a08cc0d5239220643d88b671f92403c5b48b6b0416055a07dcb710a7e19dc88e825101bf403c5b340dd885200440128061167a1c3c39683bb16de3a9457580dd01aa25743a884db0f722da490e85931606200c40487ad0f922d9c807837116d62d2c23f912d0a2a1f1a06ec025002210a43878061167a2dbc1aa87b916d2183490e826516060dc45a5402588520184008870f00021c941dd80dd01be0094047c035011d0096387801100c210a4000872501ba037c1dd83c1004a021e27a80d5202648a42258bf4804b09a42ce868900b2002c06a8035148622944518bcb10ee0514043915308b21a5c3498dff0d7a16c439a802481bf0eec00091651d4a063406a8bcb17ee164c40687bd1fae01649148bf481bb0184214870f00021c941dd83c1002203741be80df1ee61d9a06fc7250e1e026a06ec06108521c3c000872507760044752809f00c210a438780010e4a0eec1e0801101be2724752897701ba01643a884db03a227dc90e8593131e200c40483710f5a1f244ec89f50f8e403c28a89f908fe40c440384bd1372189c06584051e41037622c80210bd21a6406e898e81bf004403084290e1e000439283bb1d4a07145e580df00b21d4426d80fb17ee009c0fe81210236164a07dcfc917e9037e22c80210bd21a645cc80dd86e203ea04dc1c5039e290c5458f7303423ebc3e78407153606f40bf8699004201643a891250996026c0dd409f84f627f2030c0110e1e10a408c809f16de1c9435d806106aa02ce19d850c80c30ed424d895d05be0eac5ac8b710d8a13cc29f80b31452086457580dd06d2060458183010bd201841848703110e383c5b58b2b07860b2c2f840dd96b22dc434a857b169605b47b58607102e20642f18b670a4a14247bd854b08aa094423c869f09d62da2059cb5916e20e6c57590d10bd21f0204fc1190852055404f80de811f023c55f409f870a055419e833b2416016429f8339023210a4008870f030e02cc3758725076a126c06e84d30be62adc0a38113013e3ef41b482fb02d1044e6cc81470226065a06ec5f3044102ce0aa833b0656046421480111212241c39683bd157e070c5fe81e11fca0e0417a8d9709de04d409b80dd0165061e008870f073603541b5837717fa1c941094155802210a40c383ab02aa279c076839b03d905560088429030e1c94375833d0676482c02c870f046a0e6c1da833d0676482c02c8155048f09dc4ff41558332126c2b8823f039e054c062806b13ee18440aa423f8d562ae455b8141201e2aea11ac53f020e0dac1bb823504272ffc5ed8b990d8a0f741094235838a27fc8ed898e81bf004406f83ab0be635ba06fc0110e1e1cb40c68d7709a60a3c80c81a1080e0ea46d18d9d19de06f424d861101bd08865fa821f83862ada10bc4d3070a17d409981971f7a33a20f6c1cf1551061e08c8429002227f40f68272823310a4008870f0dae1cb408c833d0676482c110833d0676482c02c810f2416016433886d701aa08d410b821b0752126c310860f1c323a1c1328187043d08d6338916504360ea4147849b1486183c119c63b1f61043e491810e8443004421481190dae1cb4387835502be2d2c0f080d515d5057e34c82650d421824306860f08722da40af849a843f290c0f08a9a8437) (ReplayFast.packedGroup 6 0x13403d807d0066160c097812b012a2bb2026c1291eee032201dc695000a03fc062835b00763ddc0328aee807703fc06282fd23a62cba017c0050a9a160c26d802f168e227c44e8b6515ee02e4040900f00ee11ac5878b891f1e17a45c691b70cee2cdc1cb83c303e500be002804d005e01ec03e8b5b0d1e00ea017c00512b600ec0178126809b00141728171007608ec125887f11022ba4217807716b500e60138725001a00142a684290e1e035401c83ad02c607344b4869507ae0c7201cc4290e1e03540138725001a00140048215039a25a4146802f81020482015c70f001a009c392802b000a00242a686eb0dc64594214806f075a00e40638fc915da05dc7bb8f5f104e00bc17e8395009a03e40eb8243248501be8b28fc902420b940028fc916b62dec01dc3cb02e100e6272803a80574594214802b1f920482015c1cd0019009e0068005000610a438783bb0e5a3a941438027000610a41dd872d1d4a00340028009160e2b94577921d15be02045764027800610a41dd872d1d4a003400291650056000c21483bb0e5a3a940068005004e3f245764027960e003600184290e1e0034013872500021aea013c00d22ca002403d800308520eec0138b6f167a2c0c90e8b68804f459403d870f00023a940c680d5179603bc5fb400d800610a4004870f001a1bac392800112ba009c5b48039075a126c0628065a3a6092418040398e4a1c3c5b88b590d8a15342c180df12ba2da42718b7104a22dac278851f01021f8450b8b02804f0034392842900061c3c00087b8801b000c214800907820eec3968ea50072020c0138b3d16d248740068b02804f1c3c3968ea5004e0164032900f031d009e01389f713921ecc2c94065801e153427a87e90ea213c4233806f08d63e0474f8fd10b4e054419b818b0e020692013c1c51796009c0a68138807310a43dc800308521cb40aa83ba8007153421480090e1e01940018005007201ec03e916501aa17c470180970dd61c941da858303f646a4063812f1da22bb4308813b18cd025e03e8b788073000c002854d0852002438780390dd61c941d583b51cbe031c04b8177005e027c1bb80bb021a25a205dc0050602474c5ae82ad0f21027e7e4809f017300145bd409f9f920af204bc7250e1e027c04b800502c225844b4895b129e03c418d4097800a07340bd403ba0aa121405c84af023e02fc04b83310075027e0028fc902dd00e6001800500ca10a4004870f0e5a027c01c8af5000a3a945b1817712ce2e04271889b11320ddc58685e916f201dc807828b170e46dc59a409f800600140328eb28073000c002806508520812001c0650a9a10a4004870f0006035401c8883110a0dcc5754039801201f403d854d085200e43758725076a0ac42c181fb025e04ac5fa8c6703be078c0eb403980fa365a001c065085200240018b6f12ba1bac1da849b0f722da406286111cca0c04006c08116cd000e032842900061c942a68009001a160c0bb89fd120e24241bb81dd189e17a41718d9700ee00e41458d5519de0bfc8b58e08804b3ea4627400d88521c9404f40038a9a10a4004805f0e1e1cb437486eb07560ed472f849b00b214fc0068177005e160c012806b000603b44fb861106ee02ea076c49b0a7e15c426d802500d605dc16f80f702860564076810f0be9056624d8d71021f0ddc30883011cc903b60cc80ed035d03de0ff884281db1d1c3a68f830e7e3d8c852811c804b3f246cc8fc90a9a48ac34a8d6f004a205c3e4837724421aca012c36b02f90036396870f032e003472f8059004a27dc09a897701e206d2012c0c5093601ac0128301010203b2012c2df1c86071401240ed838a048a041c27d13f9019621480090e1e1b5c396806500f601f40bf80d501da001409180831d4a1bec11b81d1000a19c407b8397160103b606a817f22ca01f45fa8ea504e2043c5b3406588521b5c39680090e1e03b41d4836b1d4a0194002816302b205cc0628621004605d404083011c8605e40a79059164105d611681b682e73f2407684290dae1cb47528065000a05be5018aec82b3001429f86711036183c36d88090f9240142b28aff01022d32032c4290dae1cb40768ea506d60ea42a680090e1e126c3078173018a18840b7817506aa055c0ac8065061905be062849b0c1e14fc33886db10121f240b781758dae188424d806b030e020405dca05017505ce07683a908521b5c3968ea500121c3c0b981bd02ea0d520dec42900b2111c0c341738936183c1b5853f0ce21b6c40487c902aa05be5b38b4b01023ea458141559d4a065a076c0090e1e03b4002815502e605e40b78b5d16c2183433886db16b6202404087c90aca2c020b7c0f7037a02040938005029e05840b78b0a837b08b40e840f7800a14fc33880f710121f24802856506d60ddc57f4173800a10a436b872d0a9a1c3c0b98fc902f207440de8b5a83a300145bb41bd800a14fc33880f710121f248028b4c82ab03b421480090e1e055458381950102048a0dccfd10b66119477941b782c2073409b415581da10a45838fc9024503b621486d7077a1cb4004870f01da2d640aa8aeb0f722da487a88090f9205e4442888304120d5429f8b6700ee00e48028b4a82ab10a44ae80090e1e05540db817906a906de5b490f51016142440184e30ae6066c2798b6711b2)) (q (ReplayFast.packedGroup 6 0xc004870f007e00e4019903d12ae256478487f31e4a3de40468593001a258201cc01100561c94017803f0852000c135819d007100fe002828480731c3c004842900060044135802b000a00cc412813512b21a6415b81610a8a1fa409082a1201e1d44169896112c6136c11889550c1a18b40669040806700440ea802f802200140138003143600cc7b98027000600440028a1b006600ac3928a3300121c3c5128039054a00fc51884f5005d00fe00282650c1a3f245164039802200140018027143600cc0ce802a8067004400180051262009c50d802b0e4a28cc21480090e1e0eec5138033144a0cec0c086a30d7e001401c803f146201842f48369143900fe2f081b880730da4045403385ca001434c83c5056e106c51887951ef2068c5158447145900ae01580251ee610a4019800306f900ae01980250022001438780390be62d6c188802a80730044001802508521cb4374870f0056075409e403388521cb400880050e1e0eac1da80c7006617cc161403388521cb41da80c707560044002870f00560a5c00282ad048900ae214872d0dae0094008800305dd00960088005004e000c173401595ca286c0058af30cee052c9048e7a80273dcc13540118852004c35d8013085200445b786e90006002400a80250a8a3e3c905906108d61d42012cb3d0e4a1c3c04c40158852004c0088b6f0166004c214801116de1c945b883ab16b21b141da849b12ba1a54375870f06aa2d9c7e48b69018a055c05586110ada139c17b8b6a8027004400184290e1e004c0008725011e0eea009c003085200243878013002a009437486eb0dc61c941d583b5093600ac2f9803300b213d42a2850d20261d441a2811504da04bc2c7811a806717cc269849b02263ef46b785f31b3217cc0998ce6805710a401283b509360eac39286eb0006009c00980150e1e2ffc5f48133177600cc0cc84f30ae2051c01587470f6a45240d7838b17ee029421c84ed096d00ae362857b1f061e8c178913b08fa01545fc40258006009c0088013002a10a4004870f17fa1cb40f08d55004a1e1c02c402582da150c02f81470312365c39c807f0ffa009200ac4290f85004e214800900260054374802b0a8a3e3c0e7875108d627d2015c01507561c940098003085201642b881cf048e279c0cc8153038227da00ac011000610a413940138022000c2148009157e1ba439283ab002601642a28f8f0ea211ac55b4013958215c45548199047d004600184290e1e1b5c009803f004e10a40098aeb0dae1cb4387801103c22d2c0af866104e10046013842900262bac00186d70e5a0024387895d002a0ea420381a1060e126c5a5860f05be0994138854503b200441068ec51d820d3c1c082391d510056013842900262bac36b872d00121c3c00a85450fd2257444187b905a62da459586e501be2daa00ac42900262d6435f800314521c3c10483550ade309c40487c921ba3c24107401388521b5c396802700060024387801307820eec00a803500561b5c5e581450ce6021c344800b00b2005c1c1824d049218248f1402b8dae290c1478f73006e021c06e401580560052017c00d089500ae0e780350ecd005636b872d0e1e026c4a0401388521b5c39680270e1e004c00a802b005e0ea424d860f002e016427a844b0c1e10a4004870f17ee02b419285450aee48a43a881f509b6050c031402f8056005400984290dae1cb401380090e1e0ef401c84d3001e00bc02c803b89ea15143f492290ea2069c0fa812b025e0d2474f81150ff6163c2ca829305a6035c37f80a0805f10a400986d70e5a1c3c0018027005e00aa01cc6d703fa005c019c0592452048a015c015002610a436b872d004e000c004870f14862ae401b84d3157613740158aa90752101c88b849b0c42047c0928f468057137443085770d7e066487a88d9100613cc3eb80590c5a15143f482d314f1005600984290e1e005401983a90936183c00b802a8067005400984290dae1cb401380030e1e404c02c802f9246086a015d01300b1005621480030d55004e21486d70e5a009c00180130752126c30780150c4201ac0628dd30056112c069402b80d6183c6e9844b1485005621480130752126c30786d70e5a009c00180090e1e005400b80590a8a1fa42239067010a013c0298f2b0e023f1c06940178ce208ca00ac42900260ea424d860f0dae1cb4368802700061c3c521894103420c1c16f80a70056183c06e401388521b5c39680270006002402f870f002a005c01980590a8a034c00986a300e608e40c140138a8615dc214800900be1c3c0e789e713b227dc0b686990c1a43d487f880d0cda004a00bc5770dae290c4a08aa9157200dc87a84e3015220343d58741093e11f423f8abb011229e416c8ab723ee047200ac4290dae1cb4013800300121c3c01780d3006601642a287e9088e419c0428015002e013c02984451e5500ce49180ae805f10a4355402b83b208342a2909f0022390a013c0270362000c38782d4804f000c21480270e1e0862013c1b1000610a438780b0801b3f248308040800710a4004870f0a9a000c0068005004e1ba43758725005600e401783ad018e00cc3c88af70c223ddc4138583023e04944b482fd1cc900ce00680270e1e002421480030dd21c940158039005e0eb406386eb000a153434a803b06b6) (ReplayFast.packedGroup 6 0x3e01a80150006003c00883b107460ebc03180450b5e44a402c871116f501665bd800d882a0032022c961129e25a44a9895b0e2209fc874401180063fa40078003008a013c114801120423ab45764045801e00d40f8894e801f000c8a38065001e10541aa86d7006a000c02285af00b204445bd404592d21c44088400f80ca010436b8035002a000c02280690b5e003c02e8b7a80831b5c020406984ce2572022c04516d1019601a800300ca0ec40314065806a019403483b5018e01b4027c723009d01b6001806d0b5e2dec00185af057a2d9a036c96912ba0ab409a4069806a0a72032c03500060eac031c96700c316bc5bc40358006451c01a40598e22019a01ac04d006901460cc825e80770714606403981fe031406380ab1cb500d601a80ff002a000c0308039074e0ec41d98fb700160314063801f204214f40c880ab009200ec5154049832219dc0a585d71c52109c0f386ed1c3d00e60288039039e0122028c0610092016401a80ff002a00041d183af018a018c07d867100a20462031c01501fe012401a8001075e031403080a900b2018c34a801501fe00d400083af018a0e8c00180c7039e2acc12081c5149a0e4c72783dd06ce2a92024c0650e3a01245c740678e3a2e3a032c035003e0124030800300ca1a245c78671001628d43358e8a80cb00d407f8015075e2e3c0628b250ce20142024c717006a007c0308695006a01240888b45231628ca024c01500060ebc02440638ce2031c028c015000602ac028404981fe031402480c680c300d400a814f00be01841d383b1076600045328191014e073c12f81991559018602f801500c2073c5684061802a017c0a780630e220182031c015022201860e78ace80bf0054001902116e5015e278858680ab00045b340518c26396c72c91a30c4500d601a804d80063fa2024c023009100d601a804d0006408455b401980322da2026c0350006073c8108b66806b001401a81d5146a1c6416d40358006451c02680ff002a09c401a827300a22b04514871100aa0ea4000405595821c4455c849b018a40e4029c6130c423962028c1cf16e20964088403580060eac8108ab701fe073c01a81f8809f1c5c5b8404d83aa000c002816a809318849004045800a2e045c181b3029d00560018fe9000643dc00a40418e3e096201fcbfd000a2bd201ec7171b3100a6338856f24663b9a00ac00303ca00540148056802b000c8a3801480731c7438b8adc804b00b41b1845e802b005401c86b1004a00a40018641038a291201cc015003e00a40128039000200fc01e871101d100f6000803f0006190401e83a7033d00fe00186410b0a14b47d1803d807a1c74564403d876629940c880a70077097c0cc8aaa8073009400a801f0052000c1d883a3075e00e40018641033e0714527871d00d900e600f86410b0a473c2968ac90ce200ec01c8ac480770f0c1c9803b156a29c438e831680771c440614039803e15c40df80cb0e3a031c16f860f050218a456540298006451c2a1801500521ac4012801f0ae2051c0e78039074e0ecc7dd80c70322070c33b8975064e25ca01cc015004a00a40e7801f0d6243ec02d81c3005f25d4015c71d124500a60128015000600a41d883b3000229948a38191003e454c0f481cf0e2e05244cd4029804a000c3208015039e000c5038a090e2200041d189e91246009a012c0030c8228ac00a80030c82009407a8003228e007c2c2852b16ea004c87c8b7a802718a438b8012804b009400a4027a28e007a012c0030c822de44af8b75004a2dec35881c915d9009638e869520ca205c40c87c90a121a140348b3f075e2c6a00ac015000a000c3208ab70006190409081cf002b000c3208b670006190451580030c820754090400f84b2003a009c5430d2a011433b81ee80230aac51a400f96e200360888354801309bc40487c906d646847734003885200240138011000a00ac392800d0026000c57a800f16aa3dcc0f083ba801f001444d88990a86003c58680eb0786019c5bc400f80fe2de2001c011002600340158725004e000c21480090e1e003c1dd8035000a2b9400a8aef243a2b7c03f8aec802b0014572802515ce1004014800515ca19cc27e814b0d12002c73f8417002900962a180490f8d003e015800f0752064c012400f8026150c008800d00561c94002842900121c3c1de802503c200e4007802f16922d840388b5c805f00bc01e400f89a6003c01d8008807b00145a981d1078a01fc0758b0a805f1afc002802f056e018403f869922b900e600290131f9200ce0e88b5b005f001415b86991699004e006802b0e4a00440028027000610a45198a1b09a628bc00983bb051e40642039117145a04c4510401380220014001800d004e286c2698a2f00561c9451984290e1e07845128013144e0a3c1d49019080e445c5168023007a0394065857309ba0a02009c699000a0adc8c48a30801b00ac0068725085200bc1dd80110006004a017c011005e00ac3928005050a003400880050852039c015800d0d4600443928005000610a4004870f077a09ac206818100e6408c19d8051006620a409a803912c206e487a8161101219c43e485650242254403c9150807300440028829001a00ac351840d0302408c03980091fc21bf42ee80d9016a0da48b6400d805e00ac3928011000a))) (q (q (ReplayFast.packedGroup 6 0x19cc38e86bf03364874306859315fe200c179803d164e0b6476e85911dc100f60d583f916a21c24313820680732d045c08b5d15de44245a740338046001c13c4023800600040068023077600cc7f480428047001c0008003017a008c4b3895d160e1fe40944023800600047ad800d002a008c3fc8039007a2d2c5b78b2b0c1a1c742d2826516d60d548278b66807b08c439181cd15ea2b9c57282b315c500e6202803d1e36138c3138039167a2bac5b7820b16d6164c39b902e8073101478d86270e4607340848af480472da45c087f90401001e003801504d203140068001005a00e4358836300460efc06d91c3008a44bc05589a7129e25641298780808b00347e58003228e002c8109077082a0d540248a2a804700340008039000e005413480c50006471c1b08691004601144b38957207a15cc90e871d21fe25442a183791261011600a86d9084e474a01cc269001a000400a8003076e3d6c08b8039129e25744ab895905ba1c8c34c83cf08361e5c3e48a51083900e60018269001a0f0400a8001076e001c06280ab00722cf416f8c4d05fa474c37691471c8e19dc1aa4039800e09a400a80c5039a000c0008269001a0edc05580150782045c57286110e4639643769147007219dc09b40339fbe07e2003c269002a258416f8015001a00040038b690d6200cc1df8fcb03b500ce00a800100060d8436c8b8100461c742138edc800f00544b0800d0002000c20a83b7022e001a018c2df053500360008003006200341d88fdf204207dc3698b66801b000c00685af228e00c402f801500660e8c1d7801f00460114887856d09e619c438e8b5b23f22dd2022c00300c20032019c00d006200cc38e80d480671b4c5b7400d802a01141d78621018a000c006803100be011c2c0805306de013c01980c680a7188406281b103d6013e063895f00131c740044033802a008c31080c516c6259c0198b550156107c1ed8e4c808f005402283af00461884062800300be408450084f112be3bc41668a64808b0034001803100be011c5b78b590336451c1aa856d09e61c7446c8044801b017c00a800307460ea4062804716de257438e800c808f4914018403d880a44d2019c03d12cd00c6001902115da000c00080310b0e00cc27486cb076a030400a87070c3e41c2019c0030062161429383ab00021b2c1da80c11d1a3f7c1d8805f002a07e406280c71fbe1c1c17e8231045e00cc391895d045602ac71a4033818a3ae47248253225d00c60018001006216bc57685af228e1ac43fc924b16ce00cc5bc40318006451c02f801500622bcc57a894f0a7e19c438e860d0db62bb440688090b021eac3e48af1044e031c1d783a915d640140ca836915cd00c6001805f00021ac4025803116de2574595871d0dca01165b3858116d500c6001914700021fe49258045009600c400a87231fd2011a025c40f058a1612023c0f3126100c600086b1046208dc00086b10e46106c0ea879502c200c409a4045a0422de2020c40f0c6e1f2a01ec0c50c42474c063403589de162200cc9f7039e2ae2008c005020d003624d862100964802004c0ab00e9001e0e68aee8003003400a80030002001c00483b31f6e31b453291470a7a136c0c8801f029a19dc051801f029a19dc7eb87bf0efa011c38b814918b9002600180090b5e000400680050079003e0028220801300040068005006a1c5c4ff400780021c74004800700060102004c7170001001e01a8a5f0003003400280350006000400383b1001e00244ff400f801a000400383b5018e0eac1d88035002a000c00780110b5e3fa40ae8575000a35bc0cc81c30282048c2698d92802316bc7f48005157235c400c8217228e02da007c695076a031c1d583b1000a005400189f7026a01ac2ba86c50242160411289f8800f003400080150006003c003801107460ebc2d79129003e01040228375159604643098016808b44a400f85af0002361c4918375159501062d78dbe8023001c007800d000a000c004c5af1b31001e0049129003e044400a800d001e0024001800107460dd4894801b0b5e36c400384d3020a2b22003cd81000e36da004c00f001a000c00880090006056a004c6b9000200141418147001200142d78ab6802300340078003000a16bc6cb400f801a000401a80150006003c1d780c5002228644d88a0f015a014a008c035000610740888010802718840628937027e40e472c4011801a00040078375006a0034000800f075e031c00a81c7018a000c4a58147067638aa007c00d000a00d400189ff083a001408889fc801b003c01a80150006003407a902100221c5c5bd4011a28e007c8108fcb0022443c5bd86950026462c5154013945a004c5be401192c225a48ec8930801b00340338717001b000c8a3800f006a000c00f80110b5e2dec2d7800d16f100464b4811112cd003e0078035002a000c00880411fd216bc8a3804f008a2dc416a8af6808b1a540228b69167a0d548c58a28808b0b545764041929e25740e58fe9126100460078035002a000c00885af008a0eec7b98b7b0b5e451c0228b790082016402e805480b3053c5a08b6911222d3a022c5af1fd201145bd804f16ce0a941878b5a808b16142968f870b0e451c0d086cd0ef646f488985fd0ddd00464ab89690d2a096c00a896100063fa4498918b0839) (ReplayFast.packedGroup 5 0x19c438e860d1cb60a4477d4011801e004c0038003228e005431080c50032031c34480ad23a6265c3088e56801f004c0008005000600241b78007228e007c3588015001e00441d28023139a28346fa897a804700ec29f871d038a2f3c0488bec801f00140038003228e007c00980010d62005413483bf238e1a4400c8269001e2734506871d004100662138004802700141ba800880231e2c5d5400f838a003a004c003228e0022007c62112f630345d5860f006100260008005004a0014003801f00021ac400a800307460ebc00780c50c42004400481cf005e016a008c1c50386252c38e80128013293449980091471003e01e8005803200047ef8007000200140018011006616bc0074011800e004400280030066000200cc00507760004001804d00450016001800702b600040158fdf005600640038005000600dc01a80d50e3a365a01bc0370032001c04e8671005614fc0038019000a183438e81c50db620243e4836b200a276201bc0070032001400a8d9d0e3a0354070402b800e006400280032042087a00cc0070006056c0038005003200ac001902117e900ae0018fe9000616bc000825724961fe40038005002a00ac1da8587018e136c01b8d6f1a9a059c6734037800a3642015c005005600dc306871d002e2ada01bc0051b2d00ae0028ab91ae200ac6ce4019800e000400a8019006e3f7c00284fd007e07f438e836b012500de00280e3148500660018fe9000e00140018019204227d200cc037076a031c00090150756006400380050006011402081cf0085011600a80032042015a021ca9b14f22aa42718166806f001c002804309360ea401b8135128200ac4fe4037800e00140018037039e160455b4037800e001400c8001002a000c0e78273009600dc55d8a790e3a1692021c001002a000c13483bd018a188415c82c120ba040c18c81ba8033001c0028015003100f6003801500021ac401cc039148e073c4bd403983863a02014c029148d00ce0168e4106f900a60c284fd08bd0036338814e800f001c006800100063fa4013d1290049001e0018007004e16bc5b34027800600040038fe9001a0df42d7924b0da6048a011cf5b06f9001e003800d000200b401186b106c60074019802712ce256c4ab894f22122562013c00d000200b401183630d6200540018033077e00e401e86990086011401381650f0a033c0688b3503562e1a013caf50e3a00a4013404596c6183438e8265004d010e001801500020034358802d06c60efc01e803915ca2d1459d860d0ae61c7435f86df100603f48c0810b0202109c76e86251c9100f601c802d16aa2b9c59c8b490ae6)) (q (ReplayFast.packedGroup 4 0x5a488985c90b3218f2006c0130006001400485af000200441bc85f1002a001c007800d005a0d8c894801f0742005c1d28d311b0243f46ae4017800600141bc85af002a1884063801904ea315a009c009000600040028015000e003c00691290d1200140039129003e19c400a801b0e3a008c0094011800200140078026801b00b41b191290d12007c2d786b100220de42f88c53001a34dc8068d62801b003438e8ef6802700140039129003e000400a8003077e18848e38efb0d22008489b40118052070c5478acf153e1c7434c8020801f003c00283af0746001c0048015000600041ba8621018e02b4894801f0b5e1ac43088011180e1ac489485af003e02b4308801103862b22008c4f3003619c438e80171df604e45228aab212e06a485188d91dda124456284e91de1003e00783750009003e00283a3000e0024894801f000616bc00086b1002a074c38e8ac30386248c5f64009800200143588007002a000c00483b1074e0ecc7e5812d003a408406d80c5228e17ac00f800b029a00e40568e211c4619547154009801e00140018009228e004c344836f000e007c00a801b00220e9401289970046274c4f890fd13c5008e29f80070006008c38e860d0db606b44184025800a0e9400086b1000e000c0548023038a2f540288bf08047) (ReplayFast.packedGroup 1 0xa001c000801500060024894801f001a1b2c1d883a707663f2c8e1812d003a0304887861f0016064413086ef029a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29262 : (runProg 6 (evenMask 217) (s29262,get4 s29262 0) p29262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h36 h56 h60 h78 h92 h94 h110 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,(R Z4868 u36 36),Z936,Z936⟩,⟨Z1611,(R Z5277 u36 36),Z1611,Z1611⟩,⟨(R u113 Z2719 113),Z6763,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z187,(R Z4148 u78 78),Z187,Z187⟩,⟨(R u94 Z1129 94),Z4973,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R u45 Z1898 45),Z5443,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2991,Z7271,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z355 16),Z4564,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1253 u120 120),(R Z5077 u78 78),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2175,Z5575,Z2175,Z2175⟩,Z3244⟩,⟨⟨(R u107 Z557 107),Z4782,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u92 Z1464 92) u124 124),(R Z5170 u78 78),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R Z5723 u36 36),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3976,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z993,(R Z4907 u78 78),Z993,Z993⟩,⟨(R u94 Z1655 94),(R Z5318 u36 36),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R Z2784 u120 120),Z6905,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4212,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1165,Z4995,Z1165,Z1165⟩,⟨Z1968,Z5472,Z1968,Z1968⟩,⟨(R u107 Z3042 107),Z7485,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z383,Z4668,Z383,Z383⟩,⟨Z1317,(R Z5096 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2223 43),Z5609,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u56 Z3279 56)⟩,⟨⟨(R u109 Z660 109),Z4801,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1518,Z5206,Z1518,Z1518⟩,⟨(R u113 Z2516 113),Z5768,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4016 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1027,Z4926,Z1027,Z1027⟩,⟨Z1768,Z5363,Z1768,Z1768⟩,⟨(R Z2838 u120 120),Z6977,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4312,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1196,Z5020,Z1196,Z1196⟩,⟨Z2021,(R Z5512 u36 36),Z2021,Z2021⟩,⟨(R u45 Z3117 45),Z7639,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z455,Z4741,Z455,Z455⟩,⟨(R u92 Z1348 92),(R Z5119 u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u43 Z2246 43),Z5653,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3397⟩,⟨⟨(R Z776 u111 111),Z4824,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u94 (R Z1571 u78 78) 94),Z5229,(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨(R u113 Z2553 113),Z5817,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3716⟩⟩,⟨⟨⟨Z158,Z4082,Z158,Z158⟩,⟨Z1090,Z4954,Z1090,Z1090⟩,⟨Z1833,Z5406,Z1833,Z1833⟩,⟨(R u56 Z2866 56),Z7150,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z334,Z4512,Z334,Z334⟩,⟨(R u56 Z1219 56),(R Z5058 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2059 56),Z5536,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z3184 u30 30),Z7687,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4760 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1394 92),(R Z5142 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2323 109),Z5681,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4843,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1587,Z5251,Z1587,Z1587⟩,⟨(R u113 Z2617 113),Z6402,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z960,(R Z4875 u36 36),Z960,Z960⟩,⟨Z1615,(R Z5284 u36 36),Z1615,Z1615⟩,⟨Z2734,Z6794,Z2734,Z2734⟩⟩,⟨⟨Z191,(R (R Z4154 u36 36) u78 78),Z191,Z191⟩,⟨Z1137,Z4980,Z1137,Z1137⟩,⟨(R u109 Z1925 109),Z5452,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2995 u124 124),Z7291,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z360,Z4584,Z360,Z360⟩,⟨Z1281,(R Z5081 u78 78),Z1281,Z1281⟩,⟨(R Z2202 u110 110),(R Z5589 u36 36),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R Z3261 u111 111)⟩,⟨⟨(R Z589 u28 28),Z4786,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1488 u30 30),(R Z5177 u78 78),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z5732,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3980 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1001,(R Z4911 u78 78),Z1001,Z1001⟩,⟨(R u94 (R u92 Z1664 92) 94),Z5328,(R u94 (R u92 Z1664 92) 94),(R u94 (R u92 Z1664 92) 94)⟩,⟨(R u56 Z2795 56),Z6915,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z262,(R Z4220 u36 36),Z262,Z262⟩,⟨Z1178,Z5002,Z1178,Z1178⟩,⟨Z1982,(R Z5479 u36 36),Z1982,Z1982⟩,⟨(R u60 Z3063 60),Z7508,(R u60 Z3063 60),(R u60 Z3063 60)⟩⟩,⟨⟨Z391,Z4688,Z391,Z391⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5104 u78 78),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u107 Z2228 107),Z5616,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u112 Z3300 112)⟩,⟨⟨(R u16 Z672 16),Z4805,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u94 Z1550 94),(R Z5213 u36 36),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2521 113),Z5778,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4041,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1032 92),Z4930,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1775,Z5374,Z1775,Z1775⟩,⟨(R u56 Z2844 56),Z6981,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4388 u36 36),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1201,(R Z5027 u36 36),Z1201,Z1201⟩,⟨Z2029,Z5520,Z2029,Z2029⟩,⟨(R u45 Z3125 45),Z7666,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z474,Z4745,Z474,Z474⟩,⟨(R u94 Z1352 94),(R Z5127 u78 78),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u107 Z2272 107),Z5661,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3452⟩,⟨⟨(R u16 Z782 16),Z4828,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1575,Z5236,Z1575,Z1575⟩,⟨(R u113 Z2557 113),Z5842,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3733⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4092,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1095,Z4958,Z1095,Z1095⟩,⟨Z1875,Z5420,Z1875,Z1875⟩,⟨(R u113 Z2934 113),Z7172,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z341,(R Z4520 u36 36),Z341,Z341⟩,⟨Z1229,(R Z5062 u78 78),Z1229,Z1229⟩,⟨(R u112 Z2084 112),Z5543,(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨(R u94 Z3197 94),Z7816,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z512,(R Z4767 u78 78),Z512,Z512⟩,⟨(R u92 Z1441 92),(R Z5149 u78 78),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2327 109),Z5696,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3519⟩,⟨⟨Z894,(R Z4850 u36 36),Z894,Z894⟩,⟨Z1591,Z5258,Z1591,Z1591⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6426,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,Z4883,Z979,Z979⟩,⟨Z1620,Z5296,Z1620,Z1620⟩,⟨(R u56 Z2750 56),Z6827,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4160 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u94 Z1141 94),Z4984,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1944,Z5457,Z1944,Z1944⟩,⟨Z2999,Z7411,Z2999,Z2999⟩⟩,⟨⟨Z366,(R Z4596 u36 36),Z366,Z366⟩,⟨Z1293,(R Z5088 u78 78),Z1293,Z1293⟩,⟨(R Z2206 u110 110),Z5597,(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u60 Z3265 60)⟩,⟨⟨Z606,(R Z4790 u36 36),Z606,Z606⟩,⟨Z1492,Z5193,Z1492,Z1492⟩,⟨(R u113 Z2508 113),(R Z5753 u36 36),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3988,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1017 92),(R Z4915 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5338,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2828,Z6938,Z2828,Z2828⟩⟩,⟨⟨Z270,Z4248,Z270,Z270⟩,⟨Z1183,Z5006,Z1183,Z1183⟩,⟨(R Z1991 u110 110),Z5486,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u60 (R Z3076 u28 28) 60),Z7558,(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4733 u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u94 Z1338 94),(R Z5108 u78 78),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u107 Z2233 107),(R Z5623 u36 36),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3324⟩,⟨⟨Z724,Z4812,Z724,Z724⟩,⟨(R u94 Z1558 94),Z5220,(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨(R u49 Z2526 49),(R Z5794 u36 36),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4046,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1042,Z4937,Z1042,Z1042⟩,⟨Z1781,Z5381,Z1781,Z1781⟩,⟨(R u56 Z2852 56),Z7023,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z309,Z4430,Z309,Z309⟩,⟨Z1206,Z5035,Z1206,Z1206⟩,⟨(R Z2043 u111 111),Z5524,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u109 Z3147 109),Z7678,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z489,(R Z4752 u78 78),Z489,Z489⟩,⟨(R Z1381 u28 28),(R Z5131 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2299 45),Z5665,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3460⟩,⟨⟨(R u16 Z789 16),Z4832,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1579,Z5240,Z1579,Z1579⟩,⟨(R u49 Z2591 49),Z6054,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3763⟩⟩,⟨⟨⟨Z177,Z4120,Z177,Z177⟩,⟨Z1101,Z4965,Z1101,Z1101⟩,⟨Z1884,Z5424,Z1884,Z1884⟩,⟨(R u60 Z2958 60),Z7200,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z345,Z4550,Z345,Z345⟩,⟨Z1235,(R Z5066 u78 78),Z1235,Z1235⟩,⟨(R Z2098 u120 120),Z5550,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3211,Z7839,Z3211,Z3211⟩⟩,⟨⟨(R u43 Z531 43),Z4771,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1447 92),(R Z5156 u78 78),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 Z2336 45),Z5709,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3540⟩,⟨⟨Z908,Z4857,Z908,Z908⟩,⟨Z1602,Z5266,Z1602,Z1602⟩,⟨(R (R Z2679 u120 120) u124 124),Z6442,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,Z4903,Z986,Z986⟩,⟨Z1634,Z5314,Z1634,Z1634⟩,⟨Z2780,Z6879,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z227 65),(R Z4182 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1155,Z4991,Z1155,Z1155⟩,⟨Z1964,Z5465,Z1964,Z1964⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7429,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4620 u36 36),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1305,(R Z5092 u78 78),Z1305,Z1305⟩,⟨(R u43 Z2214 43),Z5602,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u60 Z3271 60)⟩,⟨⟨(R u45 Z628 45),Z4797,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u94 Z1498 94),Z5198,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u113 Z2512 113),(R Z5760 u36 36),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4008,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 Z1023 92),Z4922,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1731,Z5352,Z1731,Z1731⟩,⟨(R Z2834 u120 120),Z6967,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z286,(R Z4280 u36 36),Z286,Z286⟩,⟨Z1192,Z5013,Z1192,Z1192⟩,⟨Z1996,Z5508,Z1996,Z1996⟩,⟨(R u45 Z3108 45),Z7577,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u1 Z414 1),Z4737,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u92 Z1344 92) 94),(R Z5115 u78 78),(R u94 (R u92 Z1344 92) 94),(R u94 (R u92 Z1344 92) 94)⟩,⟨(R u107 Z2240 107),Z5636,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3339⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4816,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u94 Z1567 94),Z5224,(R u94 Z1567 94),(R u94 Z1567 94)⟩,⟨(R u113 Z2549 113),(R Z5801 u36 36),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4060,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1065,Z4946,Z1065,Z1065⟩,⟨(R u43 Z1802 43),(R Z5389 u36 36),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u56 Z2861 56),Z7033,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z329,(R Z4480 u36 36),Z329,Z329⟩,⟨(R u56 Z1211 56),Z5045,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R Z2048 u111 111),Z5531,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z3179,Z7682,Z3179,Z3179⟩⟩,⟨⟨Z501,(R Z4756 u78 78),Z501,Z501⟩,⟨(R Z1385 u28 28),(R Z5138 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2310 45),(R Z5672 u36 36),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4839,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1583,Z5247,Z1583,Z1583⟩,⟨(R u113 Z2605 113),Z6182,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3773⟩⟩,⟨⟨⟨Z183,(R Z4139 u78 78),Z183,Z183⟩,⟨Z1108,Z4969,Z1108,Z1108⟩,⟨Z1888,Z5433,Z1888,Z1888⟩,⟨Z2965,Z7234,Z2965,Z2965⟩⟩,⟨⟨Z349,(R Z4556 u36 36),Z349,Z349⟩,⟨Z1244,(R Z5073 u78 78),Z1244,Z1244⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5558 u36 36),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3236,Z7849,Z3236,Z3236⟩⟩,⟨⟨(R u107 Z547 107),(R Z4775 u36 36),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1456 92),(R (R Z5163 u36 36) u78 78),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5716,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3566⟩,⟨⟨Z931,Z4861,Z931,Z931⟩,⟨Z1607,Z5270,Z1607,Z1607⟩,⟨(R u113 Z2708 113),Z6682,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z941,(R Z4869 u36 36),Z941,Z941⟩,⟨Z1612,(R Z5278 u36 36),Z1612,Z1612⟩,⟨(R u113 Z2720 113),Z6779,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z188,(R Z4150 u78 78),Z188,Z188⟩,⟨(R u94 Z1132 94),Z4977,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u45 Z1899 45),Z5444,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2992,Z7280,Z2992,Z2992⟩⟩,⟨⟨Z356,Z4566,Z356,Z356⟩,⟨Z1254,(R Z5078 u78 78),Z1254,Z1254⟩,⟨Z2176,Z5576,Z2176,Z2176⟩,Z3246⟩,⟨⟨(R u107 Z558 107),Z4783,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R u92 Z1465 92) u124 124),(R Z5171 u78 78),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R Z5724 u36 36),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3977 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z995,(R Z4908 u78 78),Z995,Z995⟩,⟨(R u92 Z1656 92),Z5321,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨Z2785,Z6912,Z2785,Z2785⟩⟩,⟨⟨Z244,Z4213,Z244,Z244⟩,⟨Z1167,Z4996,Z1167,Z1167⟩,⟨Z1969,(R Z5473 u36 36),Z1969,Z1969⟩,⟨(R u107 Z3044 107),Z7488,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z385,Z4672,Z385,Z385⟩,⟨Z1327,(R Z5100 u78 78),Z1327,Z1327⟩,⟨(R u43 Z2224 43),Z5610,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u60 (R u56 Z3282 56) 60)⟩,⟨⟨(R u109 Z663 109),Z4802,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u94 Z1546 94),Z5207,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2517 113),Z5772,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3641⟩⟩,⟨⟨⟨Z87,Z4020,Z87,Z87⟩,⟨(R u92 Z1029 92),Z4927,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1771,(R Z5364 u36 36),Z1771,Z1771⟩,⟨(R u56 Z2841 56),Z6978,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z296,Z4344,Z296,Z296⟩,⟨Z1197,(R Z5021 u36 36),Z1197,Z1197⟩,⟨Z2025,Z5513,Z2025,Z2025⟩,⟨(R u45 Z3119 45),Z7641,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z459,(R Z4742 u36 36),Z459,Z459⟩,⟨(R u92 Z1349 92),(R Z5121 u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z5655,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3437⟩,⟨⟨(R u16 Z778 16),Z4825,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1572,Z5233,Z1572,Z1572⟩,⟨(R u113 Z2554 113),Z5826,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3718⟩⟩,⟨⟨⟨Z162,Z4084,Z162,Z162⟩,⟨Z1091,Z4955,Z1091,Z1091⟩,⟨Z1864,Z5407,Z1864,Z1864⟩,⟨(R u49 Z2902 49),Z7164,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z335,Z4514,Z335,Z335⟩,⟨(R u56 Z1220 56),(R Z5059 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2065 56),Z5540,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u94 Z3188 94),Z7709,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z509,(R Z4761 u78 78),Z509,Z509⟩,⟨(R u92 Z1395 92),(R Z5146 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2324 109),Z5685,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4847,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1588,Z5252,Z1588,Z1588⟩,⟨Z2628,Z6406,Z2628,Z2628⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,Z4877,Z967,Z967⟩,⟨Z1616,Z5286,Z1616,Z1616⟩,⟨(R u56 Z2737 56),Z6801,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z192,(R (R Z4155 u36 36) u78 78),Z192,Z192⟩,⟨(R u94 Z1138 94),Z4981,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u109 Z1931 109),Z5454,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2996 u124 124),Z7292,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z361 16),Z4586,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1284,(R Z5082 u78 78),Z1284,Z1284⟩,⟨(R Z2203 u110 110),Z5590,(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R Z3262 u111 111)⟩,⟨⟨Z593,Z4787,Z593,Z593⟩,⟨(R Z1489 u30 30),(R Z5181 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u49 Z2505 49),Z5741,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3982,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1002,(R (R Z4912 u36 36) u78 78),Z1002,Z1002⟩,⟨(R u94 Z1666 94),Z5330,(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R u56 Z2796 56),Z6916,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z263,Z4224,Z263,Z263⟩,⟨Z1179,(R Z5003 u36 36),Z1179,Z1179⟩,⟨Z1985,(R Z5480 u36 36),Z1985,Z1985⟩,⟨(R u60 Z3073 60),Z7520,(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩,⟨⟨Z392,Z4692,Z392,Z392⟩,⟨(R u94 (R u92 Z1334 92) 94),(R Z5105 u78 78),(R u94 (R u92 Z1334 92) 94),(R u94 (R u92 Z1334 92) 94)⟩,⟨(R u107 Z2229 107),(R Z5617 u36 36),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u112 Z3306 112)⟩,⟨⟨(R u16 Z673 16),Z4806,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u94 Z1552 94),Z5214,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2522,Z5788,Z2522,Z2522⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4042,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 Z1033 92),Z4931,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1778,Z5375,Z1778,Z1778⟩,⟨(R u56 Z2845 56),Z6988,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z300,Z4390,Z300,Z300⟩,⟨Z1202,(R Z5028 u36 36),Z1202,Z1202⟩,⟨Z2032,Z5521,Z2032,Z2032⟩,⟨(R u109 Z3134 109),Z7670,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z475,Z4749,Z475,Z475⟩,⟨Z1353,(R Z5128 u78 78),Z1353,Z1353⟩,⟨(R u112 (R u107 Z2273 107) 112),Z5662,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,Z3454⟩,⟨⟨(R u16 Z783 16),(R Z4829 u36 36),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1576,Z5237,Z1576,Z1576⟩,⟨(R u113 Z2558 113),Z5862,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3735⟩⟩,⟨⟨⟨Z172,Z4096,Z172,Z172⟩,⟨Z1096,Z4959,Z1096,Z1096⟩,⟨Z1876,Z5421,Z1876,Z1876⟩,⟨Z2942,Z7189,Z2942,Z2942⟩⟩,⟨⟨Z342,Z4528,Z342,Z342⟩,⟨Z1230,(R Z5063 u78 78),Z1230,Z1230⟩,⟨(R u112 Z2086 112),Z5544,(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨(R u94 Z3199 94),Z7817,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u43 Z519 43),Z4768,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1442 92),(R Z5150 u78 78),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z5697,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3525⟩,⟨⟨Z904,Z4851,Z904,Z904⟩,⟨Z1592,(R Z5259 u36 36),Z1592,Z1592⟩,⟨(R (R Z2675 u120 120) u124 124),Z6430,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,Z4888,Z983,Z983⟩,⟨Z1624,Z5301,Z1624,Z1624⟩,⟨Z2754,Z6835,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z213 1),(R Z4164 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1144,Z4985,Z1144,Z1144⟩,⟨Z1949,Z5462,Z1949,Z1949⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7415,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4600 u36 36),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1301,(R Z5089 u78 78),Z1301,Z1301⟩,⟨(R u43 Z2210 43),Z5598,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u56 Z3266 56)⟩,⟨⟨(R Z613 u80 80),Z4791,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u94 Z1493 94),Z5194,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u113 Z2509 113),(R Z5754 u36 36),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3998,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1020 92),(R Z4919 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5343 u36 36),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2829,Z6942,Z2829,Z2829⟩⟩,⟨⟨Z276,Z4252,Z276,Z276⟩,⟨Z1184,Z5010,Z1184,Z1184⟩,⟨(R Z1993 u110 110),Z5487,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R u60 (R Z3077 u28 28) 60),Z7566,(R u60 (R Z3077 u28 28) 60),(R u60 (R Z3077 u28 28) 60)⟩⟩,⟨⟨(R Z401 u80 80),Z4734,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u94 Z1339 94),(R Z5109 u78 78),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u107 Z2234 107),(R Z5624 u36 36),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3325⟩,⟨⟨(R u16 Z732 16),Z4813,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u94 Z1560 94),Z5221,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u49 Z2530 49),(R Z5795 u36 36),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1044,Z4939,Z1044,Z1044⟩,⟨Z1782,(R Z5382 u36 36),Z1782,Z1782⟩,⟨(R u56 Z2853 56),Z7026,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z310,Z4444,Z310,Z310⟩,⟨(R u56 Z1208 56),Z5036,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2044 u111 111),Z5525,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u109 Z3150 109),Z7679,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z495,(R Z4753 u78 78),Z495,Z495⟩,⟨(R Z1382 u28 28),(R Z5132 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2300 45),Z5666,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3464⟩,⟨⟨(R u16 Z791 16),Z4836,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1580,Z5241,Z1580,Z1580⟩,⟨(R u113 Z2602 113),Z6086,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3765⟩⟩,⟨⟨⟨Z178,(R Z4124 u78 78),Z178,Z178⟩,⟨Z1102,Z4966,Z1102,Z1102⟩,⟨Z1885,Z5425,Z1885,Z1885⟩,⟨(R u60 Z2959 60),Z7201,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z346,Z4552,Z346,Z346⟩,⟨Z1238,(R Z5067 u78 78),Z1238,Z1238⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5551 u36 36),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3232,Z7844,Z3232,Z3232⟩⟩,⟨⟨(R u43 Z532 43),Z4772,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1450 92),(R (R Z5157 u36 36) u78 78),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u45 Z2337 45),Z5710,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3553⟩,⟨⟨Z920,Z4858,Z920,Z920⟩,⟨Z1604,Z5267,Z1604,Z1604⟩,⟨(R (R Z2680 u120 120) u124 124),Z6446,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,(R Z4904 u78 78),Z989,Z989⟩,⟨(R (R Z1647 u28 28) u30 30),Z5315,(R (R Z1647 u28 28) u30 30),(R (R Z1647 u28 28) u30 30)⟩,⟨(R Z2781 u120 120),Z6883,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4184 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1160,Z4992,Z1160,Z1160⟩,⟨Z1965,Z5466,Z1965,Z1965⟩,⟨(R u43 Z3018 43),Z7430,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z372,Z4626,Z372,Z372⟩,⟨Z1307,(R (R Z5093 u36 36) u78 78),Z1307,Z1307⟩,⟨(R u43 Z2216 43),Z5606,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u56 Z3273 56)⟩,⟨⟨(R u45 Z634 45),Z4798,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u94 Z1500 94),(R Z5199 u36 36),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u113 Z2513 113),Z5762,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4010,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1024 92),Z4923,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1748,Z5353,Z1748,Z1748⟩,⟨(R Z2835 u120 120),Z6968,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z289,Z4288,Z289,Z289⟩,⟨Z1193,Z5014,Z1193,Z1193⟩,⟨Z2017,Z5509,Z2017,Z2017⟩,⟨(R u45 Z3111 45),Z7608,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u65 Z434 65),Z4738,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u92 Z1345 92) 94),(R Z5116 u78 78),(R u94 (R u92 Z1345 92) 94),(R u94 (R u92 Z1345 92) 94)⟩,⟨(R (R u107 Z2241 107) u111 111),Z5641,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3357⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4817 u36 36),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u94 (R Z1568 u78 78) 94),Z5225,(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,⟨(R u113 Z2550 113),(R Z5805 u36 36),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4070,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1070,Z4951,Z1070,Z1070⟩,⟨(R u107 Z1815 107),Z5391,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2862 56),Z7036,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z330,Z4488,Z330,Z330⟩,⟨(R u56 Z1214 56),Z5046,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2049,Z5532,Z2049,Z2049⟩,⟨(R Z3180 u30 30),Z7683,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z505,(R Z4757 u78 78),Z505,Z505⟩,⟨(R u92 Z1387 92),(R (R Z5139 u36 36) u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2311 45),(R Z5673 u36 36),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4840 u36 36),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1584,Z5248,Z1584,Z1584⟩,⟨(R u113 Z2613 113),Z6298,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3774⟩⟩,⟨⟨⟨Z184,(R Z4142 u78 78),Z184,Z184⟩,⟨Z1111,(R Z4970 u36 36),Z1111,Z1111⟩,⟨Z1889,(R Z5434 u36 36),Z1889,Z1889⟩,⟨Z2971,Z7236,Z2971,Z2971⟩⟩,⟨⟨Z350,Z4558,Z350,Z350⟩,⟨(R Z1249 u120 120),(R Z5074 u78 78),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5560,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3237,Z7851,Z3237,Z3237⟩⟩,⟨⟨(R u107 Z548 107),Z4776,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R u92 Z1461 92) u124 124),(R (R Z5164 u36 36) u78 78),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5717 u36 36),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3569⟩,⟨⟨Z932,Z4862,Z932,Z932⟩,⟨Z1608,Z5271,Z1608,Z1608⟩,⟨(R u113 Z2712 113),Z6705,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z954,(R Z4870 u36 36),Z954,Z954⟩,⟨Z1613,(R Z5279 u36 36),Z1613,Z1613⟩,⟨(R u113 Z2726 113),Z6781,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z189,(R Z4152 u78 78),Z189,Z189⟩,⟨(R u94 Z1135 94),Z4978,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u109 Z1918 109),(R Z5445 u36 36),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2993 u124 124),Z7285,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z358 16),Z4568,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1255,(R (R Z5079 u36 36) u78 78),Z1255,Z1255⟩,⟨Z2177,Z5586,Z2177,Z2177⟩,(R Z3258 u111 111)⟩,⟨⟨Z565,Z4784,Z565,Z565⟩,⟨Z1466,(R Z5172 u78 78),Z1466,Z1466⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),Z5726,(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3978 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z996,(R Z4909 u78 78),Z996,Z996⟩,⟨(R u92 Z1658 92),Z5325,(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R Z2786 u120 120),Z6913,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z247,Z4215,Z247,Z247⟩,⟨Z1173,Z5000,Z1173,Z1173⟩,⟨Z1970,(R Z5474 u36 36),Z1970,Z1970⟩,⟨(R u107 Z3045 107),Z7504,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z386,Z4685,Z386,Z386⟩,⟨(R (R Z1328 u28 28) u30 30),(R Z5101 u78 78),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u43 Z2225 43),Z5611,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u112 Z3293 112)⟩,⟨⟨(R u109 Z664 109),Z4803,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u94 Z1547 94),Z5208,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u113 Z2518 113),Z5773,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4024,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1030 92),(R Z4928 u36 36),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1772,Z5367,Z1772,Z1772⟩,⟨(R u56 Z2842 56),Z6979,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R Z297 u78 78),Z4378,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1198,(R Z5022 u36 36),Z1198,Z1198⟩,⟨Z2026,Z5514,Z2026,Z2026⟩,⟨(R u45 Z3121 45),Z7663,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z471,Z4743,Z471,Z471⟩,⟨(R u94 Z1350 94),(R Z5125 u78 78),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z5656,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,Z3439⟩,⟨⟨(R u16 Z779 16),Z4826,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1573,Z5234,Z1573,Z1573⟩,⟨(R u113 Z2555 113),Z5827,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3719⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4088 u36 36),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1093,Z4956,Z1093,Z1093⟩,⟨Z1867,Z5417,Z1867,Z1867⟩,⟨(R u113 Z2921 113),Z7165,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z336,Z4516,Z336,Z336⟩,⟨(R u56 Z1221 56),(R Z5060 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u112 Z2077 112),Z5541,(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨(R u94 Z3193 94),Z7806,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4762 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1412,(R Z5147 u78 78),Z1412,Z1412⟩,⟨(R u109 Z2325 109),Z5686,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3501⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4848,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1589,Z5256,Z1589,Z1589⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6418,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z968,Z4881,Z968,Z968⟩,⟨Z1617,Z5290,Z1617,Z1617⟩,⟨(R u56 Z2748 56),Z6821,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z193,(R (R Z4156 u36 36) u78 78),Z193,Z193⟩,⟨(R u94 Z1139 94),(R Z4982 u36 36),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1939,(R Z5455 u36 36),Z1939,Z1939⟩,⟨Z2997,Z7399,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z364 16),Z4588,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1286,(R Z5086 u78 78),Z1286,Z1286⟩,⟨(R Z2204 u110 110),Z5591,(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u92 Z594 92),Z4788,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1490 u30 30),(R Z5182 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2506 113),Z5742,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3984,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1005,(R Z4913 u78 78),Z1005,Z1005⟩,⟨(R u92 Z1669 92),(R Z5331 u36 36),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R u56 Z2797 56),Z6933,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z267,Z4228,Z267,Z267⟩,⟨Z1180,Z5004,Z1180,Z1180⟩,⟨Z1988,Z5481,Z1988,Z1988⟩,⟨(R u60 (R Z3074 u28 28) 60),Z7543,(R u60 (R Z3074 u28 28) 60),(R u60 (R Z3074 u28 28) 60)⟩⟩,⟨⟨Z395,Z4730,Z395,Z395⟩,⟨(R u92 Z1336 92),(R (R Z5106 u36 36) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2230 107),(R Z5618 u36 36),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨(R u16 Z682 16),Z4807,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u94 Z1554 94),Z5215,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u49 Z2524 49),(R Z5789 u36 36),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4043,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 Z1035 92),Z4935,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1779,Z5376,Z1779,Z1779⟩,⟨(R u56 Z2847 56),Z7012,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z304,Z4396,Z304,Z304⟩,⟨Z1203,Z5030,Z1203,Z1203⟩,⟨Z2038,Z5522,Z2038,Z2038⟩,⟨(R u109 Z3141 109),Z7672,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z478,Z4750,Z478,Z478⟩,⟨Z1360,(R (R Z5129 u36 36) u78 78),Z1360,Z1360⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z5663 u36 36),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3455⟩,⟨⟨(R u16 Z785 16),Z4830,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1577,(R Z5238 u36 36),Z1577,Z1577⟩,⟨(R u49 Z2579 49),Z5978,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3739⟩⟩,⟨⟨⟨Z175,Z4100,Z175,Z175⟩,⟨Z1098,Z4960,Z1098,Z1098⟩,⟨Z1879,(R Z5422 u36 36),Z1879,Z1879⟩,⟨Z2946,Z7190,Z2946,Z2946⟩⟩,⟨⟨Z343,Z4532,Z343,Z343⟩,⟨Z1232,(R (R Z5064 u36 36) u78 78),Z1232,Z1232⟩,⟨(R u112 Z2090 112),Z5545,(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨(R u94 Z3202 94),Z7829,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u43 Z522 43),Z4769,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1444 92),(R Z5151 u78 78),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 Z2334 45),Z5707,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3527⟩,⟨⟨Z906,Z4852,Z906,Z906⟩,⟨Z1600,Z5260,Z1600,Z1600⟩,⟨(R (R Z2676 u120 120) u124 124),Z6434,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,Z4892,Z984,Z984⟩,⟨Z1625,Z5302,Z1625,Z1625⟩,⟨Z2759,Z6860,Z2759,Z2759⟩⟩,⟨⟨(R u65 Z221 65),(R Z4166 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1148,Z4989,Z1148,Z1148⟩,⟨Z1956,Z5463,Z1956,Z1956⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7419,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4616 u36 36),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1302,(R Z5090 u78 78),Z1302,Z1302⟩,⟨(R u43 Z2212 43),(R Z5599 u36 36),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3268⟩,⟨⟨Z618,Z4792,Z618,Z618⟩,⟨(R u94 Z1494 94),Z5195,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u113 Z2510 113),(R Z5755 u36 36),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4004,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1021,(R Z4920 u78 78),Z1021,Z1021⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5350,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2831,Z6959,Z2831,Z2831⟩⟩,⟨⟨Z283,Z4262,Z283,Z283⟩,⟨Z1187,Z5011,Z1187,Z1187⟩,⟨(R Z1994 u110 110),Z5492,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u60 (R Z3078 u28 28) 60),Z7570,(R u60 (R Z3078 u28 28) 60),(R u60 (R Z3078 u28 28) 60)⟩⟩,⟨⟨(R Z404 u80 80),Z4735,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u94 Z1340 94),(R Z5113 u78 78),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u107 Z2238 107),Z5626,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3328⟩,⟨⟨Z750,Z4814,Z750,Z750⟩,⟨(R u94 Z1563 94),Z5222,(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u49 Z2531 49),(R Z5796 u36 36),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4052 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1056,Z4942,Z1056,Z1056⟩,⟨Z1784,(R Z5384 u36 36),Z1784,Z1784⟩,⟨(R u56 Z2858 56),Z7031,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z320,Z4448,Z320,Z320⟩,⟨Z1209,Z5040,Z1209,Z1209⟩,⟨(R Z2046 u111 111),Z5526,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z3153,Z7680,Z3153,Z3153⟩⟩,⟨⟨Z499,(R Z4754 u78 78),Z499,Z499⟩,⟨(R Z1383 u28 28),(R Z5136 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2301 45),Z5670,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3465⟩,⟨⟨(R u16 Z794 16),Z4837,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1581,Z5245,Z1581,Z1581⟩,⟨(R u113 Z2603 113),Z6089,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3767⟩⟩,⟨⟨⟨Z180,(R Z4128 u78 78),Z180,Z180⟩,⟨Z1105,Z4967,Z1105,Z1105⟩,⟨Z1886,Z5429,Z1886,Z1886⟩,⟨(R u60 Z2961 60),Z7215,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z347,(R Z4553 u36 36),Z347,Z347⟩,⟨Z1239,(R Z5071 u78 78),Z1239,Z1239⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5553 u36 36),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3234,Z7846,Z3234,Z3234⟩⟩,⟨⟨(R u107 Z542 107),Z4773,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1451 92),(R (R Z5158 u36 36) u78 78),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u45 Z2338 45),Z5711,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3559⟩,⟨⟨Z927,(R Z4859 u36 36),Z927,Z927⟩,⟨Z1605,(R Z5268 u36 36),Z1605,Z1605⟩,⟨(R u49 Z2694 49),Z6622,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z990,(R Z4905 u78 78),Z990,Z990⟩,⟨(R u94 (R u92 Z1652 92) 94),Z5316,(R u94 (R u92 Z1652 92) 94),(R u94 (R u92 Z1652 92) 94)⟩,⟨(R Z2782 u120 120),Z6897,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4186 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1161,(R Z4993 u36 36),Z1161,Z1161⟩,⟨Z1966,Z5467,Z1966,Z1966⟩,⟨(R u107 Z3037 107),Z7442,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z376,Z4628,Z376,Z376⟩,⟨Z1315,(R Z5094 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2217 43),Z5607,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u60 (R u56 Z3275 56) 60)⟩,⟨⟨(R u109 Z657 109),Z4799,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1506,Z5200,Z1506,Z1506⟩,⟨(R u113 Z2514 113),Z5766,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4012,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,Z4924,Z1025,Z1025⟩,⟨(R Z1754 u36 36),(R Z5354 u36 36),(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨(R Z2836 u120 120),Z6974,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z292,Z4290,Z292,Z292⟩,⟨Z1194,Z5015,Z1194,Z1194⟩,⟨Z2018,Z5510,Z2018,Z2018⟩,⟨(R u45 Z3113 45),Z7610,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u65 Z437 65),Z4739,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R u92 Z1346 92) 94),(R Z5117 u78 78),(R u94 (R u92 Z1346 92) 94),(R u94 (R u92 Z1346 92) 94)⟩,⟨Z2242,Z5642,Z2242,Z2242⟩,Z3378⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4819,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u94 (R Z1569 u78 78) 94),(R Z5226 u36 36),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u113 Z2551 113),(R Z5806 u36 36),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3713⟩⟩,⟨⟨⟨Z139,Z4072,Z139,Z139⟩,⟨Z1076,Z4952,Z1076,Z1076⟩,⟨(R u107 Z1818 107),Z5396,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 Z2864 56),Z7051,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z331,Z4492,Z331,Z331⟩,⟨(R u56 Z1216 56),Z5056,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2052 56),(R Z5533 u36 36),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z3181 u30 30),Z7684,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4758 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1388 92),(R Z5140 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2312 45),(R Z5678 u36 36),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4841,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1585,(R Z5249 u36 36),Z1585,Z1585⟩,⟨(R u113 Z2614 113),Z6302,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3813⟩⟩,⟨⟨⟨Z185,(R Z4144 u78 78),Z185,Z185⟩,⟨Z1114,Z4971,Z1114,Z1114⟩,⟨Z1890,Z5435,Z1890,Z1890⟩,⟨Z2978,Z7237,Z2978,Z2978⟩⟩,⟨⟨Z351,Z4560,Z351,Z351⟩,⟨(R Z1251 u120 120),(R Z5075 u78 78),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2155,Z5565,Z2155,Z2155⟩,⟨Z3239,Z7852,Z3239,Z3239⟩⟩,⟨⟨(R u107 Z551 107),Z4777,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u92 Z1462 92) u124 124),(R Z5165 u78 78),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5718 u36 36),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3570⟩,⟨⟨Z933,Z4866,Z933,Z933⟩,⟨Z1609,Z5275,Z1609,Z1609⟩,⟨(R u113 Z2713 113),Z6727,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z959,(R Z4874 u36 36),Z959,Z959⟩,⟨Z1614,(R Z5283 u36 36),Z1614,Z1614⟩,⟨Z2731,Z6788,Z2731,Z2731⟩⟩,⟨⟨Z190,(R (R Z4153 u36 36) u78 78),Z190,Z190⟩,⟨(R u94 Z1136 94),Z4979,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u109 Z1924 109),Z5446,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2994 u124 124),Z7288,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z359,Z4582,Z359,Z359⟩,⟨Z1279,(R Z5080 u78 78),Z1279,Z1279⟩,⟨Z2178,Z5587,Z2178,Z2178⟩,(R Z3260 u111 111)⟩,⟨⟨(R u16 Z576 16),Z4785,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1487 u30 30),(R Z5176 u78 78),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),Z5731,(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3979 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,(R Z4910 u78 78),Z999,Z999⟩,⟨(R u94 (R u92 Z1662 92) 94),Z5326,(R u94 (R u92 Z1662 92) 94),(R u94 (R u92 Z1662 92) 94)⟩,⟨Z2787,Z6914,Z2787,Z2787⟩⟩,⟨⟨Z261,Z4216,Z261,Z261⟩,⟨Z1177,Z5001,Z1177,Z1177⟩,⟨Z1976,(R Z5475 u36 36),Z1976,Z1976⟩,⟨(R Z3047 u124 124),Z7507,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z389,Z4687,Z389,Z389⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5103 u78 78),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),Z5615,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3294⟩,⟨⟨(R Z665 u78 78),(R Z4804 u36 36),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u94 Z1549 94),Z5212,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2519 113),Z5777,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4028,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1031,Z4929,Z1031,Z1031⟩,⟨Z1774,(R Z5373 u36 36),Z1774,Z1774⟩,⟨(R u56 Z2843 56),Z6980,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4382,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1199,(R Z5023 u36 36),Z1199,Z1199⟩,⟨Z2028,Z5519,Z2028,Z2028⟩,⟨(R u45 Z3124 45),Z7665,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z472,Z4744,Z472,Z472⟩,⟨(R u94 Z1351 94),(R Z5126 u78 78),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u107 Z2270 107),Z5657,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3451⟩,⟨⟨(R u16 Z780 16),Z4827,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1574,Z5235,Z1574,Z1574⟩,⟨(R u113 Z2556 113),Z5837,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3722⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4090,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1094,(R Z4957 u36 36),Z1094,Z1094⟩,⟨Z1870,Z5419,Z1870,Z1870⟩,⟨(R u113 Z2928 113),Z7170,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z340,(R Z4518 u36 36),Z340,Z340⟩,⟨Z1228,(R Z5061 u78 78),Z1228,Z1228⟩,⟨(R u112 Z2080 112),(R Z5542 u36 36),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z3195,Z7810,Z3195,Z3195⟩⟩,⟨⟨(R Z511 u78 78),(R Z4766 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1440 92),(R (R Z5148 u36 36) u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 Z2326 109),Z5687,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3517⟩,⟨⟨Z883,Z4849,Z883,Z883⟩,⟨Z1590,Z5257,Z1590,Z1590⟩,⟨(R u60 (R u56 Z2639 56) 60),Z6422,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,Z4882,Z970,Z970⟩,⟨Z1618,Z5292,Z1618,Z1618⟩,⟨(R u56 Z2749 56),Z6824,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z194,(R Z4158 u78 78),Z194,Z194⟩,⟨Z1140,Z4983,Z1140,Z1140⟩,⟨Z1943,Z5456,Z1943,Z1943⟩,⟨(R Z2998 u124 124),Z7406,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z365,(R Z4592 u36 36),Z365,Z365⟩,⟨Z1292,(R Z5087 u78 78),Z1292,Z1292⟩,⟨Z2205,Z5596,Z2205,Z2205⟩,Z3264⟩,⟨⟨(R u92 Z605 92),Z4789,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1491 u30 30),(R Z5192 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2507 113),Z5752,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3986,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,(R Z4914 u78 78),Z1008,Z1008⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5334,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2807,Z6934,Z2807,Z2807⟩⟩,⟨⟨Z268,Z4232,Z268,Z268⟩,⟨Z1181,Z5005,Z1181,Z1181⟩,⟨(R Z1990 u110 110),Z5482,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u60 (R Z3075 u28 28) 60),Z7544,(R u60 (R Z3075 u28 28) 60),(R u60 (R Z3075 u28 28) 60)⟩⟩,⟨⟨Z398,Z4732,Z398,Z398⟩,⟨(R u92 Z1337 92),(R Z5107 u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2232 107),(R Z5619 u36 36),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3322⟩,⟨⟨(R Z696 u30 30),Z4811,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u94 Z1556 94),Z5216,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u49 Z2525 49),(R Z5790 u36 36),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4044,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1038,Z4936,Z1038,Z1038⟩,⟨Z1780,Z5380,Z1780,Z1780⟩,⟨(R u56 Z2851 56),Z7015,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z308,Z4420,Z308,Z308⟩,⟨(R u56 Z1205 56),Z5034,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2041,(R Z5523 u36 36),Z2041,Z2041⟩,⟨(R u109 Z3143 109),Z7676,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z488,(R Z4751 u78 78),Z488,Z488⟩,⟨Z1371,(R Z5130 u78 78),Z1371,Z1371⟩,⟨(R u107 Z2277 107),Z5664,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3458⟩,⟨⟨(R u16 Z788 16),Z4831,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1578,Z5239,Z1578,Z1578⟩,⟨(R u49 Z2588 49),Z6050,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3756⟩⟩,⟨⟨⟨Z176,Z4116,Z176,Z176⟩,⟨Z1099,Z4964,Z1099,Z1099⟩,⟨Z1882,Z5423,Z1882,Z1882⟩,⟨(R u60 Z2949 60),Z7198,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z344,Z4548,Z344,Z344⟩,⟨Z1233,(R Z5065 u78 78),Z1233,Z1233⟩,⟨(R u112 Z2093 112),Z5549,(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R Z3205 u110 110),Z7831,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u43 Z528 43),Z4770,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u92 Z1445 92),(R Z5155 u78 78),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u45 Z2335 45),(R Z5708 u36 36),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3533⟩,⟨⟨Z907,Z4853,Z907,Z907⟩,⟨Z1601,Z5262,Z1601,Z1601⟩,⟨(R Z2677 u120 120),Z6438,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,Z4893,Z985,Z985⟩,⟨(R u16 Z1633 16),Z5312,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2779,Z6875,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z225 65),(R Z4168 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1154,Z4990,Z1154,Z1154⟩,⟨Z1962,(R Z5464 u36 36),Z1962,Z1962⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7426,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4618 u36 36),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1304,(R Z5091 u78 78),Z1304,Z1304⟩,⟨(R u43 Z2213 43),Z5601,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u60 (R u56 Z3269 56) 60)⟩,⟨⟨(R u45 Z622 45),Z4793,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u94 Z1497 94),Z5196,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u113 Z2511 113),(R Z5759 u36 36),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4006,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1022,Z4921,Z1022,Z1022⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5351,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2833,Z6963,Z2833,Z2833⟩⟩,⟨⟨Z285,Z4274,Z285,Z285⟩,⟨Z1190,(R Z5012 u36 36),Z1190,Z1190⟩,⟨(R Z1995 u110 110),Z5497,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z3105,Z7574,Z3105,Z3105⟩⟩,⟨⟨(R Z405 u80 80),Z4736,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1343,(R Z5114 u78 78),Z1343,Z1343⟩,⟨(R u107 Z2239 107),Z5630,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3337⟩,⟨⟨Z764,Z4815,Z764,Z764⟩,⟨(R u94 (R Z1566 u78 78) 94),Z5223,(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R u49 Z2532 49),(R Z5800 u36 36),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4056,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1057,Z4944,Z1057,Z1057⟩,⟨(R u43 Z1801 43),(R Z5388 u36 36),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u56 Z2859 56),Z7032,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z328,Z4474,Z328,Z328⟩,⟨(R u56 Z1210 56),Z5041,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2047 u111 111),Z5530,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z3158,Z7681,Z3158,Z3158⟩⟩,⟨⟨Z500,(R Z4755 u78 78),Z500,Z500⟩,⟨(R Z1384 u28 28),(R Z5137 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2309 45),Z5671,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4838,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1582,Z5246,Z1582,Z1582⟩,⟨(R u113 Z2604 113),Z6118,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3771⟩⟩,⟨⟨⟨Z182,(R Z4137 u78 78),Z182,Z182⟩,⟨Z1107,Z4968,Z1107,Z1107⟩,⟨Z1887,Z5430,Z1887,Z1887⟩,⟨(R u60 Z2962 60),Z7223,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z348,(R Z4555 u36 36),Z348,Z348⟩,⟨Z1241,(R Z5072 u78 78),Z1241,Z1241⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5557 u36 36),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3235,Z7848,Z3235,Z3235⟩⟩,⟨⟨(R u107 Z545 107),Z4774,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1453 92),(R (R Z5159 u36 36) u78 78),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u45 Z2339 45),Z5715,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3564⟩,⟨⟨Z930,Z4860,Z930,Z930⟩,⟨Z1606,Z5269,Z1606,Z1606⟩,⟨(R u49 Z2700 49),Z6678,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3974,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z992,(R Z4906 u78 78),Z992,Z992⟩,⟨(R u94 Z1653 94),Z5317,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R Z2783 u120 120),Z6902,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4188 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1164,Z4994,Z1164,Z1164⟩,⟨Z1967,Z5471,Z1967,Z1967⟩,⟨(R u107 Z3041 107),Z7480,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z380,Z4652,Z380,Z380⟩,⟨Z1316,(R Z5095 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2222 43),(R Z5608 u36 36),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u60 Z3277 60)⟩,⟨⟨(R u109 Z659 109),Z4800,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1507,Z5202,Z1507,Z1507⟩,⟨(R u113 Z2515 113),Z5767,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4014 u36 36),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1026 92),Z4925,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R Z1755 u36 36),Z5362,(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨(R Z2837 u120 120),Z6975,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4292,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1195,Z5019,Z1195,Z1195⟩,⟨Z2020,Z5511,Z2020,Z2020⟩,⟨(R u45 Z3115 45),Z7629,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u65 Z440 65),Z4740,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1347 92),(R (R Z5118 u36 36) u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z5652,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3395⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4820,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u94 (R Z1570 u78 78) 94),Z5227,(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R u113 Z2552 113),(R Z5816 u36 36),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3715⟩⟩,⟨⟨⟨Z141,Z4080,Z141,Z141⟩,⟨Z1089,Z4953,Z1089,Z1089⟩,⟨(R u107 Z1819 107),Z5397,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2865 56),Z7113,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z332,Z4510,Z332,Z332⟩,⟨(R u56 Z1217 56),(R Z5057 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2053,Z5534,Z2053,Z2053⟩,⟨(R Z3182 u30 30),Z7686,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4759 u36 36) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1391 92),(R Z5141 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2322 109),(R Z5679 u36 36),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4842,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1586,Z5250,Z1586,Z1586⟩,⟨(R u113 Z2616 113),Z6350,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3823⟩⟩,⟨⟨⟨Z186,(R Z4146 u78 78),Z186,Z186⟩,⟨(R Z1119 u30 30),Z4972,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u45 Z1892 45),Z5441,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2989,Z7270,Z2989,Z2989⟩⟩,⟨⟨Z353,Z4562,Z353,Z353⟩,⟨(R Z1252 u120 120),(R Z5076 u78 78),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2169,Z5566,Z2169,Z2169⟩,Z3241⟩,⟨⟨(R u107 Z556 107),Z4778,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R u92 Z1463 92) u124 124),(R Z5166 u78 78),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u112 Z2478 112),(R Z5719 u36 36),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3572⟩,⟨⟨Z934,Z4867,Z934,Z934⟩,⟨Z1610,Z5276,Z1610,Z1610⟩,⟨(R u113 Z2718 113),Z6762,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29262 ok29262)
