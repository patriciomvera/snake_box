import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s24457 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7379409283991684235292) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 7748371179367729233934) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710733) (lf 1062977068562481220) (lf 59928551710733) (lf 59928551710733)) (lf 136355885383860)) (node (node (lf 112710479093899) (lf 7379481348182792060968) (lf 112710479093899) (lf 112710479093899)) (node (lf 105015105872015) (lf 127556637589524) (lf 105015105872015) (lf 105015105872015)) (lf 64327135158293) (lf 3391773)) (node (node (lf 1946361877) (lf 945844441963970574) (lf 1946361877) (lf 1946361877)) (node (lf 12416524441) (lf 16510681110) (lf 12416524441) (lf 12416524441)) (lf 138003676356819) (lf 3424633)) (node (node (lf 85837127663781805736280076) (lf 882796795557085192) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 9003074047650059616292) (lf 1663171) (lf 1663171)) (lf 16443547845) (lf 8043564121643404345360))) (node (node (node (lf 13221798021) (lf 7600842270470639566876) (lf 13221798021) (lf 13221798021)) (node (lf 32438747504683) (lf 135253218934798) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793800333) (lf 1126015368852095058) (lf 121509793800333) (lf 121509793800333)) (lf 136905641238713)) (node (node (lf 25840603766799) (lf 8043744281021662281772) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879686313) (lf 945840589646282774) (lf 11879686313) (lf 11879686313)) (lf 134704470204565) (lf 3244331)) (node (node (lf 954862087250813060) (lf 88521021014038) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 138001528610971) (lf 945847191548346394) (lf 138001528610971) (lf 138001528610971)) (lf 6241820701) (lf 981891931754414110)) (node (node (lf 34636696870935) (lf 1107966881589002252) (lf 34636696870935) (lf 34636696870935)) (node (lf 113812943986823) (lf 135253084913732) (lf 113812943986823) (lf 113812943986823)) (lf 16846266603) (lf 8043699229632225706000))) (node (node (node (lf 92919001325703) (lf 6862963501421172195358) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538124849165) (lf 135249862508564) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609439662223) (lf 9003074072938827055186) (lf 122609439662223) (lf 122609439662223)) (lf 16846348479)) (node (node (lf 6420178585566483398790) (lf 981886981670387770) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987297813) (lf 129753513033750) (lf 64324987297813) (lf 64324987297813)) (lf 1108007568621101266) (lf 3195205)) (node (node (lf 84628054252200188107210760) (lf 882794047985975322) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12684992669) (lf 1107996569342918682) (lf 12684992669) (lf 12684992669)) (lf 14967038159) (lf 5829873768000938803216)) (node (node (lf 270361) (lf 945847190608822284) (lf 270361) (lf 270361)) (node (lf 119310502125705) (lf 1126015366704611410) (lf 119310502125705) (lf 119310502125705)) (lf 132507057823917) (lf 7526983234382605828120))) (node (node (node (lf 11476787339) (lf 8855274911780210950174) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884109) (lf 127554490105876) (lf 130304812884109) (lf 130304812884109)) (lf 16174948557) (lf 3211529)) (node (node (lf 114908697059465) (lf 725160913262510092) (lf 114908697059465) (lf 114908697059465)) (node (lf 16577405111) (lf 1126007667169984534) (lf 16577405111) (lf 16577405111)) (lf 14564270233) (lf 3440993)) (node (node (lf 102815008792731) (lf 115459862306898) (lf 102815008792731) (lf 102815008792731)) (node (lf 516153) (lf 135251071631396) (lf 516153) (lf 516153)) (lf 1810593) (lf 6862900443329807499280)) (node (node (lf 810742502202318980) (lf 135255500619788) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 181425459003467) (lf 1044950573680050218) (lf 181425459003467) (lf 181425459003467)) (lf 132507057856689) (lf 7379508360984463310872)))) (node (node (node (node (lf 1597575) (lf 7895918118056491204636) (lf 1597575) (lf 1597575)) (node (lf 128105521160359) (lf 909818393724010510) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912724082885) (lf 9003074065242245660740) (lf 114912724082885) (lf 114912724082885)) (lf 16712130775)) (node (node (lf 112709673787525) (lf 6862972516317008347180) (lf 112709673787525) (lf 112709673787525)) (node (lf 855780697969082510) (lf 8707809040083765051412) (lf 855780697969082510) (lf 855780697969082510)) (lf 102762974726248130400632852) (lf 3522845)) (node (node (lf 5704687637) (lf 725164212334313492) (lf 5704687637) (lf 5704687637)) (node (lf 67624193450011) (lf 135256305729558) (lf 67624193450011) (lf 67624193450011)) (lf 138003407855819) (lf 3244411)) (node (node (lf 103914386186381) (lf 1062940780652232712) (lf 103914386186381) (lf 103914386186381)) (node (lf 178126521434181) (lf 909820594357878826) (lf 178126521434181) (lf 178126521434181)) (lf 132506789388489) (lf 8043600150440423374864))) (node (node (node (lf 13355786375) (lf 8043618171436002656284) (lf 13355786375) (lf 13355786375)) (node (lf 163831125229611) (lf 1062977064938602510) (lf 163831125229611) (lf 163831125229611)) (node (lf 8117504253868195217548) (lf 1099008064738984044) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1121530463204868280)) (node (node (lf 1215997190170869775) (lf 927837189072076846) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16174686377) (lf 882795691481792534) (lf 16174686377) (lf 16174686377)) (lf 9002984002601856041108) (lf 3391789)) (node (node (lf 5838675991) (lf 107762944606230) (lf 5838675991) (lf 5838675991)) (node (lf 138001260044443) (lf 891806195042828314) (lf 138001260044443) (lf 138001260044443)) (lf 14832853197) (lf 954870335869190202)) (node (node (lf 52231030431771) (lf 945832893064855564) (lf 52231030431771) (lf 52231030431771)) (node (lf 7896134315035445444742) (lf 15570878630) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16846250155) (lf 5829873772398985314328))) (node (node (node (lf 110512261111941) (lf 8855211861385427648542) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318390292621) (lf 7748326146669990330388) (lf 97318390292621) (lf 97318390292621)) (node (lf 999913480378728590) (lf 135255769809004) (lf 999913480378728590) (lf 999913480378728590)) (lf 16779034814)) (node (node (lf 7600842271574581174406) (lf 10805583894) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12685058213) (lf 882798990016725014) (lf 12685058213) (lf 12685058213)) (lf 5973401625) (lf 3162443)) (node (node (lf 972878685320454292) (lf 127554154610714) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 4228309023) (lf 1099005862762938394) (lf 4228309023) (lf 4228309023)) (lf 14966972575) (lf 6715317483540607893520)) (node (node (lf 1319065) (lf 7748398199865981878284) (lf 1319065) (lf 1319065)) (node (lf 128107668906181) (lf 1099008062591500396) (lf 128107668906181) (lf 128107668906181)) (lf 1080994218402152620) (lf 6420223625954293252120))) (node (node (node (lf 13624500363) (lf 7600977379558972555294) (lf 13624500363) (lf 13624500363)) (node (lf 8707709976289488486540) (lf 7231889370199221420052) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 16174948497) (lf 3326221)) (node (node (lf 114910844559501) (lf 91270270779404) (lf 114910844559501) (lf 114910844559501)) (node (lf 16577388711) (lf 129755660517398) (lf 16577388711) (lf 16577388711)) (lf 50033349713947) (lf 3178861)) (node (node (lf 120409073868939) (lf 135251340042282) (lf 120409073868939) (lf 120409073868939)) (node (lf 1564857) (lf 1107993271479074852) (lf 1564857) (lf 1564857)) (lf 999920078052524192) (lf 8043492064049366286352)) (node (node (lf 1026919682631049348) (lf 91268994744334) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 113813212455051) (lf 1062977066817650730) (lf 113813212455051) (lf 113813212455051)) (lf 132506990543024) (lf 7379535382582227583000)))) (node (node (node (node (lf 10000343173) (lf 6641584557038233780252) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 891806194237521934) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871749) (lf 127556906434634) (lf 130305886871749) (lf 130305886871749)) (lf 136356019486902)) (node (node (lf 112711552966797) (lf 7527109346167288709164) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719377) (lf 1099005862360285204) (lf 3288719377) (lf 3288719377)) (lf 134705007206611) (lf 3178789)) (node (node (lf 117110136316053) (lf 882794047583322132) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685107355) (lf 891802896507895834) (lf 12685107355) (lf 12685107355)) (lf 9224371956933029675210) (lf 3416479)) (node (node (lf 121506572181645) (lf 8707809033486695284744) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377247941) (lf 135251340083242) (lf 125908377247941) (lf 125908377247941)) (lf 136905372803241) (lf 8043618164838932889616))) (node (node (node (lf 1122313) (lf 8043744272225569259548) (lf 1122313) (lf 1122313)) (node (lf 1053937981860438154) (lf 693635708220522516) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8707854109071898083468) (lf 1062977068965134410) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 207815952777274)) (node (node (lf 96216999387275) (lf 7896107283534492270646) (lf 96216999387275) (lf 96216999387275)) (node (lf 12483739828) (lf 135250936365078) (lf 12483739828) (lf 12483739828)) (lf 119311441748167) (lf 3375425)) (node (node (lf 3691241495) (lf 15570575382) (lf 3691241495) (lf 3691241495)) (node (lf 4094074909) (lf 1107993270807986202) (lf 4094074909) (lf 4094074909)) (lf 14832738461) (lf 6420151563962208682000)) (node (node (lf 86441664369572614550765582) (lf 1044919785340747788) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646665) (lf 137452242387066) (lf 1646665) (lf 1646665)) (lf 68727060930637) (lf 7379400274593406222360))) (node (node (node (lf 7379454317793297612932) (lf 8043564129339985739806) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304812884139) (lf 891802896105242644) (lf 130304812884139) (lf 130304812884139)) (lf 5436448785) (lf 1056881)) (node (node (lf 44531361898509) (lf 725160912994074632) (lf 44531361898509) (lf 44531361898509)) (node (lf 16443154597) (lf 1062942977795899414) (lf 16443154597) (lf 16443154597)) (lf 14564384981) (lf 3342667)) (node (node (lf 32437673631771) (lf 135250266038298) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564859) (lf 1108019659087446042) (lf 1564859) (lf 1564859)) (lf 729169) (lf 7600761199080276983824)) (node (node (lf 160532187643941) (lf 945864782794866700) (lf 160532187643941) (lf 160532187643941)) (node (lf 8560226109437932765320) (lf 891820489767944234) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1080994217999302828) (lf 7895963151853741735960))) (node (node (node (lf 42334217707533) (lf 8043708244528061857822) (lf 42334217707533) (lf 42334217707533)) (node (lf 34637770743823) (lf 8707628896098669903892) (lf 34637770743823) (lf 34637770743823)) (lf 120410953392339) (lf 3293455)) (node (node (lf 7674638256168252833928) (lf 945844441829752844) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639513) (lf 127556905418774) (lf 8120639513) (lf 8120639513)) (lf 104576584825608357357961242) (lf 3285391)) (node (node (lf 981886983818403978) (lf 115462009790546) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1548465) (lf 135253219115044) (lf 1548465) (lf 1548465)) (lf 15705342146) (lf 6715389541134645952528)) (node (node (lf 95668787273862) (lf 1098956382188781582) (lf 95668787273862) (lf 95668787273862)) (node (lf 8634004080183119200394) (lf 1108019660161187882) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68727329169461) (lf 7896107267041817853976)))) (node (node (node (node (lf 11074117765) (lf 7600833263271384809500) (lf 11074117765) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 9224254820455253835790) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130305886871693) (lf 127557443305554) (lf 130305886871693) (lf 130305886871693)) (lf 136905775554777)) (node (node (lf 7527046286980976582794) (lf 8043699245025388494892) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702701) (lf 91269800083478) (lf 11879702701) (lf 11879702701)) (lf 134704470319253) (lf 3326245)) (node (node (lf 117110136283269) (lf 127554154561556) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819325099) (lf 765703206453198874) (lf 12819325099) (lf 12819325099)) (lf 9224371956382669815962) (lf 3539325)) (node (node (lf 8117414157133615939724) (lf 9003074032256896827400) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8412634141899923931268) (lf 945863685028069444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1117024664621449384) (lf 9150485859658302554128))) (node (node (node (lf 40134926082057) (lf 6715371534432717832222) (lf 40134926082057) (lf 40134926082057)) (node (lf 24741897609229) (lf 108861583441940) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858300615) (lf 1108019662308671562) (lf 114912858300615) (lf 114912858300615)) (lf 138004414546106)) (node (node (lf 113811198713999) (lf 8855355991966666555450) (lf 113811198713999) (lf 113811198713999)) (node (lf 1523894) (lf 13288914966) (lf 1523894) (lf 1523894)) (lf 135804653068499) (lf 3506497)) (node (node (lf 31337759301641) (lf 137449758998550) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107373) (lf 1062958374046236698) (lf 12685107373) (lf 12685107373)) (lf 14967070935) (lf 7600743184681767469072)) (node (node (lf 999903581619609742) (lf 765703205513674764) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 110514274869385) (lf 127557443043410) (lf 110514274869385) (lf 110514274869385)) (lf 1639371844329504812) (lf 6198817661073102192664))) (node (node (node (lf 10403029131) (lf 7379517371482252951582) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577741) (lf 882796796362391572) (lf 130304007577741) (lf 130304007577741)) (lf 14027448521) (lf 3449251)) (node (node (lf 79724190736521) (lf 882794046778015752) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322458773) (lf 945863679390810134) (lf 134702322458773) (lf 134702322458773)) (lf 14564368585) (lf 3539291)) (node (node (lf 50031738724379) (lf 127554355994660) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819226783) (lf 909818395200405540) (lf 12819226783) (lf 12819226783)) (lf 1827025) (lf 8855139796094808195088)) (node (node (lf 125905692598437) (lf 8707809035685718540300) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663051) (lf 945864784808132650) (lf 1663051) (lf 1663051)) (lf 7584194641) (lf 8043555118842196099096))) (node (node (node (lf 1207006484530069517) (lf 8855419026968287068190) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 97318524477583) (lf 7748515297854340235284) (lf 97318524477583) (lf 97318524477583)) (lf 119861130453186) (lf 3522833)) (node (node (lf 221207) (lf 725164211931660302) (lf 221207) (lf 221207)) (node (lf 16711622839) (lf 1098993765584617494) (lf 16711622839) (lf 16711622839)) (lf 121510733439131) (lf 3178869)) (node (node (lf 51129237069837) (lf 1062964971585765458) (lf 51129237069837) (lf 51129237069837)) (node (lf 1450145) (lf 1108000968060583972) (lf 1450145) (lf 1450145)) (lf 15638241445) (lf 7822194185559232315408)) (node (node (lf 10920724719606218129416) (lf 891797398144368654) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 59928820162635) (lf 135253219377220) (lf 59928820162635) (lf 59928820162635)) (lf 136905641205941) (lf 8043744270026546003992))))) (node (node (node (node (node (lf 1138821) (lf 7526983236581629083676) (lf 1138821) (lf 1138821)) (node (lf 97318121824393) (lf 8707601871202370748430) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388872717) (lf 1099005865581510724) (lf 44535388872717) (lf 44535388872717)) (lf 136355885252788)) (node (node (lf 112711552835723) (lf 7822230227550390878248) (lf 112711552835723) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 135253218983956) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 64327403610181) (lf 3440925)) (node (node (lf 5704458261) (lf 1098966829294845966) (lf 5704458261) (lf 5704458261)) (node (lf 16711622825) (lf 1099008059235991574) (lf 16711622825) (lf 16711622825)) (lf 122610245066907) (lf 3449251)) (node (node (lf 86322065875085) (lf 909818393321357320) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 1108015261711958052) (lf 1728707) (lf 1728707)) (lf 16443547813) (lf 6862999522521609830416))) (node (node (node (lf 7231862348606289805445) (lf 7822203199355556839452) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1342104577880981547) (lf 1044950571801001998) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 130305886822541) (lf 129757942956140) (lf 130305886822541) (lf 130305886822541)) (lf 1121531563521933528)) (node (node (lf 43432789811215) (lf 7600878309163263246382) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686289) (lf 135250265194518) (lf 11879686289) (lf 11879686289)) (lf 9003002018649834406084) (lf 3260715)) (node (node (lf 954862087519248516) (lf 90170758299670) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12550758555) (lf 127554490155034) (lf 12550758555) (lf 12550758555)) (lf 6241755165) (lf 954870334929666092)) (node (node (lf 52228882915351) (lf 91268860526604) (lf 52228882915351) (lf 52228882915351)) (node (lf 118210990497927) (lf 1126007670123216964) (lf 118210990497927) (lf 118210990497927)) (lf 15906726091) (lf 7822347307946563190800))) (node (node (node (lf 110511187370119) (lf 7527046288075924013086) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403915789) (lf 747682210471165972) (lf 59926403915789) (lf 59926403915789)) (node (lf 999913480378728646) (lf 1108015264798965842) (lf 999913480378728646) (lf 999913480378728646)) (lf 16846151871)) (node (node (lf 7600770206283894702214) (lf 8855392030659290234956) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416622757) (lf 134151559610390) (lf 12416622757) (lf 12416622757)) (lf 1108004270019068102) (lf 3227973)) (node (node (lf 84628054252200188107194376) (lf 108862456938522) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341815) (lf 1044950572606308378) (lf 4228341815) (lf 4228341815)) (lf 1827031) (lf 6346382602065745772560)) (node (node (lf 270353) (lf 127554490040332) (lf 270353) (lf 270353)) (node (lf 128106595147913) (lf 129757942693996) (lf 128106595147913) (lf 128106595147913)) (lf 132507057627309) (lf 7822131139562495524888))) (node (node (node (lf 13624270987) (lf 837756400431480862) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 1062940781457539092) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14027432081) (lf 3178765)) (node (node (lf 114910844559503) (lf 88520081457164) (lf 114910844559503) (lf 114910844559503)) (node (lf 135802102669479) (lf 111063962566678) (lf 135802102669479) (lf 135802102669479)) (lf 16711884953) (lf 3473761)) (node (node (lf 120409073885339) (lf 15570616481) (lf 120409073885339) (lf 120409073885339)) (node (lf 516145) (lf 1125991177314582564) (lf 516145) (lf 516145)) (lf 1777873) (lf 7379409277394614468624)) (node (node (lf 1026919682631073957) (lf 9003074034455920082956) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 181425459019851) (lf 8707809052178392956970) (lf 181425459019851) (lf 181425459019851)) (lf 132507057660081) (lf 7822230218754297856024)))) (node (node (node (node (lf 1597579) (lf 8043492070646436053020) (lf 1597579) (lf 1597579)) (node (lf 128104447402121) (lf 945847190743040014) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306155323595) (lf 9224434994127162933316) (lf 130306155323595) (lf 130306155323595)) (lf 16712130743)) (node (node (lf 95118293049477) (lf 8043564137036567134252) (lf 95118293049477) (lf 95118293049477)) (node (lf 855780697969049742) (lf 9002956945263654748180) (lf 855780697969049742) (lf 855780697969049742)) (lf 119311307530437) (lf 3359007)) (node (node (lf 29139004497941) (lf 738678859507204116) (lf 29139004497941) (lf 29139004497941)) (node (lf 67623924883483) (lf 137455463251990) (lf 67623924883483) (lf 67623924883483)) (lf 120410684874907) (lf 3277179)) (node (node (lf 121506572230797) (lf 135251071401992) (lf 121506572230797) (lf 121506572230797)) (node (lf 178126521466949) (lf 945849391376908330) (lf 178126521466949) (lf 178126521466949)) (lf 136904835899561) (lf 7527109330774125920272))) (node (node (node (lf 11208351879) (lf 7600977378459460927516) (lf 11208351879) (lf 11208351879)) (node (lf 102816082665643) (lf 1099005861957632014) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707800064226900869260) (lf 135255769530476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056315)) (node (node (lf 1216014782356914191) (lf 7822338320538517733428) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 16174686353) (lf 108862657298454) (lf 16174686353) (lf 16174686353)) (lf 9003002017000365523092) (lf 3359035)) (node (node (lf 30238650343447) (lf 13288874006) (lf 30238650343447) (lf 30238650343447)) (node (lf 9224227824150619963546) (lf 7748398207562563272730) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 14832853149) (lf 5756068777307456864272)) (node (node (lf 86441664234464075638292494) (lf 127552744243212) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 927851487757353094) (lf 129755660992620) (lf 927851487757353094) (lf 927851487757353094)) (lf 15772246187) (lf 6346382606463792283672))) (node (node (node (lf 6198790635083801870468) (lf 774706005648179230) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304007577771) (lf 1107970180660805652) (lf 130304007577771) (lf 130304007577771)) (lf 999913480378695822) (lf 16510599358)) (node (node (lf 7600842271574514024582) (lf 88521021857818) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12685058197) (lf 108863060000790) (lf 12685058197) (lf 12685058197)) (lf 5973385289) (lf 3195211)) (node (node (lf 972878685320454280) (lf 1062938033081122842) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325111) (lf 135255500734490) (lf 12819325111) (lf 12819325111)) (lf 1826975) (lf 6862891436130552741904)) (node (node (lf 1319057) (lf 1107978976217088012) (lf 1319057) (lf 1319057)) (node (lf 128106595131529) (lf 135255769268332) (lf 128106595131529) (lf 128106595131529)) (lf 8855504637150434525356) (lf 6641584554839210524696))) (node (node (node (lf 1155085) (lf 7896125284738862252062) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 7453250299084138692628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 8855378520966094717072) (lf 3162383)) (node (node (lf 7674566190327676371080) (lf 765700456734605324) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1107989974287311014) (lf 134153707094038) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 67626072694811) (lf 3244397)) (node (node (lf 837756402579759242) (lf 108864805806148) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1564849) (lf 909835987386449956) (lf 1564849) (lf 1564849)) (lf 1925349) (lf 711647914283483152)) (node (node (lf 100617059377319) (lf 882783596853772302) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314784459) (lf 1099005863836680234) (lf 129207314784459) (lf 129207314784459)) (lf 132506722107568) (lf 8043618169236979400728)))) (node (node (node (node (lf 11074084997) (lf 7379454319987958022172) (lf 11074084997) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 7748515294555805351950) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 112713566560397) (lf 1098989373041311818) (lf 112713566560397) (lf 112713566560397)) (lf 2039929)) (node (node (lf 6346382602072256233604) (lf 7600896322462261133356) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288702993) (lf 135255500685332) (lf 3288702993) (lf 3288702993)) (lf 121510330785941) (lf 3195173)) (node (node (lf 99516339626117) (lf 108862456889364) (lf 99516339626117) (lf 99516339626117)) (node (lf 16845873339) (lf 1044925283838492698) (lf 16845873339) (lf 16845873339)) (lf 9224371956933029675162) (lf 3441021)) (node (node (lf 121508719730837) (lf 1108000966181535752) (lf 121508719730837) (lf 121508719730837)) (node (lf 117111747289221) (lf 1125993376472055850) (lf 117111747289221) (lf 117111747289221)) (lf 132506789159081) (lf 7822320286348798918672))) (node (node (node (lf 22541666230281) (lf 8855419025868775440412) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053944578930204810) (lf 91269397397524) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1695823) (lf 1099005865984163914) (lf 1695823) (lf 1695823)) (lf 16846250203)) (node (node (lf 113809185431691) (lf 8043744286519220420662) (lf 113809185431691) (lf 113809185431691)) (node (lf 12483739828) (lf 1125990074983677974) (lf 12483739828) (lf 12483739828)) (lf 135804250415315) (lf 3408193)) (node (node (lf 5838725143) (lf 129753177489430) (lf 5838725143) (lf 5838725143)) (node (lf 4094009373) (lf 909835986715361306) (lf 4094009373) (lf 4094009373)) (lf 6376087631) (lf 6862873421732043227152)) (node (node (lf 122606218076303) (lf 1107970180123934732) (lf 122606218076303) (lf 122606218076303)) (node (lf 114912455614661) (lf 945866983562952778) (lf 114912455614661) (lf 114912455614661)) (lf 68727060930605) (lf 7526974227183351070744))) (node (node (node (lf 7379454317793767399558) (lf 8855220868584682405918) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130303739125901) (lf 7748371182666264117268) (lf 130303739125901) (lf 130303739125901)) (lf 5436416017) (lf 3187075)) (node (node (lf 44531361898505) (lf 88519813021704) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443154581) (lf 135251339067414) (lf 16443154581) (lf 16443154581)) (lf 14564384969) (lf 3424597)) (node (node (lf 50029859676187) (lf 1125988427864424474) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292335) (lf 1126035157108604954) (lf 12819292335) (lf 12819292335)) (lf 106390194915959185433296928) (lf 7822122127965194256400)) (node (node (lf 160532187676709) (lf 1062958373106712588) (lf 160532187676709) (lf 160532187676709)) (node (lf 8560262138234951729288) (lf 7748515309948968140842) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 925743) (lf 6715389545532692463640))) (node (node (node (lf 42334217805837) (lf 8855364983772758523934) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468879) (lf 9002776801278559600660) (lf 3154468879) (lf 3154468879)) (lf 981902380739748034) (lf 3375377)) (node (node (lf 188437) (lf 135250735890444) (lf 188437) (lf 188437)) (node (lf 12416639157) (lf 135253486813206) (lf 12416639157) (lf 12416639157)) (lf 104576584825608357357895706) (lf 3309935)) (node (node (lf 981886983952621706) (lf 15570878625) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1548449) (lf 1107996570014007332) (lf 1548449) (lf 1548449)) (lf 15906709733) (lf 6862963493724590800912)) (node (node (lf 100066833784966) (lf 135249459855374) (lf 100066833784966) (lf 100066833784966)) (node (lf 8634058123378647646346) (lf 1126035158182346794) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1675407239156768820) (lf 900803496679899160)))) (node (node (node (node (lf 13221601413) (lf 7822194192156302082076) (lf 13221601413) (lf 13221601413)) (node (lf 8560118009301034123400) (lf 945864782929084430) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912724033677) (lf 1062964974068793426) (lf 114912724033677) (lf 114912724033677)) (lf 136905775456473)) (node (node (lf 7527046286980775231620) (lf 918828890305691692) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702697) (lf 882790193923571734) (lf 11879702697) (lf 11879702697)) (lf 119311307415701) (lf 3424553)) (node (node (lf 810733705035423876) (lf 1062938032678469652) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12819325083) (lf 882796796765044762) (lf 12819325083) (lf 12819325083)) (lf 8389369947) (lf 3383707)) (node (node (lf 8117414157133615890572) (lf 747678911399362572) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8412670170696942895236) (lf 127556503519300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1080992018976014504) (lf 900799098633388048))) (node (node (node (lf 1188989886728962057) (lf 7379454321087469649950) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 59926403964965) (lf 945837291111366676) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858267791) (lf 1062977069502005330) (lf 114912858267791) (lf 114912858267791)) (lf 68727732084845)) (node (node (lf 96217938911367) (lf 918836586887086138) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 111061815083030) (lf 1482805) (lf 1482805)) (lf 135804116164807) (lf 3522881)) (node (node (lf 48929945346057) (lf 738678859909857306) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685107357) (lf 135253219033114) (lf 12685107357) (lf 12685107357)) (lf 14967070927) (lf 7822104113566684741648)) (node (node (lf 1318945) (lf 882796795825520652) (lf 1318945) (lf 1318945)) (node (lf 128107132035271) (lf 1062964971921309778) (lf 128107132035271) (lf 128107132035271)) (lf 1639378441399271468) (lf 6346391613663047041048))) (node (node (node (lf 11476770955) (lf 8043600158137004769310) (lf 11476770955) (lf 11476770955)) (node (lf 103915460010125) (lf 108862792433684) (lf 103915460010125) (lf 103915460010125)) (lf 16174948559) (lf 3482023)) (node (node (lf 97316511015053) (lf 945844441561317384) (lf 97316511015053) (lf 97316511015053)) (node (lf 9002857885867424645268) (lf 127556502716438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16711885013) (lf 3318163)) (node (node (lf 3959676955) (lf 93469629751338) (lf 3959676955) (lf 3959676955)) (node (lf 1564847) (lf 945847192219435044) (lf 1564847) (lf 1564847)) (lf 1826977) (lf 702640715028725776)) (node (node (lf 99517145063557) (lf 1108000966449971212) (lf 99517145063557) (lf 99517145063557)) (node (lf 50033081294923) (lf 127556637769770) (lf 50033081294923) (lf 50033081294923)) (lf 7584194609) (lf 7379481339386699038744))) (node (node (node (lf 1207006484530167821) (lf 9150566932148176764958) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 105015105904807) (lf 8707745989688981749780) (lf 105015105904807) (lf 105015105904807)) (lf 1744981) (lf 3424537)) (node (node (lf 679959) (lf 738678859104550926) (lf 679959) (lf 679959)) (node (lf 12416622761) (lf 135254023749654) (lf 12416622761) (lf 12416622761)) (lf 121510733373595) (lf 3228021)) (node (node (lf 85835946946058649289785356) (lf 134155989164148) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 855787295642878112) (lf 1062977066414997540) (lf 855787295642878112) (lf 855787295642878112)) (lf 16443613413) (lf 8043555114444149587984)) (node (node (lf 97318121824421) (lf 8707556835206096961550) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928551710789) (lf 1044950575424880708) (lf 59928551710789) (lf 59928551710789)) (lf 136905641074869) (lf 6346391615862070296604))))) (node (node (node (node (node (lf 1597573) (lf 7600770212876601507868) (lf 1597573) (lf 1597573)) (node (lf 128104984289447) (lf 882796795959738382) (lf 128104984289447) (lf 128104984289447)) (node (lf 51132458639373) (lf 135255501078596) (lf 51132458639373) (lf 51132458639373)) (lf 1117027413064843444)) (node (node (lf 86321394720901) (lf 7896026211044618059816) (lf 86321394720901) (lf 86321394720901)) (node (lf 855780697969082534) (lf 1107996568940265492) (lf 855780697969082534) (lf 855780697969082534)) (lf 64327672045637) (lf 3473693)) (node (node (lf 3557007381) (lf 135250735906830) (lf 3557007381) (lf 3557007381)) (node (lf 16711622809) (lf 135255768793110) (lf 16711622809) (lf 16711622809)) (lf 122610245001371) (lf 3187075)) (node (node (lf 103914386186389) (lf 945847190340386824) (lf 103914386186389) (lf 103914386186389)) (node (lf 1613893) (lf 882798996593606698) (lf 1613893) (lf 1613893)) (lf 15369543845) (lf 7379508356586416799760))) (node (node (node (lf 9597689991) (lf 7822230220953321111580) (lf 9597689991) (lf 9597689991)) (node (lf 163830319906859) (lf 9002956941965119864846) (lf 163830319906859) (lf 163830319906859)) (node (lf 130306960629901) (lf 134155989467252) (lf 130306960629901) (lf 130306960629901)) (lf 1121531563521802424)) (node (node (lf 43433863553039) (lf 8043708253324154880046) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686381) (lf 91270471254038) (lf 16174686381) (lf 16174686381)) (lf 8117540287063797563540) (lf 3309867)) (node (node (lf 2080579607) (lf 11141390358) (lf 2080579607) (lf 2080579607)) (node (lf 16845856939) (lf 1062940781860192282) (lf 16845856939) (lf 16845856939)) (lf 8389369885) (lf 927848737299611694)) (node (node (lf 34636696870927) (lf 765688905285681164) (lf 34636696870927) (lf 34636696870927)) (node (lf 118211393151111) (lf 111063963320394) (lf 118211393151111) (lf 118211393151111)) (lf 15906726059) (lf 8043708236831480463376))) (node (node (node (lf 92918464454789) (lf 7600833264370896437278) (lf 92918464454789) (lf 92918464454789)) (node (lf 90673421238059478307651596) (lf 6272586620770541846548) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8191291231262545068174) (lf 1126035160866701394) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16779231454)) (node (node (lf 7600842263877932630150) (lf 954875279510765644) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416622741) (lf 16510140438) (lf 12416622741) (lf 12416622741)) (lf 1108007568621101254) (lf 3293509)) (node (node (lf 101715094446217) (lf 909815645750247450) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228341807) (lf 1108000967389495322) (lf 4228341807) (lf 4228341807)) (lf 14967038111) (lf 6420169578360718196752)) (node (node (lf 1319071) (lf 1062940780920668172) (lf 1319071) (lf 1319071)) (node (lf 128107132035269) (lf 134155989205108) (lf 128107132035269) (lf 128107132035269)) (lf 130307497500845) (lf 8043492068447412797464))) (node (node (node (lf 11476885643) (lf 7896107270340352737310) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 1098969578476568596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 16174948553) (lf 3244301)) (node (node (lf 97316510998665) (lf 725164211797442572) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819292327) (lf 115462009143318) (lf 12819292327) (lf 12819292327)) (lf 1794139) (lf 3514795)) (node (node (lf 102815008776331) (lf 108863060975658) (lf 102815008776331) (lf 102815008776331)) (node (lf 96718788214909369626001440) (lf 891806195713916964) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1777825) (lf 7526983229984559317008)) (node (node (lf 1026915284316102788) (lf 1108015260101345292) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 120410416455883) (lf 9002956957358282653738) (lf 120410416455883) (lf 120410416455883)) (lf 132506789224625) (lf 7379517368183718068248)))) (node (node (node (node (lf 106661890015364) (lf 8855148809891132719132) (lf 106661890015364) (lf 106661890015364)) (node (lf 97318121808009) (lf 127554490056718) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724082829) (lf 1108019661906018372) (lf 114912724082829) (lf 114912724082829)) (lf 136905775308983)) (node (node (lf 112710479093893) (lf 7379508371979579588652) (lf 112710479093893) (lf 112710479093893)) (node (lf 855780147877691534) (lf 1108000966986842132) (lf 855780147877691534) (lf 855780147877691534)) (lf 119311307530389) (lf 3408159)) (node (node (lf 46731190542357) (lf 91270270844948) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751533025091610) (lf 747687708432039962) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 138003407855771) (lf 3342715)) (node (node (lf 121508719730843) (lf 9224254817156718952456) (lf 121508719730843) (lf 121508719730843)) (node (lf 117111747322053) (lf 127554758688810) (lf 117111747322053) (lf 117111747322053)) (lf 128108474212521) (lf 7600896307069098344464))) (node (node (node (lf 13355835527) (lf 7822338307344378200092) (lf 13355835527) (lf 13355835527)) (node (lf 129205167055019) (lf 135255500636174) (lf 129205167055019) (lf 129205167055019)) (node (lf 8707854109071898132620) (lf 8707809069770579001418) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68727731871803)) (node (node (lf 1216014783430656015) (lf 8043744285419708792884) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8855234388183685070992) (lf 945846087204503574) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 9003002018649834291348) (lf 3522875)) (node (node (lf 47830836387863) (lf 111061479538710) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124061) (lf 1107978977156612122) (lf 4094124061) (lf 4094124061)) (lf 14832804045) (lf 5829855753602429288464)) (node (node (lf 86441664369572614550798358) (lf 1062926485121318924) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 963880284776317062) (lf 134153707503732) (lf 963880284776317062) (lf 963880284776317062)) (lf 1126029664986939562) (lf 6715317487938654404632))) (node (node (node (lf 7379382255801213173892) (lf 7379481342685233922078) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 747687708029386772) (lf 95119232770189) (lf 95119232770189)) (lf 999912930287337614) (lf 1056893)) (node (node (lf 9346855575561) (lf 725156514947497992) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443220149) (lf 945849385739436054) (lf 16443220149) (lf 16443220149)) (lf 5973286937) (lf 3244363)) (node (node (lf 1269787) (lf 135250265251866) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 9003074042152501477402) (lf 12819325103) (lf 12819325103)) (lf 778333) (lf 7379400270195359711248)) (node (node (lf 1351717) (lf 7748515293456293724172) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 135256306139252) (lf 128107132035209) (lf 128107132035209)) (lf 1080994218401956012) (lf 6715371531134182948888))) (node (node (node (lf 24740957921293) (lf 8043699237328807100446) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488437388) (lf 7748398204264028389396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1728595) (lf 3211535)) (node (node (lf 7674638256168252850316) (lf 882794047046451212) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655833) (lf 16510402582) (lf 3825655833) (lf 3825655833)) (lf 67626072629275) (lf 3309933)) (node (node (lf 981871590655615114) (lf 945863684692525124) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564833) (lf 945864784405479460) (lf 1564833) (lf 1564833)) (lf 1876163) (lf 6420223621556246741008)) (node (node (lf 100617059360903) (lf 108861180788750) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478226456770) (lf 135255500865578) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1085497268139327664) (lf 7600959361861928157208)))) (node (node (node (node (lf 13221568645) (lf 6862963500321660567580) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034123428) (lf 1044942875219492878) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306960629963) (lf 135253487829066) (lf 130306960629963) (lf 130306960629963)) (lf 13872528070710125068344)) (node (node (lf 7526974222789667537028) (lf 8043618180232095678508) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288670225) (lf 9003074038853966594068) (lf 3288670225) (lf 3288670225)) (lf 134704470319301) (lf 3227941)) (node (node (lf 117108525670533) (lf 909815645347594260) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399583387) (lf 8707601877799440515098) (lf 103916399583387) (lf 103916399583387)) (lf 9224371956933029609626) (lf 3473789)) (node (node (lf 8117288054694580748428) (lf 1062977064535949320) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8412670172896167502018) (lf 108864805847108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 136904835670185) (lf 7896107262643771342864))) (node (node (node (lf 40133852274697) (lf 9150566931048665137180) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944579064422538) (lf 765693303332192276) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5302214671) (lf 135255501127754) (lf 5302214671) (lf 5302214671)) (lf 16846250171)) (node (node (lf 87420906365063) (lf 8043681238323460374586) (lf 87420906365063) (lf 87420906365063)) (node (lf 1491124) (lf 93469628776470) (lf 1491124) (lf 1491124)) (lf 135804250415303) (lf 3440961)) (node (node (lf 47832447049751) (lf 134151224066070) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107741) (lf 945864783734390810) (lf 8389107741) (lf 8389107741)) (lf 6376087583) (lf 7379382255796850196496)) (node (node (lf 999887088878043278) (lf 747687707492515852) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 119310502125765) (lf 127556906172490) (lf 119310502125765) (lf 119310502125765)) (lf 62129722466349) (lf 7895909108658213191704))) (node (node (node (lf 7379454317793767399556) (lf 783713204902936606) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390243469) (lf 1107975678219026452) (lf 97318390243469) (lf 97318390243469)) (lf 7583965201) (lf 3252619)) (node (node (lf 82209907429036952849072140) (lf 725164211529007112) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101716973625493) (lf 1125993373518610454) (lf 101716973625493) (lf 101716973625493)) (lf 16711885015) (lf 3359067)) (node (node (lf 3959660571) (lf 765702107411333156) (lf 3959660571) (lf 3959660571)) (node (lf 12819292319) (lf 882796797436133412) (lf 12819292319) (lf 12819292319)) (lf 1827037) (lf 7895909104260166680592)) (node (node (lf 99517413531813) (lf 135253218918412) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769480) (lf 9002893906963499352106) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 201218144714798) (lf 6862963498122637312024))) (node (node (node (lf 1206988891270283277) (lf 927828392979054622) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 97318524510375) (lf 1107978976753958932) (lf 97318524510375) (lf 97318524510375)) (lf 117661972979906) (lf 3457297)) (node (node (lf 221205) (lf 725160913396727822) (lf 221205) (lf 221205)) (node (lf 12416639145) (lf 127557442355222) (lf 12416639145) (lf 12416639145)) (lf 121510733439179) (lf 3342703)) (node (node (lf 1286173) (lf 1062960573539254346) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 1044950573277397028) (lf 1515697) (lf 1515697)) (lf 16443580645) (lf 7527046280379342618640)) (node (node (lf 100067236438150) (lf 6051225688587089690638) (lf 100067236438150) (lf 100067236438150)) (node (lf 8634058124478159274122) (lf 909835989533933636) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1675405039931916340) (lf 7822338305145354944536)))) (node (node (node (node (lf 11074183301) (lf 8043555121041219354652) (lf 11074183301) (lf 11074183301)) (node (lf 8560118009301034107016) (lf 127556637540366) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130306155323533) (lf 1098993771087822930) (lf 130306155323533) (lf 130306155323533)) (lf 136905775456441)) (node (node (lf 7527046286980976582788) (lf 8043708252224643252268) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702673) (lf 108861986127894) (lf 11879702673) (lf 11879702673)) (lf 134704738771093) (lf 3162411)) (node (node (lf 954848893111279748) (lf 135250735955988) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16845889723) (lf 108862792482842) (lf 16845889723) (lf 16845889723)) (lf 6241869853) (lf 878288798956634136)) (node (node (lf 1302559) (lf 6272559594774731063308) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 1062957275339915332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1117020815994978472) (lf 7600977371862391160848))) (node (node (node (lf 84122371432583) (lf 7895963155152276619294) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403964941) (lf 127553281114132) (lf 59926403964941) (lf 59926403964941)) (node (lf 122609439695047) (lf 1099005866521034834) (lf 122609439695047) (lf 122609439695047)) (lf 114852675792889672658288700)) (node (node (lf 113810124955783) (lf 8855419042361449857082) (lf 113810124955783) (lf 113810124955783)) (node (lf 64325255864357) (lf 115459861659670) (lf 64325255864357) (lf 64325255864357)) (lf 135804653068487) (lf 3547567)) (node (node (lf 48932092846101) (lf 91270270894106) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685058221) (lf 1126008768829538330) (lf 12685058221) (lf 12685058221)) (lf 1827035) (lf 7895891089861657165840)) (node (node (lf 270367) (lf 108862792368140) (lf 270367) (lf 270367)) (node (lf 114912455614601) (lf 1098993768940339282) (lf 114912455614601) (lf 114912455614601)) (lf 132507057873069) (lf 6862900447727854010392))) (node (node (node (lf 13624254603) (lf 7527109338470707314718) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 909818394126663700) (lf 130304812884133) (lf 130304812884133)) (lf 14027448465) (lf 3514795)) (node (node (lf 114908697059469) (lf 127554154463240) (lf 114908697059469) (lf 114908697059469)) (node (lf 1499191) (lf 1062957271447273494) (lf 1499191) (lf 1499191)) (lf 14564368537) (lf 3375457)) (node (node (lf 6107160603) (lf 13288915105) (lf 6107160603) (lf 6107160603)) (node (lf 1564831) (lf 127554490236964) (lf 1564831) (lf 1564831)) (lf 1810649) (lf 6346391609265000529936)) (node (node (lf 99517413499013) (lf 1062977064804384780) (lf 99517413499013) (lf 99517413499013)) (node (lf 1486237360290627659) (lf 135253219164202) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 13577380161132188794928) (lf 7600842268271616311320))) (node (node (node (lf 95117487743115) (lf 981871588507598878) (lf 95117487743115) (lf 95117487743115)) (node (lf 96218744414351) (lf 1107993270405333012) (lf 96218744414351) (lf 96218744414351)) (lf 64327135158341) (lf 3490073)) (node (node (lf 679963) (lf 91270270795790) (lf 679963) (lf 679963)) (node (lf 12416622745) (lf 129757942218774) (lf 12416622745) (lf 12416622745)) (lf 138003542139035) (lf 3309941)) (node (node (lf 85837127537679366701088780) (lf 91268592091144) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1614019) (lf 1099005863434027044) (lf 1614019) (lf 1614019)) (lf 15906676933) (lf 774698309066784784)) (node (node (lf 101716168335525) (lf 747687707626733582) (lf 101716168335525) (lf 101716168335525)) (node (lf 42336231399437) (lf 8707809066472044118084) (lf 42336231399437) (lf 42336231399437)) (lf 134705544077493) (lf 6715326497336932417564))))) (node (node (node (node (node (lf 1138823) (lf 7822131141761518780444) (lf 1138823) (lf 1138823)) (node (lf 101716168335497) (lf 108862792384526) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551661581) (lf 1126027463345782852) (lf 59928551661581) (lf 59928551661581)) (lf 134705476960436)) (node (node (lf 95117487743109) (lf 8043618178033072422952) (lf 95117487743109) (lf 95117487743109)) (node (lf 792729753094504590) (lf 1044950572203655188) (lf 792729753094504590) (lf 792729753094504590)) (lf 64327135043605) (lf 3490077)) (node (node (lf 5704491029) (lf 88520618328084) (lf 5704491029) (lf 5704491029)) (node (lf 1531963) (lf 1126029657402867734) (lf 1531963) (lf 1531963)) (lf 138003676356763) (lf 3219847)) (node (node (lf 121506572230805) (lf 127554490007560) (lf 121506572230805) (lf 121506572230805)) (node (lf 178125984563269) (lf 108863061016618) (lf 178125984563269) (lf 178125984563269)) (lf 9003074085041038983332) (lf 7822230214356251344912))) (node (node (node (lf 11208302727) (lf 7896026204447548293148) (lf 11208302727) (lf 11208302727)) (node (lf 163831125213227) (lf 1108000966584188942) (lf 163831125213227) (lf 163831125213227)) (node (lf 8707854109071898132676) (lf 16510681286) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1121531562716496056)) (node (node (lf 43433863667727) (lf 8855364992568851546158) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879653521) (lf 765702099425329174) (lf 11879653521) (lf 11879653521)) (lf 9003002018649834406036) (lf 3326251)) (node (node (lf 3691192343) (lf 93469293232150) (lf 3691192343) (lf 3691192343)) (node (lf 16845856923) (lf 135251071549466) (lf 16845856923) (lf 16845856923)) (lf 14832853205) (lf 954870335063883822)) (node (node (lf 52228882915343) (lf 108861046571020) (lf 52228882915343) (lf 52228882915343)) (node (lf 963883583378350274) (lf 115462009831506) (lf 963883583378350274) (lf 963883583378350274)) (lf 16846250187) (lf 8043744265628499492880))) (node (node (node (lf 110510650499205) (lf 8043555122140730982430) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390292645) (lf 891797398547021844) (lf 97318390292645) (lf 97318390292645)) (node (lf 936862535504150670) (lf 1099008067020685420) (lf 936862535504150670) (lf 936862535504150670)) (lf 16779231422)) (node (node (lf 7600842271574581174410) (lf 88520082333708) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16443187381) (lf 137450094542870) (lf 16443187381) (lf 16443187381)) (lf 1108007568553951430) (lf 3342661)) (node (node (lf 828750302635262088) (lf 945844442769276954) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4228341791) (lf 1062977065743908890) (lf 4228341791) (lf 4228341791)) (lf 1827023) (lf 6641530507245635469328)) (node (node (lf 1319069) (lf 135251071434764) (lf 1319069) (lf 1319069)) (node (lf 114912455598217) (lf 16510681254) (lf 114912455598217) (lf 114912455598217)) (lf 1080994218402152652) (lf 8855148807692109463576))) (node (node (node (lf 13624369291) (lf 8043681222930297585694) (lf 13624369291) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 135251071500308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14027399313) (lf 3293453)) (node (node (lf 114908697043081) (lf 738678858970333196) (lf 114908697043081) (lf 114908697043081)) (node (lf 16577454263) (lf 15570878486) (lf 16577454263) (lf 16577454263)) (lf 67626072694859) (lf 3539297)) (node (node (lf 120409073901723) (lf 945849391041364010) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564861) (lf 1107978977827700772) (lf 1564861) (lf 1564861)) (lf 1712289) (lf 7895918111459421437968)) (node (node (lf 1026919682362613892) (lf 1107966881723219982) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 129206509478091) (lf 1108000968463237162) (lf 129206509478091) (lf 129206509478091)) (lf 132506990739664) (lf 7600878297068635340824)))) (node (node (node (node (lf 9463472261) (lf 711654511353249820) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289445) (lf 1062940781054885902) (lf 128104984289445) (lf 128104984289445)) (node (lf 121509793849541) (lf 945866985710436426) (lf 121509793849541) (lf 121509793849541)) (lf 16577650871)) (node (node (lf 112711552835717) (lf 7379535393577343860780) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719401) (lf 1062977065341255700) (lf 3288719401) (lf 3288719401)) (lf 121510330785989) (lf 3490079)) (node (node (lf 46732801187861) (lf 765700457271476244) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107371) (lf 6272631660065350516762) (lf 12685107371) (lf 12685107371)) (lf 138003407790235) (lf 3391869)) (node (node (lf 103914386137229) (lf 1044950571398348808) (lf 103914386137229) (lf 103914386137229)) (node (lf 112713432342661) (lf 1062942981688754218) (lf 112713432342661) (lf 112713432342661)) (lf 136905372803273) (lf 7822257235954015617040))) (node (node (node (lf 13356032135) (lf 8043699236229295472668) (lf 13356032135) (lf 13356032135)) (node (lf 837765199746654346) (lf 9003074035555431710734) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8707854107422429315212) (lf 1108000970610720842) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1702428837122097210)) (node (node (lf 1216014783430770703) (lf 8043618185729653817398) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12550856885) (lf 127554354970646) (lf 12550856885) (lf 12550856885)) (lf 1761367) (lf 3350935)) (node (node (lf 47832447000599) (lf 115459526115350) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107771) (lf 891820488694202394) (lf 8389107771) (lf 8389107771)) (lf 14832803997) (lf 6346364587667236257808)) (node (node (lf 86441664369572614550798350) (lf 135249325637644) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 963883583311200390) (lf 16510402726) (lf 963883583311200390) (lf 963883583311200390)) (lf 1941613) (lf 6862891440528599253016))) (node (node (node (lf 7379454313395251101828) (lf 7600842271570151194654) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739125925) (lf 7231862348601457147924) (lf 130303739125925) (lf 130303739125925)) (lf 5436465225) (lf 1056889)) (node (node (lf 26939175854093) (lf 725157614459142152) (lf 26939175854093) (lf 26939175854093)) (node (lf 12148056213) (lf 127554757672982) (lf 12148056213) (lf 12148056213)) (lf 8120901657) (lf 3293515)) (node (node (lf 2080612379) (lf 135250736005146) (lf 2080612379) (lf 2080612379)) (node (lf 12819325087) (lf 1108015261040869402) (lf 12819325087) (lf 12819325087)) (lf 778329) (lf 7526974222785304559632)) (node (node (lf 160531650773029) (lf 9224254819355742208012) (lf 160531650773029) (lf 160531650773029)) (node (lf 7969930299079227113608) (lf 137455463612538) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1067481769849749676) (lf 7379454317788934766616))) (node (node (node (lf 42333143965709) (lf 8855355976573503766558) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 1044928581970771988) (lf 1433647) (lf 1433647)) (lf 6107603027) (lf 3244303)) (node (node (lf 7674638256168252850312) (lf 909815644810723340) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825639465) (lf 137452242026518) (lf 3825639465) (lf 3825639465)) (lf 104575551798932480008470554) (lf 3342701)) (node (node (lf 981886983952629915) (lf 111063963279434) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548473) (lf 127556637720612) (lf 1548473) (lf 1548473)) (lf 1925315) (lf 6420241635954756255760)) (node (node (lf 100067236446375) (lf 127552878460942) (lf 100067236446375) (lf 100067236446375)) (node (lf 8043708269824413548682) (lf 9003074050948594499626) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007157) (lf 7822320290746845429784)))) (node (node (node (node (lf 10000375941) (lf 7527046286976412385308) (lf 10000375941) (lf 10000375941)) (node (lf 8560081976655523119240) (lf 1107993270002679822) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 121509793849485) (lf 1126010970805583946) (lf 121509793849485) (lf 121509793849485)) (lf 136905775554793)) (node (node (lf 7527046280383705464964) (lf 7600977387255553949740) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703057) (lf 1108015260638216212) (lf 7583703057) (lf 7583703057)) (lf 117112149942421) (lf 3309861)) (node (node (lf 117110136348821) (lf 945844442366623764) (lf 117110136348821) (lf 117110136348821)) (node (lf 138001394393243) (lf 1107975678621679642) (lf 138001394393243) (lf 138001394393243)) (lf 9224362949183415074970) (lf 3506557)) (node (node (lf 8117414157133615939732) (lf 1099005861554978824) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7822338331541218279556) (lf 909834888009039940) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1117024664621449416) (lf 8043681215233716191248))) (node (node (node (lf 40134926016521) (lf 981870488995971100) (lf 40134926016521) (lf 40134926016521)) (node (lf 1417261) (lf 882786895388655636) (lf 1417261) (lf 1417261)) (node (lf 6375989263) (lf 9003074068540780544074) (lf 6375989263) (lf 6375989263)) (lf 16846119099)) (node (node (lf 113809185431687) (lf 8043699252721969889338) (lf 113809185431687) (lf 113809185431687)) (node (lf 1523892) (lf 107763280150550) (lf 1523892) (lf 1523892)) (lf 122609976631495) (lf 3473729)) (node (node (lf 13745439023113) (lf 16510099478) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107381) (lf 127556637638682) (lf 12685107381) (lf 12685107381)) (lf 6375989279) (lf 7526956208386795044880)) (node (node (lf 999903581619609754) (lf 7748371178268217606156) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 128106595147973) (lf 135253487566922) (lf 128106595147973) (lf 128106595147973)) (lf 68726792233005) (lf 8043483061248158040088))) (node (node (node (lf 9597722763) (lf 7379508364282998194206) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577765) (lf 765703206050545684) (lf 130304007577765) (lf 130304007577765)) (lf 14027448525) (lf 3350935)) (node (node (lf 82209907429036952849055752) (lf 738678858701897736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 103915996881045) (lf 108864805044246) (lf 103915996881045) (lf 103915996881045)) (lf 14564384921) (lf 3391835)) (node (node (lf 6107144219) (lf 945846092506480676) (lf 6107144219) (lf 6107144219)) (node (lf 1564855) (lf 108862792564772) (lf 1564855) (lf 1564855)) (lf 1827033) (lf 8043483056850111528976)) (node (node (lf 95119098552453) (lf 1044950571666784268) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560262142083443753096) (lf 909835987789103146) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1974385) (lf 7527046284777389129752))) (node (node (node (lf 1207006483456327693) (lf 8043744273325080887326) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 97318524510351) (lf 9224137730163476873236) (lf 97318524510351) (lf 97318524510351)) (lf 119860996235458) (lf 3490065)) (node (node (lf 679957) (lf 88520215674894) (lf 679957) (lf 679957)) (node (lf 12416639129) (lf 1062964968028782614) (lf 12416639129) (lf 12416639129)) (lf 138003542139091) (lf 3457393)) (node (node (lf 15944730714125) (lf 135253487525962) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515681) (lf 8707809048879858073636) (lf 1515681) (lf 1515681)) (lf 15638241477) (lf 7600833256674315042832)) (node (node (lf 1384489) (lf 747682210068512782) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 945864786552963140) (lf 1679437) (lf 1679437)) (lf 1675407238955171892) (lf 7896125281440327368728)))) (node (node (node (node (lf 13221666949) (lf 7379481341585722294300) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 1098987170259959822) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 135254024699986) (lf 130306960629957) (lf 130306960629957)) (lf 136905641238745)) (node (node (lf 1171471) (lf 927836089560449068) (lf 1171471) (lf 1171471)) (node (lf 16174686383) (lf 909811792090447894) (lf 16174686383) (lf 16174686383)) (lf 121510330671253) (lf 3195179)) (node (node (lf 954862087519273109) (lf 1125988427461771284) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 138001528610987) (lf 909818394529316890) (lf 138001528610987) (lf 138001528610987)) (lf 8389369941) (lf 981891931351760920)) (node (node (lf 17044242358287) (lf 7748299120674179547148) (lf 17044242358287) (lf 17044242358287)) (node (lf 118211393167559) (lf 1098986072358944836) (lf 118211393167559) (lf 118211393167559)) (lf 1117024664621220008) (lf 7822338300747308433424))) (node (node (node (lf 110510650499207) (lf 8043537107742221467678) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941055082509) (lf 1062930883167830036) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 135255501193298) (lf 113813078204559) (lf 113813078204559)) (lf 114852675792889672121417788)) (node (node (lf 113811198828687) (lf 9150566947541339553850) (lf 113811198828687) (lf 113811198828687)) (node (lf 64325524299813) (lf 15570616342) (lf 64325524299813) (lf 64325524299813)) (lf 999917878962176198) (lf 3178821)) (node (node (lf 84628054252200188107210772) (lf 765700457674129434) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058205) (lf 7748542322750639390746) (lf 12685058205) (lf 12685058205)) (lf 14967070879) (lf 8043465042451602014224)) (node (node (lf 270365) (lf 909818393589792780) (lf 270365) (lf 270365)) (node (lf 128107668906183) (lf 135254024437842) (lf 128107668906183) (lf 128107668906183)) (lf 130307900154029) (lf 7379409281792660979736))) (node (node (node (lf 10403045515) (lf 8043618172535514284062) (lf 10403045515) (lf 10403045515)) (node (lf 130303739076749) (lf 945847191145693204) (lf 130303739076749) (lf 130303739076749)) (lf 14027432137) (lf 3547567)) (node (node (lf 97316511015049) (lf 725157614727577612) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639143) (lf 135253084110870) (lf 12416639143) (lf 12416639143)) (lf 16711885001) (lf 3408225)) (node (node (lf 6107389979) (lf 111061815795786) (lf 6107389979) (lf 6107389979)) (node (lf 516157) (lf 1062940782531280932) (lf 516157) (lf 516157)) (lf 1810641) (lf 6420178585559972954128)) (node (node (lf 125906229502117) (lf 1099005861823414284) (lf 125906229502117) (lf 125906229502117)) (node (lf 181424653697099) (lf 7748542331546732412970) (lf 181424653697099) (lf 181424653697099)) (lf 132507057856721) (lf 8043564126041450856472))) (node (node (node (lf 112709673787531) (lf 1080950780309930014) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015105904783) (lf 945864783331737620) (lf 105015105904783) (lf 105015105904783)) (lf 46734814781461) (lf 3375389)) (node (node (lf 1220629) (lf 108862456840206) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 134155988795414) (lf 16711622837) (lf 16711622837)) (lf 122610245066955) (lf 3252619)) (node (node (lf 85837127663781805736280084) (lf 135249057202184) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 135255500816420) (lf 1630403) (lf 1630403)) (lf 15906676901) (lf 7379481334988652527632)) (node (node (lf 92919941079177) (lf 891802895702589454) (lf 92919941079177) (lf 92919941079177)) (node (lf 59929625469003) (lf 1108000970208067652) (lf 59929625469003) (lf 59929625469003)) (lf 136355885383892) (lf 6862900449926877265948))))))
set_option maxRecDepth 524288 in
private def p24457 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x102357c1c11a65193e3268d3c8c2b0bec65641c38c9e18520c0c1bf030105fe0df817e82fb06fc0be40d78386035a06ac1c301a9050e0e08142827f070409f41418382050231ec64d0c7918fe326863e8d5b1af435646898d7a1a22347c6e50d1d19a635786688ccf1b6c33346d38e061b4a36bc7110dad1b5638d86d48dc71bfc37546658dfe1992330c7070cc11b7e38286f88aa71b9c2a946dd8dc6154a35cc6df0aa51ade36e855286cb1ae41b241bd8d6e0d920d8c37d18e906ae0de81aa835b06f40d641af837a06ba08ac1bd0361022e0458114999314ec6644d418396350a692c01b1a4934be0e48d2e9a1300846844d3986fa34e269dc3391a8134de1be8d369a47070c69145dd8ca21772681c37d1a0533361be8ccc991f00646474cbd86fa32f216ac01d05a903c60e580f081d7072c07540ef839603ba0cbc1c7032d0e661be839881db072c0764195838e06520ccc1c703310fc61c083f0837307140dc41b7838a06da1cbc37d072d0e761be839c88eb0e0c23a4473870611ca1cac37d07290eb61bf83ac87530dfc1d443ab86fe0eaa23bc38308ed0fb61c083ec87eb0e041fa4149839205221f7c38107dd0fce1c083f2836b07140da4cfb80b6354a64cc37d19f51aee0e48d3a8d6301a464c469b8e061a6a32ec3650aa6197435d46ab86ca0c3435586b0889b0d9435e86ba888f00b41d7428d889a15642234287850e0dac1464d5b87f60e1a0cfc19f10e1356600f800c9aaf018413e802b019534b60308d2c9aab0194191823488f30e0c23c4d538b4a094c1194d5184fa00ac0fa4d4f80c2032a6a6c00f19bd19c636d86708e17142c1fa46f18de21c2a6a5c01300520032454c0270019229e45385b311511c3611d82268d4f13b41f146318d4e18c4357870c9a9300640f248159122205403787729a8f09cc112478184e608a21e9c1ff03c9015602a8769014e1e0202ac0a3014a2142029c0550002014a08ac1150682066a0a5c53d0c950106020814a87a30f442b183d29993115c6644d4588be14a42b44d4388ce03b20cdc1c7033535061158cce9a7f0dec16182629a7b0cd431f4cfb802a15dc67d4d3b85ee34ba69cc57d073134de2be839c9a6b15542ac842c98a3134c2a084590ad1059600885610aaa0d3c0db81b902ca3142699c4c9025a04fa668c01d19a134c61c1849908ed19d617884cf0aa619d409f4d2f89ae05221cdc397073615f42164d2d84fa08d2682c3b71a0933ce67983889a57005c694c05b0019349e00b81209a4b104c02e80948cef1b9433b4d23852e115406a4d2188e205b268fc011001934762ba85709a3716ac2b84d1980b233ba68bc37f002a0ee41cc46878dca1a1a68ac37f0ae1344e2bd85c89a2316942e44d0f8b0215c2686c30b044d342e23884a49a1316141cd4d0780c6003233dc7030cf51ad635a83649a0b15dc2cb467d8dca19f2370c5530ceb19ec38186e08cb7196c33a468b8e361a2a681c01f073901f603e800c9a03160c3004cff80ba003267ec58303cd33ee1e5839899f30e2c675cceb03a119e60308c508cbf197c33c4cf780be00ac0064cf5870e33ce67581ce8def196c37b45d180320b6a2e6c5d10ad61732678c21103c933be00b800c99db019c00645dd852e11542ee470f8e221c3a348cced0715194e329869103a533b636386998d32074a675c6970d8b1b6c3624ce9813e0a22673c32305613396032800c99c70c9c15c4ce1864e05aa66fc059001933761fe8239019a1dd266dc05f0019336616081d2875f0dfc1d74cd780b2025a66ac1c70676334e1a5837a99a315e40f34ccf853209a2660c37d08b214ec6668cc10ad20f9426c839c999b149c294839c9997242c1bd4cc987ca1112359c6b306c9330622c8cc10ad1331e0fa8212998b0df41cd4cc383aa0872660c3b508891c0602c80928cbb197c37346598cb21c020bdc65d02f51aa638886a8997f137c3134cbd8aee0e6a159c2e5056532ee2d085ce99730c7417282b8996f165431448e791ce0dea65ac2a1067a07541314cb38b2a17fa658c5a90ae132be2b98570995b0cf4150837a828f07240a34cab89b2117c1c683d6995316842b8465d8d0e0d9432e86b8921b24341bd495b92b60dea653c02f00190b5616a81fd03cd32561be8c94994b137464d4ca3859e046a650c90f06f5327e1ef8c6598ca089a64ec1c909c2052a64dc1c9029519b633687070d9519be37f866e99330e042d583f4992f16a464b46ab8e361aaa64bc32504690e9e1bf83a68d031c443404c95892e11da384c6ff0e11324e2a986d50e361b72648c37d076e0e9a647c05b049a024a646c5830ae11ba638286e88d431a7432986e90b75195632a86a0991700940614c7580ae31d232bc6570d4d322635383870cae1b1a643c3e318ca08a2642c7070cd9320e00e800c9903005462846cd8dfe1b3234cc6570d3131fe1c0801b08260e7263ec1d318f731c434e4c7988fa0e2a63bc3b70b2d31d600d800c98e712542ff4c718e0a1a42331c7050cc531be00f8497024531b602b80c498d71b3c1f14c6987f60f84633cc59070d319635286cf8db61b3a631c05718c300b40064c5f87f631761f08c5b8716316636486bf8e0a1afa62bc243080231560bb807a98a7015c628c0250019313e02b800c989b0fec1c546a18d42089a625c6ff0d41) (q (ReplayFast.packedGroup 6 0x3b7600981ff1db13b6e29685689db3079419e81e69daf08040f2800103e53b5601783ae9da701a41f84ed183fe07ca217c457089110ae217855f085535be0098d6e9d9f151c3244ecd8a8e192a765c53b0a8211e2764c50908f13b1e1058e189d8b134c6a24ec3886a0f8a75fc02f1d7d3b0629484289d7f07c475c82349d7b103c1da85689d7701a42d5802f117607c475cc23106963ade17a8ea89d6b08d475482309d670d54758c54503713abe21a83e31d5b19b40574eab869e06e2725c5ab1c953aa6150833906f53a7e0158e9e9d4f248c4698ea38396072401380131d453a960e281c7064605aa751c1ff00953a860e581c51d3d328e00e81c70392328a74fc27d01813a7600f811c9d37071c0e4811c9d33116c14f85ea836b15140da4e9789a23a562a085689d2714241f94e9187f60f7a747c34f0a7e059c0db4e8d8682065a72ac0f101d60a7472a4e8b80c6169c1f94e898c1a372a743c4d50c4d3a16260849902913a0e19e8cb786720ada354c303196d0916292870f0d021aa431f818106160912711c0c9018a15141aa8e229d03104470a4e7f89c605222c6c58d0ae139f62de85e8831f063c6a9c0170235220e11e8dd51aa60892408c4e30c511f2e3e58883021a204273dc50908ed36ae2118daa9cf3016c118834d046539de29784769ceb14a429684769ce7026c04a82a301dd39c62ae81911cdf124c736c123023a0bf464d4e6b8b4232ba171c20905c607ca2f3c5eb0bce0a7c734c24b0461399e41b887c9c4f075415a4ceb8caa074a462c6c50df922e66758388916f10fc1fa486d8866389a423c5b311891ff6404812b0f691eb63fe812d0f5920be417886d02a222da420c50d02d916d62da88b882b31fec42381591081399605180a11b0d398e2d48329046539860c08d230cb61a1272fc00f19bd397618582289c4f09bc6c348c18b52389a41bc8c102a220da72dc06502e5396628a84769caf13b41858c869cab01841184e53805e07ca728c0590306026a727c6e30b713936033850b07e519c61148671015d392e03482329c93022407848bb80d208d22dac5b50b6622ea723c49708e916de2db82249c8b00bc1d64d49849a3522721c01f07310f4e00983d29c8300b41d54e3f8afa38d271ec23919b138ee12984289c7311241d54e378af615c26c3cd8707bd38d62d285709c67169470b4e3184720892378c63104511a8e37886a29c5f00a41d64e2d8052347a69ecd3d044d38ae0ee82b69c5331ac3524e2780ca0ca411a4e2587ca1442711c05f036d388601581b09c3f008415781e89c3b07fc70c4e1b8b46017420c83f09c33009c0f84e178afe15c270ac5a307e1384e17c8626832b06540cc833f0241384619d81989c1f149c28a4e0d868209a2705c56b077e0eb426a85969c130a7c2f44e07805e07d2702c4d909a20e9a701c3b10b35380606580c31bff0a740784dfd956e03cc52c4dfb8a8e110a6fcc93106f5372623d8dc89bef0b3c15b4df58a1a11e26f9c0f9156d370e1fd8dc299bf0e0c66f4df18706336a6f7c1b7019537b619e829906f537ae27283e09bd30b440f44de788fa17da532c47d14c9379620083fb1375378e16483209bc300142b84c93992613c26efc45b0755377610081f09bb70b4415a4dd9855603126ebc6c90d7e3132627c019189d375611e80789ba715e410883c30b35363e017802d13f9361e6c786d0955300bc0168a0a949f0f2c6c3409d949e03cc5544099813a000c04c4dd188ee11d425885009b9f18e41ab814a9b9b2cbc07c8ad69b970be43124dc989ca11da6e3c49108ed33d61d881f719e9195632a86949b8b2d0c07c8af49b870f84272847708f60e2a6e0c3bb077e140423c8477096e12442b44dbf8aee0edc1cc4dbd8a1a11da526c0f3149936ee24984769b73125c23a8477072e12c41d985009b6f1a946a1c6c50d9e0e1c6a183de9b6b2ae46d9c0f314b536c618186249b5f150c23c450189ee14042b44dad89a611d26d5c01b073136a624784769b4f125423a446f88de0e2a6d2c0db0125368e23085e89b430c9c3814d9f88b617a26cec4d50981366e07d89ec9b3303ec56b4d97840a07c26cac16d038e062c2b446718ce21a926c9c02f1b0536461c380790cd21b1a6c7c657044936361d983aa9b170edc1d54d8981f62ae26c3c0151979361622b83988d1f1a3c1b24d83876e0eb26c0c59b0b2e0c0c6bfc4d50c4935f607d8aa498f731ec1124d7b86fa15dc2b84d798542084a6bbc187004535d611d8d5c9ae7312c1124d5b87f60f7c21983ab0762356a6b8c3d70ab213026b7c1ff03c10c8618982b6862f0c5c1904d6d88c603ba190c32106f50b5e16b81e89ad70c1c1134d6983f607c26b3c355037135962008d63819a01e26b0c2d30e09357e07d8ae69abb089c0e986db860e1b6a6a9c6670d4934fe0fa81f304de07dc69f4d43876210cc1d54d3f844a34f663d81ce9a671a5c3528d3298cf319c1ef4d33839e0894687c1f704de07c2656c05900360df40064c7586fa343a38dc0fd0e2303ec54c470b859e0ad2383c58500420e72382c327056d1c0e02c818302e11bfe1dc802900991be620083de8dd7006466f46e785e60baa372c0fb157d1b6e15d82b68ceb060c00b8122837f0cf469f417b837e05ea1cdc37d073507060e086748d7b019c38540418602) (ReplayFast.packedGroup 6 0x16442f6411582560bb4347811491cf251447284011295236614c826c91af14a431c48cd8a563a32463c311056d22361eb846508be173242bc30f056d213611c81ce90771f94780481f84fa07c2409c52b033120062a281b68fe716ac76947f185fe17ec31447ef854603c23f6c4dd09451fa620883f28fcb0eb422c83ae8fc30fcc22b83f48f9f168431c47bf85920ada3d8c015072d1e6e11e840102051e661dc8e2e8f2f0c8c6fb479588f6048a3c9c3231c951e1600986788ec7142c23c474d856e0bcc15c473588260fba378c5a50afe3ba2369c34b03d23adc67e4687876a3312342c4571cea11e474b84768d07122c65e466186fa342232cc31d05ce0ae22fec00f18a517c6740853b07e515461db85770b35153e100859a8913072c0e383730ace15841bc842701320cc413243638486073a198c1cb038e006404a42dd839607141bc836d018e030c01582848523159c2b08d7b0ae215cc218427183960714645422b839607140e1c02d087e030a0bec63b090e0b042fb41058c2e1802081cc6507c100ee2b281cb038a071c2b081c91e6600ec00c801702061d3439a8763020a043408587930f0a12b42fd85fd0bde1e643cd82f1099e0cd4292817d1a161e5c0a981810d0619640e1417d839607143b181c90e6a071c3a6837706e60de41b68795025a248c4948f3703ee16746fc41058076005c082890682f704fc33d86b4820b040c0e581c50ec607240928734820700ec00b800f02062344082803306ee00641bc81c502f620ec109817d03b70ba448e417d838a2164093890682f704944834105838a071c0e487b10f7e053c0e481c70f6200ec00b81031e66000c0e2890902da05ec290810482f707240e287bf0fde342c3f88133120d041601d801700320ddc1b981c9020a17bc16d87e10be21fca082c1030392071c3d8817d0d0a196c34186d30cfe1a2c082846d0076005c48481c50f7e000c244854f0aa205ec0d7836301a905ee0e281c702da142c48a816b060e13940e487bf0142028c6438ea5121d041600181c7038a00ec00b8103121205ac0b681c90f7e1ec479989110aca156c0e58561122e12943f7852108fa05f4343871703b61444082817b0142028c48787db0fda08ac1f2809883b718ac3f983350c7905ee08181c9038e00ec00b8003038a24240b5830702da13943df850f123e041405086f0820b07140e380030076005c081890902da05ac00081cb11ea05ec06141038076040c082417b86da18dc7674105839207143df81c70f62000c082816b0fd205440bd41058002006400b800f000a04120bdc0f3124104160e481c70f620414183837706e60de40e487e105b60abc0798923027207dc10e8cc703a215d413786950ae2312c1168229124d04e60f98924821f03cc49441038076003c799810311b204dc49441038202000c000803b0032003c0818033038a071c400812511a5040e0878377038e0de479b8813042604e40f582b50576040c45c4139838e071440081cb0182207c05088cf026e23da087c8d7026e248a01dcf3306ee072c0e281c706e60de41b688ed02f60cc43b1880105ba20ec01d810b1e6e215c0ed88e68077072c0e283310ec6071c40088e9007621640bd82dd107607ac42680010006030446f829111c2004446688e3027203e4472810f02d60c8c13888ea866305ec09288e285bb072c0e481f70066014c466417b838e07243d888e9007607243f282e911e5043e470801d118e000c0e281c706e60de4472817b02d60c8c1988333055e098c446403b91d2000416e803b03ee07ca01dc1c911c61f3c4748f3311da3cd40ff801d03b62334470813700761f84330810f1dd93cd64718f35119a004479cc0f311c13cde086810b11713cd679988ed06da0de41bb837311ce238c01880231e6a1984093803a9e6b071c0e486930d823cd23e7c1c5039220ec09587ce9e6b0e240e8847b0576047a685c5650ac2342a799c01b003e238407988e29e630bdc0f94ef988ba3be2797c2fb05e607ca796c01904be07a2064c2cf19a1031e063800701913cae188837a9e5305ac793c52b03353c961e1802907553c8e15a826b866e0ae2133c26706e209aa6c8c3fd1b213c861ba836f05e6079c0f0857f04d1131e1bf838108b6110a261c4c70aae130a10dc2f5053607ac10d4f1f8a9606e278ec1f503e60ad415c834d05360bec166837a9e37136426883ac9e3300bc28b85150a763c5e25b83ae9e2b15542af84489e27097412b837a84b7095412d837a9e230d5c2a1860f0c953c3e2d18e169e1b018c21f83f09e173b7c6ef85ea9e1300bc77083af09a60f5a74cc29f1d323b7c7704f078a76112a782c1f306a60bcc6f64f038b0a079a780c3d707593bfe1ab86489dfb00040ed81f09df708c400381f09a9309346a445cb849e15fc2e54d49846208cc73c8d489df30a7405c80ec9def093412784309de316ac1a9834b11753b361ad8ecc89df1adc36a84ee9dcb16ac76986b107560ebc762c5391d89352600c824d1a923b9477881e89deb18ec2fb4ef380ca08ca774c007000208cc11881e503d23ba419b8ef29de30cdc7784ef3869a3bc614d837a9ddf14c40cd4eed8d820e22775c52f03353ba60f482fb03c93b9e33486ee9dcb093400c8d4905f607a2771c47908ee13442624ee1805e0eaa76fc4650bd5))) (q (ReplayFast.packedGroup 6 0x1a2c36a81af069213ca083c0cf01ae07140e3816f034624fc4a581cb06e6159c2b0837911ca09a411e8107085a239c3ba4107838a071c0b780d7019e068c1bc837304d2252c49f88e5047a072c3b9877b01a218ac3a1832d0a3a055429a834707b2034e27986d90d5a0c32068c1cb12a618b43be40cf81ae07140e3816f0346252c06783f701a22514083805d01a6239446a8407128232644a4410787ee0db41f983ef0b4e3b3a069c05d00c6239406688f881a30fdc0e581c706e60de41ec88e70132034413240cf838a071c0b780d71296068c49f80cf047624ec068c92101e6328c48440cf81ae07140e3816f034624fc0aa894b0396159c2b080cf01a225142168e6500d623e402b80d311aa0094138886d0181034e49f8e6511f2072c0e280d307c21b4432b81c10449034e49f81071cca232c29a85bb0b72146c06941078dda1bbc367865707be04fc11240d38376071c0e484551a4619cc32d868b0dba06ac0d7813b06be0d1c73087ae81a3033c0e281c702de035c4a581a3127e055446581cb03760dcc1bc83d901a209a40418d251282042446a81070a6a0a5447c80a101a60894352869d0d8a1ba41c5838708de16ec28f84cb09dd041e06b81c5038e05bc08488d50396068c1bc837301a209a46928941019e020c047893f02aa041c14a88f8820f071c0e480a1044a1a94362838b070e11ec01a811d0f6e041c4844109838a071c0b780d703460de41b980d103420992068c381019e07140e3816f01ae068c49f81550ace15841bc836d0212239421881f901a20e3c1b288f901420334051888911aa224c09e8282871f07243ea8015071e235401a888e83f324fc08488e503f20d9603182958456250a0fcc38106f20db447c80a1019a028c44588d5113a0a0c00a813d87d222a2084c1cb038a071c692805d1282024c00c8017127624244a181c311f2028411286a50d3a1b14638838b0212074a068c1550a6a0d1c1ec81c5038e05bc06b894b034624fc06888f9035e1a3436b813d03f21a8411241f980c6072c0e281c184de05fe060802b127904f628d862d09e5034606b81c5038e05bc0d1893f02aa252c05082250d3a1ba42dd862d01a2169c4a940d1838a071c0b7863912a5033e06b81c5038e05bc0d1893f02aa232c0dd837306f207240e088e504d2205c3eb88991122147429a8347065a07e44a282950c563a2c27988f90db21b5c06780d10d12113435c813d02fd0a564a9862d113507e673281af0d1a1a04080817e838324fc0e581c706e60de404c82650662015c02e88f91cca25120d1c1c5038e05bc06b88e918a6254a0d0cea3127905560d081c1065a06a40d181c5038e05bc06b894b0396159c31c85a70b52251449f81f9052a16c41a488f906ca015c16e84331bf605546c3445384de03021b2c1c506e6159c2b08379085a09a44214349886a09cc6c342958ab6072c0e283730ace0de443e876b10961474134806b1cc2027c21a844910e907e619681cb038a0de41b685b3044208f443e876b10aa14746748e60838306840e2885f0a3a072c3b081a90346071c0b780d71296159c2b086390b4e16a44a2893f10c60cd42d885b310ba327c216843500d639820d4c55b06da192209fc26f03960714219813e8347035c0e281c702de159c1bc81a312a617a443088790c5a21fa0d1c1c5038e05bc06b894b0346070413781a90baa18e437986f50b4e16a43678657128a24fc2db83de838307140e0845310a507060d180d7038a071c0b7855b03960dcc2b383790bd2218443986390b4e16a46fd8449127e00b4060822100ae09a442441a98ace0de42f481c510fd04fe063813e834710cc06b81c5038e05bc2b3856106f217a443c86390b4e16a44a283db086a21bc47c842d00ae0b720d0c1c5038e159c1bc81a10bd220320d0c1c5038e202c3ff816f01ae252c2b38561101e18b42d885b312a6200c3fd86390b4e16a44a2842d127e020c0d08433086a0b7447c41a18ab6072c0e281c70ace20146c38dfb08920556137802d018104fe05288f881af04fc0af80d6827f035c0e281c7027e055c3ff413f82ba035e0aa856706f207e40e481550fd6035c45f8295038e20a40e58791038a217c0dd8837052e133c1788335034206a40d381a306ca19dc33e813e83430cd42928455052e133c178865d0aa606940d0865f1a4605dc0e040d7852a05540e487eb01ae0bb4354429582aa159c1bc865103f317a445e40d782aa0d2431e829503921fac0e3882903961e440e2885f11d215941bb81bb06e60de41b286b30d6a19dc0a1870f0d3622d426688870066164431488370b1e149432781f9117a073422a85b301ae2254035826c899b05541a4863d052a23a42664349838a217c1a486a9991622ba31ec1c702aa20a40e2885f066a20da266c1c90fd6071c41481cb0f22071442f856503760d94359870f028622d42c886a8828719f433b84cd028516462f788370a4a18f214ac1cb0f220a5414b88870b2222f2684c55b06da18243254cc7838a0d0c42d8c8b8ab60db4632c60b0c95314e2d4863888a7159c1bc85e8828700d4229814302ee035a0aac155038a071c48fc15b101523ce15c860f08f123a62ad836d10f718ac324413f9a4605dc09f4835906a054443d468f82a2149443e45ed838a071c0e487c502a21eda2c8c56706f2) (q (ReplayFast.packedGroup 6 0x19ce1a5834d1c0d197e2af8f151e1119762588f1b08e9196e1fa87e11d2919462aa85570959193e2af85630959193601381f28c7f009c72f463d86b206e2316c1c9038e046a2ecc39f0bb20e7c6cf859e8be311d423c8527095917b625883bf1c89177647b80f311e9176e1ad86488bb30a7c2cf45d5851207c2130c26104b20dea2e1c61109ae150c25f45c182f2167a2dbc2e9056916ce77f86108b63366c50d445588aa282a2c8c5270a5a0fca28dc51b1449154e19282b68a9b03ec4f945378a72131229ac50905e21a141fa452589b611d228fc5270ad1147601483c30759146e07d89f089570c8c15b44a9895615742544519897611d228bcd6b056d13ce07d89ee89e308ec63e870c89df105c2b444cf9d8a0fd2266c0f913f5132e64d8c9d09ae0e9a263c11b194a048a22ac0fb13d111461a58f2a889b135c742443780b236521ffc5830da50fe61d98ebc87d33afc70343db802e39c21c7c01f1b710d9617a8f2086c310442f8435f8fde39521a3cebb1c0d0d0e015881e8433168c3f4421784320dd410b433587921a0a198c24f0de1070e03181c2865f005c728432d80ba1cd2186c2f702910c2614c8e7c85e3169c7494297804e3b4214ac5791dad0a4e0308ea084e308f4112424580c23a7a115c3231cb507e61ad864a83830e0c35e40418392010209ec5ab027903562bf80d481a30d4406841bd86aa20020d7c4db0fe106b6031822a8357151c26341a38afe3cb20d0c35d1e3d06060328ea482ff0c14408417989aa3a220afc57d1b5505660328e6282af0c1473f41558b5622ea045c52f0115050e1c08d1a828307940018232827f1174076413d80d20fca09dcf2f0569045628c85550a2d035600c825f03c9034631b80cf8a7a1922018c0d10062057c01880d102ae034401881c5038e05743ff4031838e00c441480d1038a247a018c0d1019e16bc0e2813f0bda05440aa815901aa0d841848cc7022a133c09d868f0c9e1c4c33d803101f20502018c0d1027e05440e281cb0ed217b40aa815901aa0d8406785af06121a3c09d864f0e2e050c43387150dee0d14428834310b600c4019883f0436164c2ee813c82b30714068813f02a2193443e415583960714068813f02a21da414b813d019e071c14981590b8216f4390857081ab0714068813f02a217b406a84c9099e21dc684811481ab0714068813f02a217b406a82ed05e2216c645811481ab0714068813f065a06ec359815501aa05e4347865c82f3027c0e280d1027e0544067855b0ace0db421b88710892168c31c864881ab06ec09f832d0d66055422687190396071406881510ed2033c2d7855b06da03542a6813b10f618fa0aac1cb038a034409f81510ed20cb406785af038e114422a882f027a170c09d815900da091206ac1bd0cba196c0bc80d4827f03440e2814f10bd04f60e281c71066054443c411581a2045445f413b81a207140e38e66822b07140e38834820f072c0e3877b00de207206bc1cb038a21c43d280a11149034e25d847881a307140e3816f127a07140e3816f05720ba44a740cf8ace071c08381cb01a208dc0e2816f01ae252c0d1893f047624ec00c809300ba015c2ad80d30892071c0688237020e072c0e2816f01ae252c0d1893f047624ec00c809300ba251404c83f707be1b2c642805711f2033c3c682210159034e0e281c702de035c08380d1046e072c4a581a3127e08ec49d80190126015c47c805d086a2512068c10700d6033c0d18155038a071c0b780d71296232c0e581bb06e60de40e480d104ca034c1fb833100ba25141fc83ff07f625042c281150eae1cfc3c8832d068e04f40c087a50cfe1a0429b868b0d72250c0d68d170276235208ac0d7038a071c0b7810703460dcc1bc80d104ca034c1fb833100ba25141ed894b07fe01ac06781550396072409e87510e7204543c6413d83460dcc1bc80d104ca034c08383f70662017402b855b0ace112208ac3470a6a0cb40c0867f0d1604940d640d383460dcc1bc80d104ca041c06780d7038a071c0b781cb01a61e2c3d083310e9e017409f894481a7034c0d441098ace15841c0837d084d034e06985a70c71034e06980d1020e020c0d181c5038e05bc06b893f128a0f843688657044a09bc0e581c5069205fc47c40d381a2041c0d1837306f2099403580cf038a071c0b780d7127e055406981cb038e1d2c315894b044e1a743748109066a16ea084c1cb038e1d2c28e81c90e6614d42b28561030219fc36a84f108da328c484810b021a1e0c3c782d1094d034e0aa85350c56041c03580cf01ae07140e3816f034624fc0e581c9068e034c395851d065a04240c040d382aa14d4315810700d6033c06b811501a61474196818109e61b5433f40d3868e14d4315813d01a6072c0e381a0822b033c0e381cb027e04f408a81a18a361d6a09ec1cb038e0cbc3ad4115827e055429a8155068e033c06b81c5038e05bc0d1893f1296232c2ad81cb0376159c1bc836d027a1a2c2f48759069217642ed81150d6e1d2432584c90c1e1d5209ec0d7038a071c0b781a3127e04f40aa413f82aa0d1c29a810700d6035c0e281c702de068c49f851d065a060433f868b027b0d240d740d1820e01ac06780d7038a071c0b781a3127e05540e580990ee61dec3a183f7068e14d4068851d065a060431581098cfe) (ReplayFast.packedGroup 6 0xa6c0fa4c97840609e470c4c8b8c96052c6d74c7d85fa0ad2631c4d709ba11d2629c4d50d19311e1008cd098830a9c07841d983aa07643034b3d8af233c2275c05900ba1452274c4e9166613ac60744e989d230842768b3489d313a42738b3c987b0e046764c3b867a0ada399c7310e5e0884399456f870215bc2b6837d0b92173c2988461085130de15082628d970d4c3654c338b0a0792618c8a905152d1e2348b4695fb0b4457e4c2985423832612c52f094d308e157847908ee045c0b7817100be3aca0cdc33f0335305e19f8eea8d130bdc3444c0985ee326a0c8c05d0d0615a4206819098070bcc6694c0180123c7233fc02b04f235a2277c2f30cfe13bc64b46a18ad6016c350885697df0b8416282b497d7046c090852f03312fa67898d3a97930b940db42358b5601a418c827b04692f160108f02945f16445174b9f88b638221f2c52907ca1452532c57f0b912966168858303c522f613a88bc8dcf0ae437382b6868301941a0816a88ff11fc5cc8b9f0902296223fc47f14ca297a23fc48708fe2ef25c0c4c30982134c1d54b7d82d62dee1aa82b8917b07ec45e474b81821d2c0624b4d84da169411a4b0388d217aa2a5c54b036d22f61238b030ad622f25a4c32300ca08ba5a3c2ab01d92c0e12382751df52bfe00082d1056a2bf61ff82b6952b11d4000858113e12a461a9829f06f50c26100857903ce078c00083091bb92a3e04a845d016e39ca517c4d10cb528ae29384d10a7215a2514ccb50b3527c64f88cc4944b0ff41f04a2385e60be430049fb830605b24f8c39d1d8a11da4f7c53d08f1277e29d856892a733141cc84d11db5253e1dd8ddf0b2d203623e880c92970b6467e491f817a05ca046c08d02263bba445c019111521b6033886c87a7009c1e945358b4e14d244cc579113104162ba810490ff15d443f48e9870632c233fc5a90cfd0d862d183608dff005437f47e980ce1fa2386c0670e190946032825081b3003c06c8025009d239e1c0802d1a0d232e0c1816a815f02bc2728307033a05ca419c37f18c5011602286dc852700bc1498061106522fe1e1859c917b078c77e81e48ddf00ac14986ee917722ec2ba88bc909315e442448bd8bb215cc45dcf250a3a0f0c10585411b3a1672326c20b0c9922d602d8d48915f0dfc716487d805e21f2452cc9b0aba066244ec01303cd226e03082328ddf01843774899800a002442444cf80c610fc01684ce90fb3c941e1820b002221f2223c43f088d225621f8e408fd3169c3f4470d8b4e1c32449c20103e5223e26886109117079c0f481fd04b5221e230888691131674443c2a90bd121fe30b85fe89d713ac60b42518b4a094418a823290fb07c477c804e90f7150c322486d8b4621b23d2c6170f4921e61b5814a90eb119c1eb47cf906a1f3a1e0c3c1075121ce1fe89c490e308040f2486f8b4a38da436c439087a15a420a84fb07e5219e1fe823902051816709860490c7150c32448618d8e1b446ad485f877e187c2cb44cf8756133c1d7485d84e619c21e9cea307a5133e0d6843f099e3c3242dc24d03d121562d4823490a713b41f048518cde02b2425c3bb0bd10f4e76e8e1d03fe0f4c0f981e705320d4c797837a9093377410081e71e0a079241fc45f1e1120de7978dec8f4b18443d283ae906b0d44325483384fa0fa2417c6070bfe0bfc74348298b2211ca40fc06f104920762ac8426884b107421246f790021bda408c23b0449203e6eb8e90901b121c536478b8f1615ec2b98bea9017202c5148575145d202e2bd8573145520061fd8d428fff08dc036823104de02a23f8c4bb075d1fbe3f7857b0ae630923f7cc230aea30a2220c441087615a23f5cd430d2d1fa628783f28bb3176428e47d5896a0f041d647a187ea1e841f841938326047a3d7c6110f4b0d5c76747a187ca3b847628ed48f2312d41d6478f869e06da37ac6f50b0215dc2be8c468f1b155c0dc477d8efa15fc2bd857316f91dd63ba857b0ae62bfa3c1c78d0af615cc5e2477d8f061df23bac77515f91e365e1857517911e2e5f4857517dd1e0e2bc8583188d1df65c0857516f51c86390857b0ae630f2390c72118751dd62ba8b028ee71dcc2bd857315211dce54a8575151d1dae3b585730aea30da3b5cc310af630ca3adc6670d2d1d6611e82268eaf15ec2b989de8d33090c34c474b8a9206da39ac7350ae615d45a64735969215ec5a347218aea310238cc24319b10d061a082328e2f012c6a080508e1f11fc387471588fe11f454a4713938615cc4e2470f88fa29ca386c50f07e91bde11d8d328deb1bd4604857318051bd62ba857b18011bce0fa82f503e11bc631d8de68ddf15ac13e8d5106863ae469646e983ee012a36ec1f103ea0bd410e46d9809a33d402546d783d61b5635b804a8da7393c36146cb853a0dea35ec2e90c211ae61ac81b68d6f051c0a484e1009d065e04980970a62065a212c4250ad11ad629d8e0e8d670ec42198ee08bb300bc792820b1c3207cc0bc85d889e713cc51146ad83060472354c56b06320ae41a982348d430c3c19e82328d37024c6b6809a8d1f0cf4132468d85fe18a2345c2fd0d13135c64d468588960fc2341c1c70396024a340c2e903dd19fe19282328c5f18ec317467d83a619ee2dd86e30d2913be1a98dec8323064404d440d881a13ba33bc43d1e2d)))) (q (q (ReplayFast.packedGroup 6 0x1d1627283e107c610cc3a240838396071c3418083012921c62bc8870923307140e3806502d9242e0e381c9092e3a72458c4111a710e4e1c9847690cb168471b47cb876e32f23d2c06702d51e6e3cd87a48e8b072c0e287cb10ca1d14039875d014e1dba3a2c1cb038a071c3a280a70e8121960e281c700e2028c03787fa8f971ddc03787ca8eef072c0e3877700e61d420fcc51102d9035e48581f9005e246406b82e91c4e07ca42cc865116204b442c4865825e04ac43249598ab607140e38561091214444aac05f02d92476079837706e60de41b68915190e328248cc93701ae328c079891c9217035c65188dc920b34b449641ef840207ba481c3f7020523fe193850d00611e963d2892691bb244c079892a83f307e44ae482181e6244a402cca304d91f764a280f912591cc601c80370e611f2e0e281c71042028440244898ab60dcc2b0836d09111e96079890e8b8b03cc48a44898656145401841f981ae328c24481f900be09b20fcc1f901ae328c2ee448983f2035c651848906f20db414281cb038a03042ee4489805a17720fcc0d70ab6159c04f844903f2328c0d48d2306fe12ec1d78479000e18cc24445bf8b42385a244c0d706e60de470b857104d2161424441f986da156c0fc8567013e11241bc828506ee07140e482eb0b8a1f7442788a3025624da0fcc37706e60de41b681f881af072c0e3837306f2099413185bf00760df42be801b01ae02522e2c43512ed07e6139895a821f07e44b7403b8b7e0de41b9826304ca072c0e3803b021e025400580d780b232a42e240558396071402a80d683f310d447f410f86f20dcc1318017021e2454079892c821f00ec002837906e6098c00181f90f96139411b82650002156c0e281c70ace158408788dd0ae239ac2de85c502d60c1c48187a508920ebc28884e5097625a411386a50d9e0f8c21a89048f4b072c0e280c3018210cc1cf826f0f4a321c4b449038ab6072c0e285670756166c219844903ee0f8c06086c904de31c464381cf12a9237600080030ab6072c0e285670886030c4b288ff04e610d47148224821f00ec002837906e6098c00781f90f96005c13285650ab60ddc2b3856105b6043c2b88e6b0b7a14442f884bb0b6e0f3c109859a821f0ddc1bc837304c6005c01d8005001e000c0fc87cb09ca08dc132810f000215942ad81cb038a159c2b0862511ba14442f88de10b7a165c2cc83b1079e0e7c0fb80c31206242c0798922920733cc0e789030d2e10d463548dd86f20dcc13280051cd51f2e1bc837304ca098c7358d1a8dd3074c34b86950d9e312c69983e283f30de41b98263002e24641bb837306f20db40798df88077043c2df837906e6098c03582650aca0ddc0e581c70ace15840e4857b0ae607e404a800f002e08741eb84ad05b600ec4ac897b11ba246416084870fc600e43e541f9846e0de41b98263021e09942bd85730006001c02c893b0aca071c2b081c9129225ac08e847b09461ba44b981f912c525ae07a89189207240c24388f48dd315940e5856703920ec41eb86e919e507e62ad81cb06f2072402683ad0dba12ec0fc410f8b7e0de41b98263021e01644a080f91251043e0e581c7012a005c08789108b8b156c2b085151a3516fe047837906e6099413184230b7e171468a896a9b37156c0e281c70ac205b40b583290a213656136893b0022341a49dcd9b1275341e0e381c90c5a047415d847b0d2109b60ef890701f22422047cd07070a159c2b08ef71b2a09b46ca8d0700d20e04047800d1b3a00bc6d58dae9b7303ec46d4daf80d20e04006802f030224f26d5c0f9124936760c0894301f224aa6cdc0f91245365668383851adb159c2b08e3b084d35ae07e892e9ad303e449e426d86e60de413685c50285356e07d88f09a9303ec48048fb803a23ea683c0830ac2159c1c2842906f20dcc1318269070216fc70b490d86560ada47ec3811a0d23ee16c862c83bf03cc07a892082130ddc1b9837906da2432041c8fb01060e1412f848911fa042404785650ac235246ad81df08ee32342564d1b806215942ad81c506e6159c1b68d1a83bf0e1412f848906e60db4285850906560adc0ef85709ab7328c47d4d49870a348c2b281c70ac20724316811d05b2128a691cd2312be241a691c95f01ee24ba4afc0fb01e6245a47ec5650ab607141b9856706da0fac2d38d2291f7020c04788fb06e60de4132841912bd23ee1c2823707ee159c2b083d9084e10a412f82530b7e1714047808311fa329c6a488fb0ab6072c0e285670056110c0614d49994e15c400483d90ab6159c1bc836d08860b7414481f103ee073c34b869512ca1b3c62583e11a67089c2728307006134b6493834911ed348e0188d1b886e0caa47ec5610ace0e141ec84290106109c12983f707b2156c0e581c50ace0de41b6828511fa0304063802d088523f611b88fc91f725541a488fa91fb0de41b6837706e6256c1a488fc8db3072c0e486d892bf257c4b78ca786fe329a685c49b093e15a2683c0251a0d34261a8832a99fb0c046974cf585860ad2678c541098133b665281f506b20dea5bdc3fd18b90d3e1a78b7a98c7318c0a44ce980422f1475481e884d70ba413585b699b3142c23b4cd388f211dc2688541098933461748ca48197018c06545258c4e3a1c2924cc783ea009c10e4ca583e6) (q (ReplayFast.packedGroup 6 0x7142b08379124219840e986970d2a199c625807500f21b8449484a307fa24b4055892704c634343ae893902a614243bd40ab8cc20af449181a70576074c34b866700f204042f7837706e60b6c49086e11252101c49983fd125a01a405584028cc324840d381010bde0ddc1b982db12460af411b82390486249c4998403001624c4264c5731c69100e2d2847b046209bc42886c301fa24bc24b892907160fdc2e785731261040615e81a7057617bc1bb83730202248c16d8e9b00060004055840508062482202c1c5038e06040b58927060e08e4675440392460aec0ee82390486249c49985a5046208cc13782af015a19ac63881d103ee04e20eec1cb038a071c3ae814f0e8502ae491806b06e60de411b826303a6060434986971242321433380ab029e01d2080c1a7038e072408081dd08060474483440381fe09b40bbc0ff0302035c086c2531a45040615e81cb038e0724342890702021d4439c810d0f45040615e81770d0a241c0e581c908061014080873a88070af40e581c703921d4c2018405920e1204243892f125211d41cf866082ef0af404f81cb038e13240bb87530d0a241c2408487125e24a423b8cc90e0d05de15e81cb038e07240bb872f080a1de20bbc567013e156c22282bd039607140e380730d0a241c0bb892104a6019c497816d090233243cf4685838e072420144c9857a072c0e381c90ea21ce43d18405821a241c201c01d02390af60e381c9019a234c15e8011023a101415e81a708f6033446980110576072c0e486ff005224a4025804d03ee0ec445c8402880b101415e80cd11a6004404f84c9194608dc1c0837906da248c11c892700d216ac61882308993101415e81a708f603344698011013e0aec2ad81cb0ace0724264849712521abc1fb84071266168c651892303a61a5c3628389076201340038684899313242028381057a0334469801100ce22a449246e1892e35aa357c8d30022341c2014405819a234c0e581c9080a1bfc49544c9925e03f44904405925a0af40d3847b019a234c008809f00d60aec2ad81cb038a071c2b38561039224a421483fd0806341c67c806d03ee200c02580a30052111441544039946248a15ec0cd11a6069c2f7837706e60b6c751892484a707140e3897a83bf24a4243806b038e159c2b081c9125a10a41fe882d02021fd20d3c5ef0aca07140e3856106f20db44bb89291b721f8c47b81df1036238c2038933034e07342bf825303d2093c31684ad057a01bc06688071d4e02841418822857b15942b08907095a1e1a129c5650ac200740098907095a234c0668786834f25dc0ef82531252206c47184071266168c1fb837706e60de41b681a70b9e15cc6fc41a792ee077c12983f71252206c47184071266168c2b285610bde07240e38923103e047c2518e4d124203fc20184050fc623dc6dc88c9039606ec1b98379046e098c09e87f3086611c4316801111a6033441281a7029e1d1c3958755057a132437086ae904b03340e581c5039202ac396866b18e21afc0e780390711207e40d88e303be36e44bb85ef0aca071c2b08907095a0b0440f8786903725dc0ef82531b7224a42f78565038e15840e4896b00ba241c2568d9d1049094e1fb89290396071c49683fd07f6238c4998099034600ee129803a83bf36e44bb85ef0aca071c2b385610392077c40d8907095a22ac21384290346209649182c11a59206e3f181df11ee36e44bb8929039607142b3856112d6238c214862d0716004400e86c311a6248c33280cd1ac601dc3b28239029e249c3ffc1811241077e3f188f71b7225dc49485ef0aca071c2b081c903be047c4b584a311c618b41c580030022007436086c311a6248c6428665019a358c03b82370472249c2d582310ffe09bc0a780ad124210cc0e041df8bde15942b08977095a241c0ef8cd91a451f8e6dc89770bde15942b385610fc601ac6eb8907095a206c4558429104a34e448648ab838e0724455882d02161fd2486c9771b721f8c6eb8d22904b25dc6dc87e31bae09b240dc5ef12ee24a46dc87e31bae241c2b28561095a1e1c0e3837306da0ff4203806f00e224b4499882510360b04491824f01ee24bc69c8e7b1219375e49481cb038a18b40018001018610cc6eb83fd1b5e24b26ebc38b0d861b3449581ad07be24b26dcc9771252071c0e4847b090e047c48347e392ee24a4471896b00ae241c6ce892305821f8c6d7c1ad125536ae04a808f0d0536760e581c70032323c04147e38bde25dc4b589070aca15842568929090e1e1c02b81cb038e07243f1896501ae020c04c8019001e0fdc49188d3006633e26b4c1cb038a09144924cf3838a071c6794d398a161db24bbc96f1a7209b44718977125e0adc183896f120e0dcc1bc8181124e19544918585004207a406b82690a16019c10c46559c7a08e432a4d3992de241c0e581c71a4a006c0ef8d338302035c3804d2d904a04043f14cf380be05aa4bdc50b00ce05b24bbc96f01ee241a3c3c1cb038e07243c3875302161cea4b9cd2501ad25be00f862c92d7005c316496986f20db41bb83731bf1251e07d80f9128d25960e581c5048a24940c08d6892bb03e44a04957864a0ae24aacdb911a5220647080cd11e91f264ab8ca3122d1db60e281c712a900d6440876d006a1f224adc0390e591dbe06682390edd) (ReplayFast.packedGroup 6 0x29a080c101034f00ec07d80f911e2094c47240a9834a02a40d2803b038e07240928e6500da1eca0d2c03b039607140e48765024a1cda0bdc0f31221054615d814f8ca61b2209cc0f900750466079803a821b00c42ad81c5038e158428987a50a21041e0e281c702d9020e01d81c5039204c409387c080ef0044454407588f6317202ac239102900ee01d8075126a015424a807680ab00ec03a89350b0201541fb80831a06241c07a87fe810701d449a803b0b02043402a83f70396071c49380d70132238c08382390106248a083c075126a01541fb803b0b02043406b892d0396071c04c88e3080224cc65d89390ab6158408c8003073a1254497851109ce041a08cc10d00ea24d402a83f70076160406b892d0396071c04c88e3080224cc65d84891272046447b8927038a0de41b6814f02da1a9436782890e8900ee086892d00aa0fdc0e581c712520ff41fd88e31266026412f803a823304346b48075126a1604496805507ee156c0e581c5038e159c06b809911c610044998cbb0912256402f84951b4e0e741ca800101860e7c221410d821a01d449a81190942029a08cc075126a160402a83f71a06029a086c055021a238c49484071266168c1c08075126a238c02a8929080e38dc49941018396071c02e81010129015608c88e300aa24b403a893503960714053813911f6249c491823905a60adc3168151060e000c00080110d86234c3328c4b1ac6088c22988f682a3015449680a7038e0724316811f003e11ec1c58928829f07140e382271a1a0c1c0b58920827301d449a81c70392029c0c0892101fa24bc1698499023d046602a892d021b072c0e38d2500ba24a40528101802e029e086826c814b072c0e38daa80ab01d449a81cb038e159c2b083d900aa035c05281010132046409c85a1084e006c3418057014d04e62b385610ae231d42bd84268233002c00286828203029402a892707b2035c03a8935039607140e38101023204e44218817029e031c13782250d4a1b3c1f084e502a600c41938920829f04041ec805501ae01d449a80a5023204e40e38817038a210c4938433193e0c1c0a88cf3124104e62b38561085a10a42d08c74823304041ec80551209040647180a500aa249c1ec80d700ea24d42b38561047208f449189330b0616842e78083085102961ec805501ae249c03a8935038a071c24480a51a36238c0b68003023201541ec8489014a1db448240a580aa0f64244892701ae156c0e581c5038e15840e484e507c21b2436886630cae04e40b58cf30006001c27588f711c6040411c82251ac601e44698e65014a1b64421884512521bfc664410180ea040449a413980ea24d424480d7124e072c0e2830702d2089c114826f04e623dc06080010d06238c08cc2390203248c2c18de880ab24ac02a84e5020200c4192893880ab0dfc4b28119196201540178924823301d449a837706e60de41b685751bf1015647b83d90ab6159c224893706fe156c2b08571075e12ec2888031045a0152080c4e509da246449040ab886a0f7a041c0211bd101de2508d2280eb0ddc0e581c706e617bc0d3807511c6020c03b805b191e025434182db011e06044948921121635aa03bc5ef034e01d447180830576072c0e381c900ee001c02c805d124224b406b809907ee02ac08e847b01fa24bc48589291946248c67c8c5d03ee139401882af027102ae03a88e30bde069c041807700b209b2053c933125a23dc493855b0ace0de41b68905089217a4144843504e6229a041c37706e6005c2e840778396071c041868312e624a203ac07511ee156c2b380771246201402f8ca30302348c69c80a7004237c4016844305b9029e03b8923100a01d447b8ca31a4634e448385ef0aca158425681de80ef01d447b81a7057617bc1bb8373039a0b6c03b892101fa24bc4858daf014d02a6401806d1085029e4948921039a01ac0e281c706e6159c2b08379125a10a41fe80a70152200c036884312ca098a054c92d1242056c0ae886712ca249a053c1cb038a071c0bd407780be101203ac06b034e0aec0e581c506e60de415e80750156069449180771252242c49780fd1242060449382630472074c3ae8695014e35ca03bc5ef034e06944918101015601d421982bd070a04640dd81810b561fcc034892107ee023c118838b04de1b043618c850cca02a40a780768377248c035856503960dcc2b08379124e098c11c877903ba128c129892082330e1403581cb038a071c2b38561125a10a41fe874f0f3e1d9408c814f1a0e248411c8181124d069665180aa82ef07dc1d888b8820302ac0e381c908f60404497847d1d3a24a2080c47b015603fc03a8433057a069c15d81cb038a071c0e4890b023a24a4001801d0022120c49188d3080a2484080817702f71d3c0a7876482ef0ff4203892d1c2a24ca080c92900d60aec46481cb0376071c2b3856103920fdc0478429086207742d1823f047209044938e4b04620abc13781010cd602a40d2814f0e561d24176817a8203072c0e281c90cc631c435f807703a20e1c0a7895a815709b4691807504a610d44964075820201d405585ef0ac2159425689250042241c136817710e225a2055cca300eb069c15d892300ea0604202892700ce08e4374892c80eb248c2f78377034e0dcc16d8101057a01ac15d85650396))) (q (q (ReplayFast.packedGroup 6 0x1ce047805f00db01b4272803080db041c04740318062020c01d806d01f603cc4b8890b122501b601d8129095e043476a8433011e01cc033806501ae017c02c81cb038a071c0e4810b0f521f1439687bb02d201b43de88df11d604241108eac821b01cc04184af000e360c4b140a1825200ea039c03b0252156c2b380730142112404184af1daa32444b140a1811e07140e3816b030201cc1bc836d05120344050410b826600ea050c083038e072c69281c506e60de40e482190e7e1f143db87df04d2028412087d880e706040e581c5005a020c2578d830ace0de42f580c1035a027c01d813300e504261f188ee80e707140e487c7039607140e4872d038e1ea4047814d01060de41b680d7050a1eec722806d0666398429085230f860e343e040318076023c0a6803100e603ec11140738302023c018806704a6020c0e381cb1a4a00ec0e486ff035a042c084895500e6033409b808f010600ec0e581c5038e0dcc1bc81c919c204340938967122e1f2400f811b194608e415782630ee204ac3ae41098106071c0e58d25034d01ce0478253035a042c066803b01f6023c12981c70392072c39580831a4a259c0dd872f047a01cc4bc84110e6d00c60478109034a00c2084c031011e07140e3810900be3382084c0310232042409c812712e104e6041803b0396072437f895f01ae023c041803b039607140e381c9003e1c040938967120223c446d80cd0f9208e439781250eb9042647f808e814b12ec6fa4031810600ec052890b047e20840c081c90106072c37f808f014a242c01d85650ab60ddc0e283730ace0de41b680d70232245448788d1021200c421b830711c222043cd87690ef61cfc48d812b047215f43c48e1f1995042604180a5121604640e481cb0dfe234448780d7011e0de41b6826d110204240b481390506020c48581db057104e601d81cb038a072439981250ec21d7c110875c8213020c48581c903961bfc1be855b0ace0de41b68109005e00340108289089204e2136c0830ab6158400d84eb0d05090603688de847f023c0528083121600ec0e581c500be33cc18388dd005a030c060843304de24740c0c181011d02960e480830396156c2b280a5097e1bfc2b08511011e07142b381810eda10dc06b8d2301fe042c09388f112ce236c3e480cd04721dea085cd49007502962ad85610a2207243fc803b038a21dc09588b3038e20c40e587a70062023c2b2855b0ace0abc0c08437014a22b406b810b114201b447041df8ffa209a0bdc57d08223a0400183988273362c36e4101800e0132053c4110b46171a052c96f0105023e09c8083121609b2041c08f014a09041c08083052215842b38083086202940e281c7047e019c1298ce1021a09041c0856506ee0de40e480a7194615c42bd84a3023a047c0008011055e08740f981de814f029c052408f814a020c080808f0aca156c2b3817a857b019c0834241814a020c2b385610b4e168c2d583eb1a3610c211fc03b01f22524052823f0b46020c20c8381052108fe05280830202023c2b2855b0ace1584218817b82f6029a0c8c013167905ee00b8190814b029401d85c5047e05ec272808307ee0f8411f85610ace020c2148059048207140e3816b060e072c080808f0e02000405283f70ab60ddc1b9837906da1b2436886bf0cae0e1c1d88119194208a41378913018238e2120c181047f09b4052c23f0ac2159c04184290202005c05280570392071c08e847b0396023c38083f700760e2c36180f90d9a02ac47c423f838e15842b380830852005c08081cb011e1c043ee417b810615942ad81c50ace158421b8428820308fc01d824111da040400b817a8203020c080824111da00ec0e581c70e022572120c5610ace020c035823f085104f624c82d30c0d04066b680d681531014054806f00e61cba054c1cb038e072420287ab00e21caa041c03b010625740d48083007623fc1204083807603e401d8101027a01ac0d480a90fd20dcc1bc81c9127e0af41788509000600c40538083194618b449d8263055e08e40ee81250fa50af60d480a90fd204e209ec1a901521fa409e85090273251c01d4101820202a60e581c7027202a421688e501320af406b442d815206a40d280d711fe072c0e380990807356c01d41a5838a071c0d240a9835207140e3842d0152069603288411b3502a62168965015204e401d894511f20ff40d280cd194623546ca823708a6100a216c03b01ae07742168453824a1012216c0d7015204e40d483fd080e25144ba82ed11fe15940e281c70ac20724251811d00063382054c139035200ec05480f30859077620181dc880b071c0e484050f6510b601d81c5038e242402f884112bd02a609c85dd023224240c0891501ae02a44874405839607243eb806d0e6d100e0e581c5038e100c401806d0ec9100e0e581c5038e01cc038874085db15ec65d42bd80b6029400b826c824f03ec01d40838076072c0e281c7039204c409382bd01050b763e082bd8e5a01bc3d4424181f625b20eec1cb038a071c42187fb00de1d72051c03b0396071c0e480a3034a04940ee872e847f00ec07d80f912da094c4a0422d8396071c3ce889700da20aa054c1c5038e0ff4054422392e2094c4a141df807603ec07c896104a624f20ddc21f06e60de40dd41dd80e61caa0ddc2631946) (ReplayFast.packedGroup 6 0x52e0f5835b0f12052c32488630c8e155c17486bd052a376c314414b829618d4134832703da052c1ad831303d618d414d832719a207cc3258ecd19161d042a181e11daa00743ce41ed805e07b43858a8101ea2cda0a5c35b0f1207ac15b82cf0592028c14d827905720ba4325814b0c8e3b3464587870342150c0f28ed5000605cc3ce47a581f603dc518479d8f3a03e407e8ae48f471efc05147a181ea29a23cfc0fd01ea03e451d479d953a1e6e0798a4683d70d6c3c48299014607140e48d3b027238ac15882e903d6052c3238ed90ad618e2189c313064a028c142878985be33d23c3c56b1b9d01fe105807e8ef7018c45b477980021dde25d808e8ee30ebc3f2853b0a4e3c6c054476d897617c219bc5a51cd10a4619b82908ed314ec22b80a88ecf137c31247658b3a212c2cc47618a820dca3afc577002a14745278d171e4a13442968541088a02a2083c3b70aee12ec1d683a700021f2c083847884d315e413485708ebb01740ee41a7869607a40f382f5034d0f2e2c283d281db136c447407f9c32009c1be83cb002a32640278463115202c403f80ec8eb7318c26e830d18f91d561928743856e1d0c15c47539b06362c1db85410e6d1d4623b847509ea12cc054474f8a16104c204840f00ce125c24580a90e8e1d262a287628e8f05cc0b6833b1ddd1d162c086068e870bcc0aa8e4b1de204e23a0c2af1b9d1cfe00e894a8e7b033420088828e730ff46334737803e0e64662845706d91cce03481dc8e5f00bc54e472d88f211d4272847b18bd1cae0b68eab02e11c1e4f2857313c101d623a84e500e9022e0328dbd0a1a0564194808b02e11b0600086c08667142c19984788dd3037404a46e189f236ea28cc4970a31023e04784788db3125c6de46cb95e612ec5714195832a0472199c56b0a16019c19946c183062a3a35ac47509ea042a357c47906670ccc23b4693856e1d3409c454b80ca338c17884aa81df0d742a5403f88ce00fc077456189a60e7c2b0468b863a0d5c15c444b8ac61354722844a8d0b0d9c1b882888d0700a41dc83aa81db0a74076466b8a761122332c3ed07de15ac001839c860715dc3e58c770aa200041818d7f1b0519861a580a28cb70d2c0d340318062376a133c8d91182099a329c49908e9185615486148b1f163c65f462d8c3e02a230ac5931dbd17a62b585fe860b0c142718c9a8087010c64e412d8a5a117c054412b8bd204ac3e881350f9904ae095812d110917a641e87b9025e20e22eec4b908f1174650582731715171619b834d014516d6010802f03e2394c5e28c3306a60de22b4c68b0239159e24580a88acb15ac6c0456188b20f5218bc495062d156e22e8c4085170dc41b3828b045d14d623886068a4708ec6c34521877602a228fc4d91b59144e07e8a44890320345e9848114d114063878bd486f7007c24b837a89df14346718c230e0913ae1a98138895f3b543f2853b0151041e29d85270916088c05481071b09122611c81d288a714fc2a2847888a316a4324434186460ae218ac3150681081e10182070145111622b8441878a0e6221bc5410732115c1b9442d88ea1ad423c4425892a0dea0c8c3831cd501f6014837f001e0644108807d081b0f0c014804e837700740dd440586de0bec5f5440387f616d444843ff8b4e133a1bdc37b08e90fe615c82b50ce60cdc05143f581f62a9a018c03115f90fa60188afe871f00c4600437b806227c21bcc031106d0dde01886ca86e700c44a9436d8062342a1a3c03115210cce0188a2e866300c432d431780622a52178c03109dd0b760188a2a857b00c45f442918062300a141c03119d109b60188cec84d300c444c42618062222a12dc0310849094e0188848848300c4436423f806222d2116c0310f41088e018844083bb00c429a41db806210320e5c03104c10726018825a838f00c422841c580623c4a0dfc031066106ee01883fe835b00c478e41a980623ad20d3c0311d51069601883f8830300c4772416980620d1a0a6c03107d104e60188dec826700c41c7412980623702093c0311ba104660188500821f00c418b410d80623512085c03118a1042601881be820f00c466040d780621852054c0310ad1028e018837a814311f462e408f80620ebc29d87e508ea197428f40738062020c6c58c91000e01ca041c3b308120fc400383aa80e728ac1fa406f882215f41ca83b70b8e173c1528ede80db017c0d98e00807700c429384a509761f944ef83ae8063071c0e58083011e00c400d8d251a6500c6047803111fe06a2018c03b01e603ec047806d00be0194003800300de00c41fb80830396071c0e48d230f92259c480811b023a08e415d838d009a236c0e980718eb6358a037c06f007500c60c0803080df356c04180a3007500c601880830076028c2018031806201cc04785650ab6072c0e281c700e2094c25f80a901ae0284435880900de1d9a06bc1cb038a071c0e482dc8153072c0e480a902161cf40e381c90f6a01bc3fb40a9824a00ea038c55b0ace035c222810f00e100c601d80fb010600ec01888f10147242c79c4031815201cc01884e5020e035c0ee855b0ace028c22480708153072404181cb0dfe01cc46f88cf024e02a44804107857a023a054c08f010600ec0e581c904a6242c06b88f5026e02a2038c1c7045a1ddc038806f1031)) (q (ReplayFast.packedGroup 6 0x3862398c2f718f91c7e2a18d188e3b016446546c1870233fa049c093012a08dc48146b9886a09cc643416198da031c000878f02c2025209dc02f194a04ec1fc432186420ad4355c2df0145196e1da84b10759051e32181468c970a9c3a5464386023cc2210c421072d16762b985750bb100d62ce88870b2d00ce01a87310efe00cc3ed4641940a09cc5c245698ad2048a316c4f50151189e1658856819f185c3088357019d1806300860709b6384a30fc0f314d9186607c8b2a8c1700bc41446098a5234d428a44af8a4e3c6c25745f98402394a2f5c7b5056d0f3600e8579059e37dc06482b5079a07a22e5c01f092e32f22b7c5f918a5022e286808a8897137c22541f385ea07ca2a1c0590d8101b62ac806c894312843a244af805e12ba15ec34d05790a0e2c2828281230bec04845018ffe0e3a261c45f0ff112d600b86b8879700541e544458aee1d4a16cc577088906ee16c81ba80df168c03740a78afa029a1f2c5a50b950f4e29d83e487a30c3c3df43cf80260f4a1e6c2f50cb50e3e2948768825b1364096435d80521f521adc23b1a7d0d162a18610866f09d419b42ef9d321cda15fc37d1ab10a3e345864a844b08ec34b86a5039e074c113822505de0a3c15f83450d550c7e3fa82dc8497119c07541df843a085c17a8e0683b322242cb4097883a025a0eac45b089106ae26984670151065e25a80a882af0dc41424135823211e2097c543106904ae1a6813881230a8466140058af616842b88091000a04ac09740ef8aba158c21440058fb215ec2ff82ff000a0cf407782a501460c7443f85a11b9e0ae2077c7d90af617fc17f8005001604d41be83810b42171c07781d9038a03542cd845f08520d4446b4135867a092c051831f02ae2152077c5a10af6171c2ff861f10fe0df41c080050fb20bfc07781970b360f3409a81cb0852155429487ce826b15ec2ff85a10b8e1f64002861f067a0dac09a8262832f00142d0857b0b8e17fc30f81970fb103be2d085c701de166c0cbc0d7196a04d6321825a81df0df41bf845f079d02463ec8005067a15ec2ff82ff0b4203bc2e38157118204d419e80d703aa02420abc35b027104d62bd85ff0fb20bfc002833d0b4203bc2e3813502ae0df41c088c10122072c214832711ad055e005873f038a0354777815386a22df2048c00b06d60d441ae8263012205aa09ac57b0bfe1f6417f8005067a03bc2d085c708be10742b182ff026a035c2cd86270c16338a09ac2ff0c820d6c31388c1145103be2d082a5021e028c31c86430c8213f407785630bbe189a077c62d0bd5001600288650012002c2d0857b0b9217fc3ec82ff035603bc0d08135021e0a7c6ec413585da168446b86190c7100162bd85ff0b421f6400282af0c7214f41ab8c64807314a429c80a8800b15ec2ff8865000a0e0c1bf860909850016432837d000a002c1c082ed0b4215ec2e484610fb217fc16682d319c60ae418e838f02ae208c2f082a90556065c2b784290a5200e2097c37f15cd04ae1bf850080730dfc002800900962024095812f00721c7438f8153166d00e61bf837d07a2216401c8986825f077c3d68135025e1ea230cc5a10af60bb42e484610bfe14f4054861f0c3221e42f54839947603d4550483781f22d12418c4bb074d20b63de8503015120ae36886570d9231c46ba48298b6e1f4e17487d2904f14e4262855d0a290bc64ab82f10aa51a4e03283231aaa1a4c1194825830a0c440b545698ad211d2411c2c7059a028a410c00f1065206e286832719c60d5c4798c8a8f870b4c15b8653093234c408f8d270f8614ac70847f1805a1fc21b0c57d08223a041b0881a903f01a42d584bb1d921ebc3a884f510511d4621e84390152136c3a8481b9a06390c22c836c903310d44f448178146072440ac20d03c120361fe80a090130dfc55c480781ea2a62402c0f714651e5637c8401019a1b243318dd48ec30c8c3a14737805e07c235cc1830e01186e285806707de10f421c847708f21cac268852f01510c0e1db85770b2e217c30d84db0605069621e8439003e0db439b81a5073910961db876086b3030c35c80c482eb1604212408b870601940458329118200340b980bb06b101ee33186bf00f60e2c0ba87949007090c6b2435986b23ac23ffc5570aba389210accc70429040600181008ffb0aac58147fb86aa028a280c0f9166d1206240850117c91fe60238e48811b0cfc04647f78042094a3fac5590ac612fa3f1c10b07311f7e21d802d07660ea23eec40901511f662bd86068f6f1edc6fb47d7856a1f4e3e682b8810710e404147d18c220d4443147cd994a07d479785c48f9315dc1bd47c785960c823e2c1831aa51f0e2388163023d1f0603181dc8f7b11e423b87bb896e123c05447b9803e16143dbc2cf0f6b069c15a4791881e102421e81a50f2202a23d9c095119a025a359c2e919c50f761c386b307b91eae17487a781a20ae23b0c577075a0eac22285770ec11e761d68cf1075502fe2a480bf0c791e1e23083728727160424a839507263312385cc7f0826017435ec56b07e1191e36083f08b8714bc251433b85a60ad212ac3130f120b3c15b82b5098e0d2c0d3833b19aa15fc0f988bd03c207c412a8cce82ff05fc2e14313859e16da134c0571b49083e10781e483e70bac0fd80a283db2f4c0f5c0fb1591) (ReplayFast.packedGroup 6 0x216407d8a9e857b08043c482d100620fa452c82b700320af46ee47b7803a1eda3d3c7a708f121ae009803083df07bc095829490b321645994867862e06b231ac06105e111461a8863508a23422432c4bb092a1082431c58b0755216659f8859163d217e1dd85e50b3d21664058b408ca31944707485785a2160c3008dda8fc715d468a47b389ee371a35ec2e905720c1c414802b13ea255c3c08b0e810314c404081988d07028c10282ea8b1712c411144678a8202a222cc58b0add0ed61de80a881070ecc21c80830fde0ed21cbc447087e018c23883ee82af0d340ab832a86630d44324417b88b611940bd410b8b0212546d3810b0729026e00d809a865b01742478397092e0cb437f87b308ce117435e8398865b122c247847906620cb408583b58ad60e621cbc50b066611e43f1832c84ff0e5c1ce845904fd0db63418799087a0db208ec01f092e391c1cb83b902390db600f8439073e0db41cb411d803e0ed424b84b7072e0ecc1cf87bd015214ac08e4855941209cc5c447ef80020eaa30dc0670a16186c1f74751891e1eec09a882d085a0e9a1dac48b076a0e5c000865c8dff122c31646658ea21eba1b9c00106e5103e659882e87db12c425b840f0dfe0fb42b586648dff12c421c87bb0fdd199625b84b1081e19941d986ff1b19199625b84b1081e1eec316866487db020c31683ec90a321444ec823916ed214611e87ff136d21361dd884b80c618b40548e7507dd212600c86c08c3710fc30d41ab80c600b41ac81ab07551d1611a80a2878f005401283c701c2013237fc001073110862c0882e873700541dc87b1072e39d41cd40e7896212dc1dc842101521d14073849719fa1bfa210c01b091e108225ec3b3198a0e5400084bc8f630ecc01487b1097b115c6c64197897a065a422c3b70aee07621c9c3b70725210e352866718a91f761ac80f11bfe0dac6f7440f881e1f72120c067082a168c033824107e110562d18415081600e41984149861a31f40a448418ae6177c6c042dd8b4601bc208808305ba08641f68003073e22c241ec5390a820fb241acda90151205678685290ef51b1e36886c680eb12ec03a80d28fcb11d425784788fb71f943ed83ac9017034c25d84af08e9132e07d8ace824703ec07b8a36823b048c265811c84e3101c13847ff848608ec4e446d38da60e1a3fcc0f3150d1fbe23b862d89fe18b23cfc79f14911fae0798afa8a2703dc2894271991209c23f4c0fb01fa2a6a30cc6191599132e17e84ca841f083c05147db877e02a23e9c35306960dac1b38b4d045d1eae0fd81fd01451b5e16f86d685f305e417c87670759145e1fd85ba87170e2c34886c30576312c28b47a585a60ada35ac6a50d3a199c3628c7100f20e1c01b81ce8b8b074c348869708f61b3c6f584768b23001c3e9427f8ad63b2c221827f0d6a11da13fc59109b202a213bc27704fe04e42e2889a8f1f114c3c7478381fa1e923bec013048e20523b5c9a301f6270239ac1f303c11c4e38989ae8e0f08ec69e46b784ea0c3c05145c3847631ec0e940b1804e1f5c16f85c31c3a07fc00980b10e0e0b3c16483770d6d1c1e6b78d3b056d095600e8254895f00bc257404f80520ef41d5845d00a6013c39887068e2703cc4d0442988ae10a2383c0111a5d159e15b82b90dce0bcc1b382da87bb13fc27a856708e903b61ee870701d9064e165849303251c1e4e2860b0e0d0f76389857301da00bc39a40ed81da0f743b585730f0503b607689d48d1b009c41440ed81da274c2b989b101f226aa076c7130b6e09ac3d587d505d203b4414802b000e1df44e985730d1a068469086108fab045c77547ab8e261eac23b47a9933603cc4d1478b80d21aba3c1c0fb1355170e2b68013115102c670e81ff01610486090811b1e36170a3bfc0070eed1df62f7814c8eeb15d4292477390460c823b5c0fb135902c6003800300a2012c058829d1a811da678882b88eaf0d9c64544a185a61282046c003064e1c143f4850f011a05c239ac7d705d22782390c56b0a191bd616588c68ddf00b46f8457b88ee0ae415b81711846305a286c3270a1a18e21eec9d70ae627620a6c7ef0f0600bc39a814d0eae15b468c8772829b1bbc40587a90ed61bd43be83fd029a1da43c582390fde00a42bd8d630cce1f520a6c7830fde1df437a87a90ed61c843df878b07fa15ac1ee814d00ca1cd21eec7d704ea09ec3be83dd0d2e074415d82df10ae028a390c1f703e209bc3ba877e87bb1ea43b586f50d8a1b3c1c5847b0fde1c841ee47758f521dac37a83fd0efa38c43ed86a48ddf1df43c186ef00561e2c3f586970d4a1dd43ab884d1a1e38c23bac783005615b43ba47eb8f521dac3c1802b0dea15b43f583fd0eae1dd602b877500191fae3d4876b0f0600ac37a87db9a861fba3ecc26f1c611f5635286970efa1f3e11c8d5c8e43139423784770e411efe1fe87eb10991dd600b87738ee603cc3ba47b5801e1b023d6c1f704de1cda3d4c73506661c8407d87748af71ea42ba857b13291ea64cb857313311dfe3b4878a8eaf1d5c4f1857513b91da63a987358e6a03e43ba47538ad6019435486928c0700ac3e6452588ea0ad430182f90c1a1492363c6c71b851d1600d841b072d12fe01e8c0885f70bd417d82b486c7134c25f4071880e090c03883628c970dac325473f840e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7405a84b4909f0fdc1ef484382a6072c13480a2904f0aec382480186fe31823f8c05f0a0e06cc0b644a58a5a12923dac7b5133d1dfe07b877e8f9f03cc57247b581e626a23ccca7901e62b623bfc0fb14691dd607d8ae28ee708e44218e308ea31a9434b87ce825f04bc31c407b80f61a72397c0e71b921bda386c02d1b05037e1be8c808097037c02546fd81f22bca37bca250d921b4463886570f9d1bb607e804c888b00b422246db82be108c1e28e728d83141c6b3467b81f62c02045c08b1be90f7e62d83de8bcb03ec5684535886a1c92099cd310ca605f41698534824f125c099841b024d0c962be837a85e30bc43bf8324897b06442bb8107076e12f424a848b06061d442f284611b3e36fc0008d8a86bb12ec069876d08ea158c3358e04807728e4520803b09761e6201dc02901a612ec1ae803b08e918de6258d468a8f092405143958afa0e52287c577072905ce07c8aae811b05cc287870d00c60e040468327123e336a26fc0fb159505ce38680670a1e151c67183271ace05ca227c433015901ce00f857700e61f2a156c0db04920ab21eac68b191501ce0d2807286c7005c3604025804a347a147c0290f69084676484b70a12034c14741af81f22b9209ec40107c1039e11c83fd0715020627283070d7101361b1813d01ce020421b8211009a0ba40d780270fad06be1748829056a0ae4242800700020bfc0d783190d6e1a040d4856b198a0e7422f84df07a910de1b18081009a1874073413f8aee04fa1e9cee10f3a15042b18448872718946e582ff05690c36051830f187608ba122c3431aa210ec62081bd0489013607383630d7a0132171c3630c1601320fac57d086d04fe30b81f481cf08443fa8211027e020409e836301ce2cd2108c0810c160d8a0dac4e5192904fe04083630cf602041b182e3027a02041b182e9105216dc32c826b0572219c0158637192a0b6c1ba82fb05121a02073c2e90422113a040c8770102013409e8b4510f22a8c24b88808103013409e888b07a61ec2028c39310c9013643b8b3b06c604f40408b44802b00bc3eb87e50cb60df400a8551077200341868ee1009a014415380b301ce04fa040c02f154603cc525801f092e04cc15f87c70aa202042b4413d827a06d41b1867b81f61cbc4144483805609e46cb41b590ee04f61b1813d036a0b8e5a18b3505d200bc1718cd107f1113e174882904d60ae4013867b065506d6241813d036a113c59b467b86d20dac1a6821d0d0106d6241813d036a0d8c30ec2e904d60ae424283190c3a028c35b82050d0106d6241813d06c6202c42c8b29153a0ba4414826b0f4e0ae401581b506560a344fc834d04e610d44518131109d120e09e848306c6202c597448389060d8c4058b36890721641b1867b09061af617489568907202c1c18e6b0906216233dcb13070639ac58a86bd0cae1b1a022c24504fa01841a182a7008a003209ec13d169518ae16f87e519721f1c05180e30a2f13dc6dd42259972322a0bec2d309321dd2071c4b7096202a4017858b04f2038c71140dd81ba0d6209ecb3b027a2d120bcc02f0ded04f61b18225162e216459881790cf605e45a7885916a600bc1bf88010dda1bf409e8b510c7605f428b413d8aea04f20bcc8590c5615cc2f6802f06fe1f9426487d7096e05e4596894f0b8a02a44d986db0ee3082c45f46db95460f6c440462b8ae604f6551813d1101021e043830f045d17161fe82391b6e089c36d85c4844b2d143b8862b162e21640c8894d12a22cc45a78b51044a1c445964771962e2d142ba8859032223a45988b4f0bb62cb2388c5a90aa61d044ab46a38d06028c42f80a88cf700bc5988b4f0dee2cb2094c5ed0aea32e43f281290f6612dc77080a908b6166c10287728c1f02a41dd83ac86c71c441b145f7844e1a8c317436386c62c844138b2286c71c441b18b208a7b313446285f686c72c9c58d8363163a12ec42c847908ea10b4272847b0fe220c44fb83b11d8631641c443638e222c8c5908b27161a216454c853d16361f241b1453d83222c942ed860f163114ce25d80d308ea14f470744858fa20ae2108c57706f60ad415c8f230421073e121867b039d120e59c85db1651033e25d80cf01a5113e25d847908ea10b47078771106238142ac802907ad08961fd82250d8a1b3c62683871d220f842418485089e14cc649460f92ae183c3964835893221fa413c57706f6290c0798a988a2b0f4c28a47b1949603cc5514551823a125c3cc80290f62197425b80391069145624b882719290f4e08e8497192a39d423a84b70a290e4e1db8577062e12541c98d8b07a60e52181c5511a0a0c0c6d8488f86fa38fa210c4950842369a21bc01500521e641dc84370755222e43b8b44897b12f4093486590ca369a444c37d0afa32a2443c34b06560dbc175488587fa350a28bca4b0a2e34ac12189b2910303cc52547098e121bea43cc477104f209c23a487781f62a8a431c00710011fd607d8a9c8c23015c67745db87f608ec415838b1b920f821d6c02d10c60eb2192c3250d161b9a1b9c37f1cd50d8e0798a42868b1e240e28a5883eb18441a285db03ea1fd41b1837290db32e43b94833802e20ca3dcc823056d11463dc8df6842335ec2288617042111461a284508423187416d407d80260844792807d1ba610340598b4690b3) (q (ReplayFast.packedGroup 6 0x11e4047851d09ca0e841f1882b000211e4281821f07b20e0c224842f0ac6116c16c809d0aea34742cb859b0b5a18842078212813b11d423d821f0be21bd42a1809d0ae6173461b859a813b02745ce410180aa025c1cf83a5097612dc1ec821f08923c54217845d08b60404181810282030e0c2ba8d1d0b2e166c2d68621081e084c6a6810105720ad418d882282033acc0e381008207015404b83d9096e112422d839f074a12ec2588383072621044a7859f03ee0bec08182131a9a2e842ed87bf1389040e1c1836b06e20bac37382b5060e0b6c69e8d190495027607389c4812f04e425d84b1043e0f6404b83b71b1635ec2328317108216b204bc139097612dc2588f2507b2087c1c1809d0aea347443f85ad0152177c1dd85970756166c3108305000e000410987c306d60a8415381b90dce11ac04b830707ee1d1c272810304721ea209cc47508f20e9c26c850309f2148204ecf25096212dc25d809d0756001c43c80a9108204e415a82bb029a176c5e5414d843e19042e18b9c8273001c43c80a900020e4c10f8d6718120534175836706d60c6c10982650ace167c38e84691b4604e20a6c21f06ea0dbc17a82650b3e11a46d18cd7027304e42ed8a0f131233744e24139850e26043208032813b12ec25b84b107760e8c054818709f221dc23b847b1bfa039c4e3405587b20274026805502e6098c09c87e5073e10cc01787d705ca0b7c25b880b043e0f641c1810b08923c54217845b1e3211dc23d83db1082225a09cc02f0fae0b9416f880b0fca12dc25883ab1b160eec0548e75096e12c41dd80a9005e087c1c1814d0ae6080c6e5858f0b2a124409c860684c703e4559414d829a2da2101c2030b2617842ea42038ae617342cc8e83039630da0a6c30b09da00bc10f83d90b5a34542c6858903e209bc34282890532397419586a508061b3c7618a0280ab02741ec804d00aa00bc3eb82e505be1f9425b84b11016087c1de8ee108923c54217845d08b63c6423b82630bde228c226805303ee080c41182b7060e1804383814c84c700bc3eb82e505be108400a889904c61732210c02f0fae0b9440581df08ae22620efc1df05120a642e641df8e6e077c207c2a10b990ef63f284b1005e1f5c405809d07b2013402a8e13096e103c2f7842111460ef405484910bfe05342ed882b180e227c353440f881e00bc3eb82e505be1f9425b84b1043e0f6428a83b9077a226405482631cea173228ac02f0fae0b943f284b11016087c1ec818f08af1454450418f831e2262207c61505dd098e74181cb04c60a6439f418f831e1cdc0ef82a11119063e14482991119015601787d705ca0b7c3f284b70962202c10f83d90706042c02a839f08923c54217845b1e3211dc1ed8841031e176460443db8aea34742cd85ad0d063a0c2e6418f805e1f5c17282df0fca12c44058393095a253c2cf81f70d060b2c0c782b7060e34f4125c23b047203b202ac3d9101600bc3eb82e505be1f9425b84b1043e0e0c1d58f25077630240548e7500aa15d468e84910b5a181c2f4840f0b1e04e60f881390b9901561c9805501f22c2a02ace750fae0b9416f821f0616115c1ed84931b76064c125852b0d060cac08f81f1057609bc1a381390b86166402a80ec88af0c2c27686b913e603cc4f3409d9016115c5bf802f0a5e362c04e452f805e1f5c17282df0fca12dc258880b07b20e7c224845b0a5e0b3617282df059914be1c9859f0d061bd4114cab101e6295204ec02f0fae0b9416f87e51d6612dc258880b07563c941d883bb0152061c27c847708f614bc0b7830706221a0c0f8826f04521a9436283890139115e3f284b110161e5445388a908ca115c08e88a09153087c1ec87e5073e12c401787d710160b9416f8eb3096e3c54224842f08ba116c44d88a30c7e04041888207009d040615b87a50336318c080816a91473024451489b85ca00bc44c889b056e17341bc80d70e6d229e3ca802f10161f5c3f284b1043e0f641d5829d181220b41eb88a38f86228658080f31525227e21a8a14905b1f94258802f1b1a119641684f90f790f5e172802f11320f5c22f846511360adc446837901221cda14ec02f0fae0b9416f87e51d6612dc25883bd015213e46dd84770a5e05bc3958311038e000c39f829d0dad226e16f81c70b9a0a8414c81f09133161c2d68d148f2b00bc3eb82e505be1f9475984b70962202c44c83ab1b163c941d883bb030e02a427c887710fe39d423b839308f614bc0b783070622071c34181f104de0d1c14c82290b32173435286c50712226c50c84350f29226e44d8435142d226e606889b01da195453d489b847618ec44f4899805e1f5c17282df0fca3acc25b84b110160f641cf844908b622646e582cd8aea166c34182cd118d2266219845b0b3e07dc3418311118e0aec19f81d102de1a5c2728c6a912f2da44078b828f2b26344e787951815224607c8abe821700bc085488b948234644d741878706346405484f9030e000c44542098c4a372c1048e52830f061c737488b801a35dc3954473815213e4239852f0e5521fe27c8dc690f313e473b872a8217364c6c584b71e2a10bc224845b02160c0a43bc0590aaa062c27c872a887710ec6c648759036219e07c804c8a3f147c43a84b706b11bde07a8a3c88df1d4437b86c508dd183e25b860e90bf) (ReplayFast.packedGroup 6 0x1f943eb84b11c26013c02a82d11a01015603a880b044a01520c7c0f3152d013e03a802f0fae0b7c172818f0412378c3d581f106ee0b84009804f0dad0b8603a8209005e09540c7881b1016027405286f715450a763a08320809f00bc3eb82e50fca12dc25887c70a2e081c02780a8841301d40c7880b10360f64026809d0299063e03a802f0fae0b94405809d06fe08240c780551c660b820efc2a103e1063e1048075101602741ec80150afe1edc45040158fca00bc3eb8eb305be12dc4058113031e005414e8ee1089210bc22d889a831f00bc3f287d71d66202c16f811305ca12dc25881df1dc220b40c741df889210bc22d81de841301d401787d705be0b94405809d00aa082411582e1914209541678df71ade0ce4195422b917a0f44051420980aa0f6403a87e5005e1f5c759880b013a082409a85ad1a2a02c412a88a0826b0c8c032879704560f44794410381ea2902052c0f301f2292a03ac10308d602941f483d9020611ac25d80a50f4e0b8423a865906fe14542d088890b7e15c41ae804d0f8e12346f980a3026a178c03a83f707fa173412c83a08a2b0f6404e810308d6029428a8519086d1456069837f06ba18cc06885711bee161a1f4c133086d040e081809d07b211ac29984bb01a6140c3bb838509b20d741f4805489b311d45f78653091a18a42d9445788f211d41d385270a06381405483b30be1040e04e8abf08ae040a085c10b158905f624c8653096205f2080c101164d05f60be833b05a61812235c09d178d11a619184ab00ca112c373857b05923c9c0a94457813a01542288b9a889b0d94175444b86460d043e986e6871f047464a838f1b19082600c8cde813b0f6404e8129041110de178880714650bc607980f91485082604e8191041203cc56242098af21edc53341918af20dfc10085ed005e17e40f882530ef20af43c485710412253c2cc830905920d1a094c1070ef215e43db803106b901f61bf8029002601f4006409d80aa027440582f1032204a4558419187b212f456f412985e204a440581790e222b4a094c7e5096e202c0c8802f0bda0f64178881b02520e4c3eb8cb9009a0b7c07a8a3f0f8e145c35142f187b203e421b409d80aa06441ec84bd089603e45608aa505e202740b9444b87b210de40d8436885b080442b416180ae0582210c55510f1103e17a8682865b006c1964409843e2142202c29b0c95100e18084048413082431143db84f61ada058c57f01610ef624587ba864332e419043a58aae112a1d1c38300190e862d780ec863f16ac3c543038706323216cc5a11a250b36238831e851715e42a740838812020a137c33f0fa9098e43f808f049712c4307421380ca0afa0eac213000207546c54213876e15dc3c38dbe84070c0c4228d9f06ea18920e8c63b0a79025e1dd83bf08e5015602a83d9012e07445c6820311220132101c32300ca12ac3a9874d04062e6c1bd886505b60cf4145420586821a4c1a98d548407080c1fe83fb138633ec5e1420380ea2f1a0e8c02f0fae0b7c3f28eb310160f645f68113030f01340a6c0f91601044e1c1832300ca12ac3a98ce5045605ac238833f022620bc16d4097829a041c02a809707b2061c3e4810703a20c8c03284ab06821b9c3a683670fa60b6c18b8cac83a31f2455a80f314ad05ce07c8ab4829b015404b83d902e612ec067835d08f21ddc23a84e5000e11ec0e8804d085a05320e8c47508f6139428e83d9070604e4281842f0e3e06745c28b7b1371067619184ab0682045c6b3816a82e7015404b83d902e6061e080804c82e705cc23a84790a3a023c09c84e50a0611ec5d08b7b158a0f6421780f314ce150c4e3417382e60d045c841739d662b145c8832300ca1b9c0b587d30306042e0798a66812f0f64405810b012e05cc02680f9156105ce4058b67005e1f5c17287e5096e17b440580650d2621e42908172812f202c1ec8097009a061c07c89f2830f202c1ec838301f2067477084331e2a3c6423b847b030e2b5457084c9160e0fec6268c590155061e35386c90d7e2b7c6268186833b1f9401787d701f23acc25b85ed10160e0c1d8839f077602a473a819d15aa2b842648435160e31a41fd815d10d106762768adf18d2061e58284c915a5025e04b802f0fae0b9416f87e51d6612dc2f6880b07b2061c77081730892116c3f18693108208242cf81f7040a1a0c0e388c70dea0aec19f81d102d603cc34b8a6910c629c20c3c097005e1f5c3f28eb3096e17b41dd83c30152061c27c822b1016039e0798a74812f00bc3eb87e5096e202c1ec80e702e6025c4f941739dc2112422d82cd0ac9039e68a875315a5025e3f2802f0fae3acc25b85ed07620eec05484f910ee08ac4d28ac9086a1ce202ac055012e039c0b98475092e29840798abe81cf015404b8a0d16ba0f645cd820308ea11ec07389c3157e03e4026847909ca09cc35c8eaf060e03cc0ce871d14c1080e02a809702e712ec5e3410381e6298204bc05507b2025c55280f9009a040c3e48a4c82070f644fe8b55020611d423c813908f613942818433101e0f8c5af86d10cae19ac2178d4708b608dc2e6410389762d8204bc3d900aa025c026810308ea11e4216847b09ca32440a6c3a71be60ec41c486c30d9a03e440c83e2820712ec080c0f9158902762ed8df2812f015404b84330202))) (q (q (ReplayFast.packedGroup 6 0x21c62040df802a00b404740cb873e0bc2044c015005a01841d1843f0b561fcc358812f0e86081427f878f06b2032c044846301be37fa089c3230dce1d341a7811282af0054016837f04fa04ec1a180450dba06f41508b4881730054016837f02760d0c02280b905ca081c18881bc81e3157c00a802d10661b842498dbb0a5615a4001811f1e460ae43c78157065603041b580f0823f1a240de811f058a0bac1b5835301e20302188c05f09f20c440c6c18d02e10cce01687d705be103c05182790e6d0c0e00a802d0fae0b9416f87e5096e12c402b825b0396090478585cc81c7005401687d705ca0b7c3f2887f01c60bee0e387b881c3005401687d705ca1f9402b80dd0482038206ec01500ae00b425884b70b16037405442f1802a00b428f4263802a00b43eb87e504820c841578768848300b413c84050e6d08fe00a802d0fae08fc3f241ab802a00b433b843f0fca0f9c784855f035508fe3d980e310d904be097801484230f0c792851d002a2084019c02d0fae082c763887d0d7600ca101c82b0df104be03185a3025d070600a802d0b8906fe00a802d0fae325c16f82e50eae028a070c8230922149206fc01500c2037c016843f0b563c343bd881509fe070421880e106b1067600c885a80a312f40284191833a0642097c015005a10fc0e081be81bf037c00a4051802a00b402a80d308ca014400a802d00aa034c1db8d831b160ef4287812f0759065600a802d00aa10fc22383ab096e2132093c01f024e06520dfc3f10ef6386c20584ff0c5a1f7425883c0833b21fc00a850b0c3602e41d68cab08ed02e600a802d0171064600a843f099e111c2b584b703561244417414d8b3a1dc2097c41f040504a600a802d04c502e605c808e821b168c26740d3805a10ea05cc4b7096200541da83ac812f0ff43df87ad0ee500ce05c8052802b00540198097021a053406982fb006a04a421b410d812e0434069812f164d025e09780d3029a00cc00a802f012e212412a87b0825f04bc069c14d006600d400a84bb0ef206740698475006213d427f866509b238143b6412f802a053409782fb013905361088032825f0054019802f101621240978255013904a601980690b560054285861b066607043f0823f087a1cac2988431015206fc32e410d80661d8c019833300ce186c2858015096212dc12081db0e5614c4054843908be0eac23b800104de0e8204bc3e70065013e3218c9a806700540198191009e2aec0278015006606442bc87b7012d00ce00a804f006604340948bb6821b013c4058c34820f1e2411583030b5a10b41a24033809e206c42c80f915e1005600a8035009e04340838bb7005e1f9432d86cb01f20134232838f0065043600a8035009e206c026810d176e2aec28c82f0821b00d401788290df900d604183ed07ba11e200ac035002a04340a68b6101a606742858520829b005401a83e7005e20a455880f9162d0436046812f154a03e458641018b4615cc68a4035802a043401a819d02022b1401a819d0fca17b409c84b7015218b46dd810382062a8a01ac19d0a16186c033833307ce11dc23c84b1096e0904395812d03b600d4137857b0726188415a831b05d504060ce814d0201067610884bb01a611d427a8665106238141d3414d805e20a43f285ed01f204e425b80a90c5a36ec440413988720eec770410d802a053409c85ab040a04340804139833a053409c80150a42142c30d806708ee11e406983f708f612c420a8b91179608ec1c54521820212ec06984ff09b210da28ac87b13de19121aec50b00ce1aba0cec14d002a2adc07c8ba101a6142c591414d802a00bc414814d07ce2d2a09cc2110029033e0198af2812f03cc52e403381e62a1200ac04f002a2d64027802f10522dca00ac04f002a28240278515103600545db84bb0eee034c23a80070052140c4c18bb5019e04e404b835d0f5e1124217845d17de06742a18305050e21545c489bf006635e43b740158fca12dc01787d71ace0b9416f84b11052013c28a837f15e600540798521150900560178829009e206c3eb82df0fca044c07980151509148637a8d190dc2103c051887d01521cdc14f868907761f0c2e04515809a013c28a804d01f22aea28ac04f0fca03e436543e78666186c28587e51a2a11dc25b83e7025a3b821d3c3bb0c59043625d80d3103e11d427f87f3074e381408644738ece1662097c5090b4e00bc3bb812f1d9109563db82fb005e02c412a446b8abe193c72c445b81620f3a0cccde30f6e0b3c28b857f0d160ad42a9819908b60d940f984c7199e3864175401582fa005444c43b3910e0ad479182db06d20caa1b7c4790ca211d20cac5170db2125c64a84750ad20654258881306de326a083c5330976369c083877701a611d40038503091611cc1d988310c921ebc1b4862888b70b3c00e873505690ce66ed82d10b060adc1a58a2305d504a63bc803102520ce222bc5a504090bee3db82cf1bee00742b582b506960bac1b782fb0e62078422d801d059e081422b407580ea2b7a22dc32b0f8a0d9222bc24d17d50fa627286b88743079c61481e8867312ec06985330a06136423a835d08ae122c3d7862906d23b3a170c74d05b509660738ad28413013404ec0f9020501d60798a7c807f096401f40558aba155c25887da809f027403a802f1016) (ReplayFast.packedGroup 6 0x34e52880f3155502fe01783b71af6360c6c5879d0a82075470540858aee034c1db870d03b213543ce406d805e05a42d582350f26060413a8379017e339c18a86aa808f00bc41488e7088e10fc0318ee10fae134c0de84c10482070c29c84c307dd0116017882900be0dfc66d8447087e3b8402284d3008e130428281b300da02140b641038ab206da078c02f05de0aa4785406f85ba0864257806e81cf0c8c1a084ab18461c742818d6681af09f41a084ab16920b9406b834281c7106c22040e1803634a206fc007105103760ae815b0d710366015882880ef019c03b40cf8702168c65740cb859a13142a2816c810f312c3668086814f10447408219014e05ec31686ff072a0f242b084748187007c2e58335078a18b464a40c18b020dea057c2b5015e121205cc31b0561027602e809c81670c8c67d40af8576184c2f940ad81f62ac2052ca5301e62ab204ec41300360cb413f870a8133000c003842480e30334038824303ee16e46c885d71c05025e2d48292811f00544e6817913b1022600a8a7902f22a22043cec3086a09cc0578780809719b405640498092012a027c3fd009d01f61fe8239069101d607d8aba80ab0dfc2df40518472089a024c51d0c9a18340a6404580be00541d780c303662e02019c03306fe19e401483431aa2011402481bd1c89013e3df8d4303ee1a943ec873680670f0c10580d90a3a0f0c0198f248097005445d403b81ee298a01cc4030e2d00d607c8abc804b37944394015802a00b43bb804b004a00d40288039002a00b403083a30042026201cc025006a014401c8021002a1bbc01d8096807300ec0128035019e0054012803900ea12c40698464807301540128035009a005401681b1009600ec3f2865b10ca034c25b87bd077a00e4389822909ca0464027807d15a629045858b090616195203ec0e7031e20ac09e4075802a11d43ef848b08c9015601d8025002a00b432d886501a6159c23287bd02320eca027c02d1a6e0e54001839f0fb9012e01d8015005a00940d8803507360ee4247848b0eb6088c1e383bd075100ee00a802d004a06c401a837b057e154408e8c950afa017c0938608804b0054016837f0096015404784b70496157c02780610992009401d8075189e09142bc833908d2083203ac04b002a00b4047824b009e03040ca804d004a027201dc015009e0184025819500fa2084108844b009a1bf4025819500fa013c00a882104220184225804d06fe1324012802d00ea03e4558803b135e04a4582402586fe012c02784c9002a0184016808f0496157c25b80551a5604cc2498dbb0dc200941c9852b0fba021c08f839f056a0ae40ec82c5063215ac13b835f0e95013e0258089002a00b4047804f0496157c02a85791a2a0bac0854089809e042c00a802d00960654047804f04961f5c172833306220822027c04b002a00b4047824b00aa145c04480f10fae0b940278193066502260258015005a065406e883306fe3c941088025002202cc20681f71722271c5b08bb70f7e2e82025c089014a012c06f8099048a042a04cc09901bd02260528015005a012c03083a301be004c05c81130112005401680610746004c02680f901ea00ea052c015009600b4030837f1906037c012809982ae2f1a04bc0a50205012e04c80dd00960054016837f189e025c07180e10332032c09740e181c6038404c80dd002a00b41bf8c4f0096025c08587890fca1f5c33f82e105ca3c2c25884b7014611ac1648e8301523c2415b8e750b9a10cc1838259019e1c4c1fe8b01193e08f40c740e38132037400a82070215038604c807501bb0054016837f189e1edc12a87210291012e00a802d06fe026462780970026116c37788e7009605245d089c7179a2c9c5db8bcf05e2299a04cc0dd013206ac5e34099980a03840858bed013208a4389872f019d02663f284b70962005401687d705ca0b7c06e809700ae038c44c825b0606072c1eb83ad031602643fe85cc81c7206c13140e1978e061c07087e50962005401687d701ba025c37083d70759038600a802d0c561f5a06ec1bf178d025e00a802d02fa070404b806101be0e8c07081570046085c08980dd0abe124441785250ad61aa416388230bce09dc15640e18322038419c4097832205f404b810b01c30b4415b8ddb069608fc083409782fa042c0c8817d002a00b407180e1009a08a403a80f915a62bcc4d780971481038607180e0838306440be8015005a0dfc410886b0382037c05c8113009a18d45d08bb716c2299c4e38bcf07fa214c364866318ae21bc5e541c190d600544108191037e2e445d08bb716c207044e34149802a00b41bf8c4f02920952106c20d0fb9091625b801506fe1e140168c4f04fa04ec17082451792353a178c4ed090e2dea065c01500c610fc47380cb0fdd08361cf839303b106663b184b70962005421f81911096142c3278476825f005423c847506de13d41cb864f025e10c20a4c01d0331012e00a80130dde00b41bf8c4f0332378c3c2808f096205243b4831d089a0ad416180a3041a012a175c5790f1208046ee867f057a18942cc828101460b2418442e1805a1e243eb867f038e0b943d142079bc61e2465c867f014504a662b866910c1030600a8323095604a4370831105c1021e00a802d00c20e8c13e813b06862f2406082e5081e)) (q (ReplayFast.packedGroup 6 0x1b60368c1f17b20ba408a408985fe02fa036c02f10522f9c036883680ff001c04688370c1601fa003c08905d20ae418382b5057620a40178007024e121417f80bf01f62b2c09cc4f115d2033c57340bf846a16ac05f4127905200bc0c040898a9a03ec576804501f6049c07e8273005e0e04551806701ee290403b8d1912fe26bc0448239019a101c6a38b050d3e168c642844f0459049e07e8aa300da2b4a08ac069046a16ac24282b505720bfc05fc3db03521a02057c2bb060e13c2047c6b310cd01be35986ec808b01142d88045015e182c047806f017d023e022808e815f284c07d89ea811f182c516408b8a7e06e203fc0f916690116022808b027202bc08a812718422fdc6078bd906fa01fc2bb808504e6395c0268c1f05d220a42b885b7027e001c2d682bb011e021c4e886950911049e0458045022a02bc0c282e9024e061e15c83070eea139c07d86b91595045604580af051a01140c38c0f010a307c1748ae503420d04026811509d2067a0c3c0af0116055c083c2e906821bb2057c1390116011408382e9019e061c0c58c2117ee2f6460d813f04e6307405788108317022c09c8107008a049c0c38d99019e0ba409f82b9060e03ec5658aeb15d21e04057c63b0d3a1b7c05741878b5635ec0c341858116055a09cc08b02f9041e0458157183d022e01788290272022c05f810717fd05362d2802f064601941288d5504660cdc13d837901460b7c6734139811601bc3058bff020e01be09c802f0aee02646c583b70c1601bc3ce83a503b1022e3058c3f0c1619ea022c14d008a022c0c38373030a062c56c8bfd01f209cc17188270b85062e01780fb15ba2b7c174835a830b07b40b4c60b0e21022e6bd88890b5206140c5808b15ca306c13980f902d2170a045c0fb01fa022c576418b89be2f620c2c60b017d01160a6804517f603ec56d4045808a05f66af8c1881171acc0264045830a087c444860b005e19ec57d80f905c61c1465682bb02fa022c02241858c161c445f0860b0e22132a0a6c5a7011a05346bd8dcd0b4e35ec305818517fd05360a6808d0c1619ec6e241879b322fda0c2c08d0fd10536046814d0303023407e87f4810f19bc0434077870201da0bec7ff08122f8a0bdc4070d6905de2b5837a82b71394395413b88f615a2070c37d01c101c61fe88031dce01c2094c4990ad1043e02e8646814b05b43a4872a80f3090c2038078812f019c457408f803601640af84230db60f2469b81831849022e31b8694811308e435a8d46810b10d450d405f8d321b1a019c08b0e660132011c03302b6008c02f860b06e630fa011c02b10520214019815b07fe025c1bf802b004602940878be3185a2ff4027808f00ae33bc57b80f30111043e0118085014a00cc0ad8097021e2f4c56681291066187a094c09707fe2f7c01587ff1392221434b81d305762f842418320821f029401180850066056c1ff8c2f02f22ffa052c0230066056c052813b0f8e0b941998b748047008c0ad8033012e1794011815b015a0214019810f02f620cc624802b0fae120c094832110da15ac15d82f90e2a253c3b2817703b105ee0ad817b015a00ac0428023021e013c4f2410f81f62b72011c0ad02b602140bd803307fe025c015817d19721f5c16f80230092325c41080f1064221b4051842b05761f1c254848103d60fec46188470d21008e0ad8033012e05f4011805717da056c019802b0fae0b7c65c83ff090604a4199832110da15ac19f82f9129e07641df810f0dd9008e0ad8033012e05f45f6815b006600ac3eb8cb9015a021404b83ff06fe120c0948333064221b42b587c705760be40118481129e1d940ec8cdb03ee0ec402688b90f4105f60ad80ad010a05ec0bc810682f705ec019815b07fe012461a417b8066056c1ff8c35090600cc0ad8085005632e43eb812910da0c8419982df0ad60be43e3833f129e07641df817b00ae1e0c087c10f0fe202a20bdc37f0046336c3c1408582b6182c0ad817b010a30fa0bdc15b0c16056c042867a821f13f4087818c810b00ac042416985761c14026415d90522bea0a6c1af166904a6015882909060a743eb410395ee03cc54440d7800a0bb423d884e80a308843914047830a05c2022c1d30472275a019c02b0252011402f81031066011c0a6805100c200cc6a880d706850146026882917ce20a4622812f13b613b4185863100a1053602f802b10522de2023c0470205035e3e980d68207017c0158829183d017e02286ed00be011e022804681af018413e802b0e96156c62081031aad017e022802b01fa20a459d4045825200ac06b88290292056c0a6805f16f22f9c022802b105230bc02789da80bf0534094802b1052017c15f8bfe829b00ac41481290292056c06b8045029a05740b480fb15a505a607d8af3009e26ba0aec02b105202b20a6c02b00be0afc0a6415b805620a460f802b1052055e07d8aec829b20a4083414980be00ac00b818302a61f5c37a82df014609e40ef8268827b035c030827d005635441a186f305ca10141864129805604a44148a8d025200ac41487ea825f20a4617412981ee03ec0158829148101160228046824f03ec577411f81f22cea08ec11f01f60472089c1130359047e51c80f715c904760798a7e823303cc546411385ca0b7c17d410b88e6166a083c0fb15bd) (ReplayFast.packedGroup 6 0x60c02c8095007e0cba034cce3064e3684360871c809f065c648404b80960f8a024c01516ae001e02780490c16001c55580fb00e1013e0278007002a034c3e48b6e809f013c024804f000e00545b8404f80da001c0278a01000e00544ff404f80da001c0278aad002a2aaa027c2e900da001c0388015057201a425c804f16ca255c198404f85d2001c036807105720c1c2db8591002a03e458886b3009e02241f48b6a80e3182c5b6406d800e01b407d860b155501b600380ac8093001c0568b78800f001c03e82e9057220a400085b70b221a341358049002a01a4036881b0fa20bfc038808908e2058c2b482db0c2e2872036c00700fa0ba415c85b70d1a09ac024801501021f4417f80770d0201fc10f832b06d608744f6806d019e219a036c2e900da133203fc07d05d2001c15c80810fa216dc034826b05fe01dc34084590092005403f814314210206003807d0b6e1644024801503ba01fe02680f913d901f60248007002a288203bc34d07b60caa038c2ff062e0b6c3e48c5280d30ba43d3404f8b6e16440ee80150a1610842ee80890e56325404e819a8093001c03b807d017e013c0538071070a01241ec843504e6395c026808100d101f603b804f00e201241ec800701f201341c2807d0b6e0ba42c882b901a2022203ec435002a0e0c5ee85db00fa30ac4ea863f00b2021c36180f31506005c0c18569025211ec24683df07120e4c61383f7076215cc19785970b7a15c203bc04f00ee001c00a8aed0c3a2b9a03bc07100920f640038867002a0d0410284ab05d2169415d8c2b00be03cc4ea80e71505013e003804907b2206c026807701f202fc11282e905720c1c06e804e80e30124003807100fe023c04280bf00d216dc135882905d2121418b82b905fe0c1c16d81b50d71029e00a8aee811f005456b4085802a029c576407f80920f640038071010a03e4026808f00fe00545fc80818b6e0ba42c882b90102022203fc00700fe02bc00a87c9184d02be00a80ae811f00545ee8bd10b6e09ac41482e9090a0c5c17f808f05b5021600a8085068208141748bf902ee02be0798a82814f16dc41482e9090a187418b8c530f4d023e00a87c917b502161ec886680e3001c00a804900e201dc05f80690b6e2b5c15d888904e6170c57440778d7a0892038c3d910e9013e21a885c8093001c00a80770092013c5718385002a01c4285806701122bb2038c06f017e005403485b715de2a7415d830b027101a600a8aec809f012403b8385000e00540278c150b6e09ac41482e90d1a121415d859100020ae430982ff060e304430e861717ae01c416d80f90f02013434e80890dbe058c09d85f4809f012403b8385000e0054034804f0a160d7403384770b4611ec0448bdd19a630ac1f7823b0109022623c847709a210842db82e9090a17742fd872b095a060c137404f802a01a4027811f0b6e09ac174848505760ae417f8307065613c41b5834d01f21a0410a80cf167101a600a831f0e8601a428580f9167616dc17480890909012603b8007009202bc0ee80df002a142473d875d0b4e1d54764847b1dc6269c565883d047202161fb838a80ef001c00a8077011e2b8c56b800700de02fc00a8aef15da02142db868d153a0aec2c880a7061613c457440bf802a2b2a047c077000e0f542db80af0b22077203bc007002a012403b8bf5182a01fe2db826b10520ba4242831705fe0b6c24b87c906f615bc23a4077800e01bc03b808501f201fa042c50b00ce11dc04285b704d60ba424285dd05fe17ec395811705b50216285847700ce00545fc8cd30e9e0fba03fc015165e2cec2db82e90d1a0aec2c882b9014e0c1c2788b3880ef00545e88bdd0b6e09ac41482e9090a0c5c17f82db01862f6a037c74301a20c7a027c01501f22ca2024c81b07aa16dc2c881dd10cd001e003804914360124003807e808b039425a40078092001c0378045183e2b9460782e9010a0a3407c8b3506821a3424282b917b20c1418382730ce2049409887e6808b00bc414804915f600bc0248007008a01dc41480bf005e0dfc5f380f9009e01344ed8d19023101de0228007009202fc0178829005e10d407c804d029a310c1fd8c6707620f4c722406f8092001c0378c1f011e2b92037c04900ee01140248107000e00bc05f8179009e03e402686b30e0a32e44ed8f2f086a01bc62181cb01ad01be017837f1a321c1403782da820f05a4017882917cd02fe017812e80df01640c481a119c1012602480fb13da00bc414854d0093001c024821f00de03ec05f82e9105200bc0c38aee817f03ec5768045000e02fc02480fb06fe00bc02780fd01ee222c026406f800e01bc02280bf009203ec57680fb02f22c141b98b00817f001c07d80af815e2b8a038cc390c16304a024c0710d1a03ec57680fb0d1a0124580407180e203ec565802f10522b4a038c00701f601c40838aec80e30114003837f005e20a405f897f15e603f402680f70ea605345208b051a5601c44d740bf805e20a458040af805e20a4579406d857202bc15a400780da001c50d806d000e01fe0178829144d01b6036800715ca001c03bc02f02b901b6003804500fe01b403b8c1f05d216dc15c82bb060e13c460d80cf183101de017882901f22d1403b8c43020230fa03bc273047620440798a8d00ee0d8c4c9817b13b5)))) (q (q (ReplayFast.packedGroup 6 0x2a43f881b3029205b418d853b0146036c1348299018d056e16982cb058a060c02c84a302a6158c0518427032d00fe03f82d3002e056c2518cad007e057204dc09b032e09920aec0d70092018c1ec8139057601a40a4830702ba2e2c2788bba82bb0574278815e82b7018c03f818300b2005c2b1849b1ce60fdc025807f0aae11ec0c1805902b631720d8c1110306005c15787030e3a14a429f84271ace158c0d7c00f1cd9065e0c18059002e0254151832e829f0ad43e282f70cea137415b80d700b2326c0a5800f02ca050c022881d1acd05260c18059002e1c0c38e853f0a221574293852900fe025401e8e6c8273060c2a5832302621c7429f85110a4e14a433a832f0596092409c40e7801a01241fb8237029e0f82065c0590306054c1c18d19032e039a031c0d70292001a02ec48d0306016400a850b00ba11e403180ca835b00545c341ab802a05d20d4c6f10c761bec37185ba834b180c003400d80b212d401e800c833b03ec00d419b86162c720cbc6f509560c8c162854710bd06160c28c9a82e322143a8413595862eb400a817081bf00842c28065064604d406f813882e303ec5de407580ea2ecc00a8ba4801f052c2fe400d801e052c006416b8dca2ee2045c171011605aa005c00b13f5063e1bf838103220a1c0cb80fb031d065e21a8ba4832b0a1c1bf8381051a06441be8b970c8214d20c9c37f175d063e1c1837f07020a342e8872482970e0c0a5837f174e03ec404414b8ada0f3c01140278592052c15c40138f12004c01381ff01620b3c16486d5052e1e241bb81f081631e240c782b51ade02c417281c8811320ec6b8808881e3197c0178f090892155c233883a812303c40038091032a047600088291bb610b4172834481e3001c0ce8091800e04bc2f78193023a06a407880070afe0f3c0cd81a5032e06ac04881890ce60aca0d5c57f0e6e035472981e503ce0d9427541a9800e05062fc82e9028106960038193023a15fc1e780f10336069439b81d70b99069600383e50b9a095c0eb828905ca394a048c0910b99066e01781a5085e15042ab883a832f15fc1278d1083270474003802f0fee00542794141805e001c2bf8201028217e46ee82f906a6065a08eca210326001c0cd83130239064e00381931441032610080c882f300742bf82d5038a05e40f241a5907e3b820cfc1830cea1f1426e84a30aaa13ec395419d806206520c8c19108a904161698104832708040c9419b802a28720cccddb057a0ba442b4197851217842cc4195943e005428d4141840222f412785a502820a5414881e28297052c1a887ab0d01064e0a5868083230054503418f83fe22720c6cab901f62e9a0c5cab9018703e458e40b981860b9405c41898afe079c0f4825d0f55012e0258b98830f11ec002847e82f315fc0bc418585fa0c040f34181827a05ee45e83d10f121d1201cc039164905de0bb8bc0828b2eac12189bc807303f45dd401180220dd40a2803882f31eac0e282d682ef03ec563417582be2e2a09ec13d000d05a607d880481eb03d458e415f81f62ad2071c07314bd026601a8b2080e703cc55e404b81f62ada00dc015157a1d7c04c8577076e25f40398ab502d227a400d8abb029a268c13980cd01ee28cc721836107ee220c560401b87b21d7c0b489e900e62ad44be83b7002a2af421a827300362b1c273804b019a35ec4d1815f0b59006e0398ab502d227a413984350ebe25f41db8577002a0dcc560873d1346006c0718cc5073221141fb852d09b6148c552803108a2129a0b4c099002a05a455e40738132005455e807302d300b40b4407380e62aec4f483b70aee026400a8abd101203f454c80f702d2152c5198001158e128466284e7158611ec76186c90dbe13242558ac105763bd2039c015157a16ac039880482d303dc15f8a3282c70fcc78383f082c32eec0aec0fb1581053600d84131b7d045e2b4848d08f61cb406581d117de0aec26340a5822e28e407a8a9c80bb01740c1850b0149050e0228183002e0cbc04a80e50285011602282c5028a1f12022c6f50306054c05181cb0089050e132868f196d02f63c1814280c72fbc1c1861100c6142c08a86f5030611e438185dd014605b425980db017602f40ed8160815f006405741438f3e03cc41c413f89ce203209dc3231de504e619183410e9a1fea098c32300ca05c2097c3811e1d04a60798af8824f03dc07d8a3c824b1fe457a4119804216141d0833f0231047e666851082333bac777839c822f03e43cd411585ce041e18d82b881df00840ba40ed81de129206ec01d059e03743cb82b7056a0c3c5f582f70185037e12381e5053608ba06ec19d049a016c350856b0af2078473c8231056a0bd440b821a8187030c5f540d7859e0ad415b834b003a060c37a87c50e62205c26340d3860e37da068c4e716f501ee203807a81872294263407b847a01ec3ac40bf87f60ff407640af83920792056c01f09361a1a053c05708361ba204ec1c5041d023e07e8b2280c3018440040838742131a027c01f0f96127c04181a5009d00fe1be803e804b0e140124089802a1e72043c0151dc502162d085c681031e24115407f802e1ab203ec015155101de5ad80238046001a038c47d18bd01260248071000e2d6a038c0071af901b600b805903061f1445782f7098d00fe68c815f0846) (q (ReplayFast.packedGroup 6 0x15dc02740938006099a002c369000902160428d8e81171e9419d81bb0266008a042c09f009101fe03f8d7d00c2007407b804280ff012407e80fb01ee28cc3cb8a9880db327426b8e4480c715242a28ed480bb008c5524059972a012e00a804a80130e0c00440559b6a002c0c5405386f636d2028c077002a2d5a022c02b000d00267358ba8800b0d9c1aa826c8007222400184ef064e37dc0118005172a0dcc5cd4005800a000c27783271bee008c04680750012002c3828ce30a9602fc2d0863900a2171c1ab82a50211001600184ef064e37dc011800b1ac204d42d080048013000c27783271bee008c6b0800b0b420fdc09a80058046152c04680750e0a0aec193800509ca18e2002c02307c21b246388005001212244e080a113750026011807701422d52002cb8b01422e12001c5a10a1a000c2bf8573004605aa001c5a10a1a1c1467182f30a960234001804506ae0024028833d02120a9416d808501da0012028c5cf0b921184760400999c60d5c2d08d15064e1c1467182f30396168428680030046152c046818700120a143dc84a90ae205d439380510e51002617985a106e20b6c17682d9083a0a7c1558dfb1c6e00244048c6d031d000e0298de30b421c1467182f3011a0c9c02c811500aa028c0e280450a0e3c9c00181c514c9000e154829f0556178c0f2844300060004062808a80b316846f1870519c60bcc02c8cb9038a1eac6f081e480a7014c06a8de319c607cc65c8059832616fa029c0191bc61c1467182f3022a1acc02a809d175101162d083270c71010e00a8a5f01f628ca01fc03f062e00540218829184d010e0218041802a03cc55c403f892a11d42c0803f09aa17fa01fc041092a00fc23b404381de0c5c06080151502296c003848302260292020c5810c2e31ca01fc0150a6e11d201ecb9900ea002c2a58797064627045e080770f4a0ff409a8ba706fe005c5dc82b709920aec0348bba802f08dc121813b0b4a2eea007cabd01f21d84590400d859e061408d400b80c6002c03a800d0a16017423b400d83060034191813102721c7429f815506c602ec31e400d8016018c03a8059001a060c00b85a31c3610641b18095021e02dc22e828f02c5003600686f5001d0036005806300ea0234020806301ae060c02c800d0e3a20940b683070636141401f80490086067c09a82bb058a028c0cb83f7007a058411d8b8b17262e1431787090de1010e1b1818300b2005c1698675008a12740ed8094807f01640c1816d09f6023400b88fd00861f14263803f05ee0cea021c71d063601640c1816d104a005c16280a3032e09a406d85010256031a01fc6750fda1f12006c3630306016400b800d0cea1f1426e803f033e128c05a8417012900fe3d28167007d00361b182c505960b4c006807f008612d419780b5082e128c2ab8d6700a6041c051405386c6010c25a80b5001a01fc169832f082e014c2514043801a01fc23d806305a604d416582bb011a035c11b8265007e065c15082a509f614fc1fb84a3025a136c2cf80a716b9003616980d705960b141b183810306016400b8043001a099401f836b032e0a841528e8f07d6022c47e83050b3e161c2b8400d8306016400b84b5001a02d434d8c9b00a70dac3c640458cea1f1415a84dd097d0106272803f8e060c6c02c818302da368401f81b30c9100fe02c8183034205b201ecceb17162e4c5c781a91709003e005806301ae060c02c80750826026a005c00b001e1f140c18059056a1bd40a982f70145002e00786750f8a13741ec80630306016400b800b19be032c24b82b7056a053c18384bf02da139404981ac80170f6409c800f0cea065c29683f706ea0dac23d870500c6060c02c8017007a0afc677814f001613942888559084e072c1348c5d032900f600782b7060e0ad41ec8139032e0dd433a87c509ba018c0c18059002e12fc380804100860a940ba809309ca05b403183d90272003c15a806d0cea053c1c8859b1751003e0c18059058a0b2c0a980a3032e0dac007803f07b2060c02c8017007a155c27084e300a606e4419826905420a942cf804480a7155c2ae8ce103f101160318ba8807b00fc0888183002e06bc03182c505a600fc088800f07b200f438182af00a601640c1816d0e06005c736872b02960594022881c80a7060c02c8017195a010c7368cbd115e05fc5e3403d87b2003c09c803f00c6060c02c801709ca014c29f871d060e02a465680e5115e00f40498b8681cb00fc0888183002e39b2054c3d9007e003c02985590a5204440c18059002e109c0228e6c80a714a4054851104b6106c0d88ce2801f00fc08882cb058a0aec06b818300b2005c23b815309ca028c2b48197001e039a01fc2cb058a060c02c807f007e12340a980a3032e014c12d84530a0605b2029c2cb058a01640c1803f02a6028c0cb83f7002e01fc249849709de005423d806305a604d415d83d901ae109c074845f0e0208dc1508053014e2d8c5aa811716bd029e3488b9d174601a631d867c807f01fc16582c507b2035c0c18059002e04e4053803f0296003c6a6806902920c6c0a180450146056c072838d0e020a8402940a782720b2c16280d703060164296832f032e054c0e58264807f01fc16582c507b2060c02c8017007e029c421815a814f0b2c162818300b2005c656849b014e) (ReplayFast.packedGroup 6 0x2e7c1454009800600040ba40078006001c0048023059e311c0be40078012001c006c00300460b3c0584007800e0024005c003005e008c00e878901160b3c00b40098002002c0d580088017003400d80750016004400783fd005211bc02440298022002c00d8075001e002401681711af9006e008800f0012006c0248833112a04344da83b116be007e1388407047a174c369401b80360036006800a8037002400587510d8a006c00f80970e35007e0048011130e04044c58989020a101c63c81348037004400482390ea2199c362801b080e002c07d8ac102022afa00dc3871ac60ec444a81908017000c008800f001203fc03b800b1642027400d8075012e02344c2809b177e2ee406781050ea22eec09a86670d8a101c31d8079070e00dc0e7401b8006003c03b80ff00162c8404e8239002200241fe801b032205c43a880290cce358c4c2401b800603fc0058b21013a003c03b8011001200b40b8400f800603fc00d800f001a006e00d8075059e007400883cd1bee04bc5e1830700f5006e00e82cf003615fc2f5401b8006004400e82cf00361c146fb830700f600e200dc003003a00c409a82cf0022026c09f8095177500460038058801b03fc006400f813a0262006c0fb001e1c6a004c0030319001e0018009001a001c3af818c800f0044004800d000e2f1c5d489c3077207d40148bc3075610cc00f80750406006a00fc0290f220db2008c009001a11445ab875f16b9003600183cb004500260018009004603240068c27000600241898022801b000c004801f0002001c0118585005e02b4001802300220b3c028800c803700041c2803a8013006c004819d1b12002200dc6e50013000c5dc80030036002422880768037000c5df40098006001c4e08001001208e400f8ba7088a36fc027819107ee0d2403a400b800600d2003c00300161144003801b164600d422880070016023c00dc451000e002c00d804d029a2c7200dc00308a2001c07e8ba701f2006a01dc00301fe0054005803b003e012c004802306261614029404b88a2012a029c2cf17222f743c483cf005e131c008805182f20e82025c003009500ee0f5803a808b00ec0f58003007600540228a5700460144539870f00a629dc27380d100e22674538801904be21c453740538d6629d2028c0030332008a022c003008a012e011815e808b002c1678705003a00c40af831317e6272c09f8bf08077000c5368b8b008a008a00ac03b002901161898be68077000c30c803b0a2500f608e80308077000c0118313059e311c33d401582e62c62004cb8b000700ec0048015000500ee001802700060b94645401585720ad40d282c303dd000e0008015170e00545d78009002a2ae40018135106a36ca001c01515720024037800316ae0f346d94003800600545d589bd047a011401e803b013e01d41c5847b08ee39ec272850b1762066c2fb4045802a15dc0294009802a00240138c26801300545d440079c42001a001c009004e000c28a4041838a1eac0f2402790520ba42db802700890026000801508da2e1c00480510082296c192803d157201bc4de872f00ea168c1ae80c2801300542bf87b71b69000e44485a10706385c00180150011000e00380d9008a001c2d087d7000609e414e40038b4201143eb8cb90006001c3e081f1053a101415082a9054e015c02581b7010e031c27b84290b99012e2298ecb018d011e3d580ae808709e414080a2807f00ac627403d802a2e5201dc72f0bb62712019c291034d004617287d680030044000808105ca0c6415c402581e2158c00a8088802f01b40904011827a0002007ca330016268a000c00101f600fc007804b00362afa007c00101fa0044007804d000203ec00b84571581005e01f8011002e02140078075005a0644014800107f603dc07e8043009a002c01283e10d92198c07d89a3100625f200bc00f0022005c02680fd0001009603280010022003c03a84e509ce026c0ac8329008e024a00bc03f0066003c03a854b0646026c00b804b007a0ff401280b30ed500960078075007e005c02583230a96026c01e83fb00020094005803a807b003c03a800109ce00fc07b80a1026a1e940214017842605a4000c033001e01d401e8017000203844e08401111e2eea000c01707ee00f401f8033000236fc5dc4017801e01d4008803f006601dc02d802900fa2af44c280f9164202ac01986c90cc6015404e80171ac5016e019803d006a2c8410980e2807b00cc01e805514bd00f6019800f007a0262008c03f0066073402f807f14be037400e806106fe352c014805b00ca0b3c00882b50efa0adc1e8866080bf03dc02ac03300e500fe0c68033802a00cc02a89bc806701ac02f80150066161401084510bd6296c16480df01e900ce007807500d6017c00a846d00a202945d58145080200cc52d837b192a189c3a984e510260f840a88c6e8067003c03a8015014a2eac200806b08da01440a2805f007e04d4160871900d21a5c04d866718aa00ca052c88f00bd01a6121806880bf00546da800f00ea00545ca846d00de26f455c80f9163a1e5c10284ab00a2169415d805f175501be00a8054801f01bc0528181001d029623680a502f6008a052c74306461c6a04fc9bd080e2eaa04ec9c10016297a04dc177002a2ec204ac0d300f501b60368c9a809f))) (q (q (ReplayFast.packedGroup 4 0x504543400f8006001c009802b0012003c04880cd00d600bc00f85ef090e12a40168003005e009c0a380890ac603ac39d813715e9007e001802b007a04a2007c0031322263c017802c8013001c2d780090762003c01a40098056001c0048003005e0dfc00d86eb0f69002600f8008803300bc00c82531092009c012402b81ee03ec003802714810076014800b003a1e24008867f07f1007600e878900560b9416480430f5607c201ac003024e049200ec0030f12001c33f82b7038e02f2006c17906ce15fc16a801d001a0b3c0d180388063001c09180030f3100563c4818905920052016c03d004e1e242bf82011bba224c08582e5068e071416481e2802b15fc020400b800601dc07d805c80130004008800b001200bc01b8c3d0029002e01d8031001200d41c2845b001600b201dc009005e0dfc01886eb002900de01d877f006d00ee00e803180620fd401b402d806e00d41c280f7005900d6001803503d6012c3bf403981720622019c5b503fa07ec01780210ce600cc3e68282800b00bc0318005037100de0018035806a001c30f403580062b32018c003039a008c014402d808a29aa014c00702d2000c071401b800602f200bc78904c20b240234011800600443e780030022001c53f40119b12009c0ab400f8006008c10087371dc2) (ReplayFast.packedGroup 2 0x7f41728017002a002405180050232378c00d80030046008465385850066019c0b7811f0a7214ec76a40098006000401182d5059e0b9400680170105001e008800b005200c400e80090056004c003801900061ed2004c003001200ac00381030006001c015800f003e00f4545401f8006003c003802b0bde)) (q (ReplayFast.packedGroup 1 0x11440714001800600040118585002200cc15c40018006008c1be8001007e008467b858508b6002400d40018002000c01180210b0a00441e785b503f6) (ReplayFast.packedGroup 0 0x520004001802280030734003800b08a200040b480030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24457 : (runProg 6 (evenMask 217) (s24457,get4 s24457 0) p24457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h75 h89 h119 h121 h126 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u55 (R u51 (R u49 Z2576 49) 51) 55)
  have u59 := (R u55 (R u51 (R u49 Z2586 49) 51) 55)
  have u35 := (R u55 (R u51 (R u49 Z2587 49) 51) 55)
  have u19 := (R u55 (R u51 (R u49 Z2588 49) 51) 55)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s24457 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5063,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1019,Z7088,Z1019,Z1019⟩,⟨Z1934,(R Z7754 u52 52),Z1934,Z1934⟩,(R (R Z2994 u121 121) u126 126)⟩,⟨⟨Z282,Z5330,Z282,Z282⟩,⟨Z1191,(R (R Z7259 u35 35) u52 52),Z1191,Z1191⟩,Z2146,Z3452⟩,⟨⟨(R u9 Z460 9),Z6142,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1456 96),(R (R (R Z7386 u52 52) u59 59) u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2333,Z3860⟩,⟨⟨Z695,(R Z6808 u19 19),Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7558,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2556 113),Z4821⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5107,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,(R (R Z7143 u35 35) u59 59),Z1044,Z1044⟩,⟨Z1968,(R Z7781 u35 35),Z1968,Z1968⟩,Z3093⟩,⟨⟨Z308,Z5494,Z308,Z308⟩,⟨(R u96 Z1238 96),(R Z7300 u75 75),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2182,Z3521⟩,⟨⟨(R Z509 u73 73),(R Z6234 u75 75),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1508,(R Z7416 u19 19),Z1508,Z1508⟩,(R u48 Z2361 48),Z4236⟩,⟨⟨Z736,(R Z6915 u59 59),Z736,Z736⟩,⟨Z1798,(R (R Z7595 u19 19) u59 59),Z1798,Z1798⟩,(R u113 Z2712 113),Z4871⟩⟩,⟨⟨⟨Z175,Z5211,Z175,Z175⟩,⟨Z1112,(R (R Z7186 u59 59) u75 75),Z1112,Z1112⟩,⟨Z2021,Z7824,Z2021,Z2021⟩,(R u127 Z3250 127)⟩,⟨⟨Z347,(R Z5745 u126 126),Z347,Z347⟩,⟨Z1327,(R (R Z7327 u19 19) u75 75),Z1327,Z1327⟩,(R Z2238 u75 75),Z3633⟩,⟨⟨Z590,Z6310,Z590,Z590⟩,⟨(R u96 Z1559 96),(R Z7466 u59 59),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2432 112),Z4751⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6964 u19 19),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1853,(R Z7617 u19 19),Z1853,Z1853⟩,Z2773,Z4928⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5264,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1141,(R (R Z7221 u19 19) u52 52),Z1141,Z1141⟩,(R u112 Z2070 112),Z3352⟩,⟨⟨Z386,Z6034,Z386,Z386⟩,⟨(R u89 Z1390 89),(R Z7361 u75 75),(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R u112 Z2286 112),Z3760⟩,⟨⟨Z647,(R Z6422 u19 19),Z647,Z647⟩,⟨(R u32 Z1628 32),(R (R Z7499 u19 19) u59 59),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2480 112),Z4773⟩,⟨⟨(R Z930 u81 81),(R (R Z7025 u52 52) u59 59),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7667 u52 52),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2879,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5067,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1024,(R Z7099 u19 19),Z1024,Z1024⟩,⟨Z1951,Z7760,Z1951,Z1951⟩,(R u127 Z3031 127)⟩,⟨⟨Z286,Z5420,Z286,Z286⟩,⟨(R Z1198 u119 119),Z7273,(R Z1198 u119 119),(R Z1198 u119 119)⟩,Z2159,Z3458⟩,⟨⟨(R u9 Z469 9),Z6174,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨Z1482,(R (R Z7395 u59 59) u75 75),Z1482,Z1482⟩,Z2338,Z3869⟩,⟨⟨Z705,(R Z6813 u19 19),Z705,Z705⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7570 u19 19),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2666,Z4844⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5143,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z7158 u52 52),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1972,(R Z7788 u35 35),Z1972,Z1972⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R Z321 u3 3) u5 5),(R Z5564 u126 126),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1245 96),(R Z7310 u75 75),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2186,Z3528⟩,⟨⟨(R u9 Z516 9),(R Z6254 u75 75),(R u9 Z516 9),(R u9 Z516 9)⟩,⟨Z1512,(R Z7425 u35 35),Z1512,Z1512⟩,(R u112 Z2376 112),Z4528⟩,⟨⟨Z740,(R Z6925 u75 75),Z740,Z740⟩,⟨Z1813,(R (R (R Z7599 u19 19) u35 35) u52 52),Z1813,Z1813⟩,(R u113 Z2725 113),Z4904⟩⟩,⟨⟨⟨Z183,Z5218,Z183,Z183⟩,⟨Z1124,Z7195,Z1124,Z1124⟩,⟨(R Z2027 u119 119),(R (R Z7835 u52 52) u59 59),(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R (R u127 (R Z3261 u119 119) 127) u128 128)⟩,⟨⟨Z351,(R Z5891 u75 75),Z351,Z351⟩,⟨(R u89 Z1338 89),(R Z7333 u75 75),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u48 Z2249 48),Z3661⟩,⟨⟨(R Z614 u75 75),(R Z6326 u52 52),(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1578 32),(R Z7476 u52 52),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2436 112),Z4756⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6975,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1858,(R Z7624 u19 19),Z1858,Z1858⟩,(R Z2782 u126 126),Z4938⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5277,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1145,Z7228,Z1145,Z1145⟩,(R u112 Z2076 112),Z3380⟩,⟨⟨Z395,(R Z6050 u19 19),Z395,Z395⟩,⟨(R u89 Z1401 89),(R (R Z7365 u35 35) u75 75),(R u89 Z1401 89),(R u89 Z1401 89)⟩,Z2313,Z3810⟩,⟨⟨Z664,(R Z6486 u59 59),Z664,Z664⟩,⟨(R u96 Z1644 96),(R Z7529 u59 59),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R u112 Z2487 112) u128 128),Z4779⟩,⟨⟨(R Z934 u81 81),(R (R Z7055 u19 19) u75 75),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1901,(R Z7673 u52 52),Z1901,Z1901⟩,(R (R Z2890 u119 119) u128 128),Z5002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5075,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,(R Z7109 u35 35),Z1031,Z1031⟩,⟨Z1956,(R (R Z7770 u35 35) u52 52),Z1956,Z1956⟩,(R (R Z3049 u115 115) u121 121)⟩,⟨⟨Z293,Z5455,Z293,Z293⟩,⟨(R u32 Z1209 32),(R Z7280 u52 52),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2168,Z3488⟩,⟨⟨Z501,Z6194,Z501,Z501⟩,⟨(R u89 Z1498 89),(R Z7402 u35 35),(R u89 Z1498 89),(R u89 Z1498 89)⟩,Z2342,Z3875⟩,⟨⟨Z715,Z6864,Z715,Z715⟩,⟨Z1755,(R (R Z7576 u19 19) u59 59),Z1755,Z1755⟩,Z2672,Z4854⟩⟩,⟨⟨⟨Z141,Z5178,Z141,Z141⟩,⟨(R Z1091 u81 81),(R Z7173 u75 75),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1976,(R Z7803 u52 52),Z1976,Z1976⟩,(R (R (R Z3131 u53 53) u57 57) u63 63)⟩,⟨⟨Z329,Z5666,Z329,Z329⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R (R Z7318 u59 59) u75 75),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,Z2217,Z3614⟩,⟨⟨(R u9 Z524 9),(R (R Z6270 u52 52) u75 75),(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1531 32),(R Z7451 u59 59),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2389 112),Z4737⟩,⟨⟨Z749,(R Z6940 u52 52),Z749,Z749⟩,⟨Z1818,(R (R Z7604 u19 19) u35 35),Z1818,Z1818⟩,Z2748,Z4911⟩⟩,⟨⟨⟨Z191,Z5230,Z191,Z191⟩,⟨Z1130,(R Z7206 u35 35),Z1130,Z1130⟩,(R u48 Z2045 48),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z357,Z5962,Z357,Z357⟩,⟨(R u89 Z1342 89),(R Z7338 u75 75),(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u112 Z2269 112),Z3670⟩,⟨⟨Z621,(R Z6343 u59 59),Z621,Z621⟩,⟨(R u127 (R u96 Z1602 96) 127),(R Z7486 u59 59),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,(R u48 Z2465 48),Z4760⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7002 u35 35),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1867,(R Z7643 u35 35),Z1867,Z1867⟩,(R Z2786 u126 126),Z4946⟩⟩,⟨⟨⟨Z263,Z5287,Z263,Z263⟩,⟨Z1162,Z7233,Z1162,Z1162⟩,Z2110,Z3388⟩,⟨⟨Z405,Z6074,Z405,Z405⟩,⟨(R u32 Z1432 32),(R (R Z7371 u52 52) u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2318,Z3823⟩,⟨⟨(R Z669 u73 73),(R Z6574 u35 35),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1649 96),(R (R Z7537 u35 35) u59 59),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),Z4801⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R Z7065 u75 75),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1920,(R Z7685 u59 59),Z1920,Z1920⟩,Z2965,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5094,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1039,Z7136,Z1039,Z1039⟩,⟨Z1960,(R (R Z7776 u35 35) u52 52),Z1960,Z1960⟩,Z3081⟩,⟨⟨Z297,Z5476,Z297,Z297⟩,⟨(R u96 Z1229 96),(R (R Z7294 u19 19) u75 75),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2172,Z3496⟩,⟨⟨Z505,(R Z6210 u52 52),Z505,Z505⟩,⟨(R u89 Z1503 89),(R Z7411 u19 19),(R u89 Z1503 89),(R u89 Z1503 89)⟩,Z2347,Z3879⟩,⟨⟨Z721,Z6875,Z721,Z721⟩,⟨Z1761,(R Z7590 u19 19),Z1761,Z1761⟩,(R Z2676 u115 115),Z4865⟩⟩,⟨⟨⟨Z161,Z5196,Z161,Z161⟩,⟨Z1101,(R (R Z7179 u35 35) u75 75),Z1101,Z1101⟩,⟨Z2004,(R Z7815 u59 59),Z2004,Z2004⟩,(R (R Z3156 u121 121) u126 126)⟩,⟨⟨Z336,Z5721,Z336,Z336⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R (R Z7323 u19 19) u35 35) u75 75),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,Z2227,Z3618⟩,⟨⟨Z573,(R Z6290 u75 75),Z573,Z573⟩,⟨(R u96 Z1547 96),(R Z7456 u35 35),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2428 112),Z4743⟩,⟨⟨(R Z775 u75 75),(R Z6959 u19 19),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1848,(R (R Z7612 u19 19) u52 52),Z1848,Z1848⟩,(R (R Z2757 u50 50) u53 53),Z4921⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5248,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1137,(R Z7217 u19 19),Z1137,Z1137⟩,(R u112 Z2061 112),Z3333⟩,⟨⟨Z380,Z5990,Z380,Z380⟩,⟨Z1353,(R Z7355 u75 75),Z1353,Z1353⟩,(R u112 Z2279 112),Z3741⟩,⟨⟨Z628,(R Z6378 u52 52),Z628,Z628⟩,⟨(R u96 Z1606 96),(R Z7493 u19 19),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2474 112),Z4764⟩,⟨⟨Z922,Z7017,Z922,Z922⟩,⟨Z1871,(R Z7653 u35 35),Z1871,Z1871⟩,(R u55 Z2843 55),Z4961⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5303,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1180,Z7250,Z1180,Z1180⟩,(R (R Z2135 u73 73) u121 121),Z3399⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z6110,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1446 96),(R Z7380 u75 75),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2328,Z3842⟩,⟨⟨Z680,Z6634,Z680,Z680⟩,⟨(R u96 Z1655 96),(R Z7550 u59 59),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2552 113),Z4806⟩,⟨⟨(R Z1015 u52 52),(R Z7073 u35 35),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1927,(R (R Z7739 u35 35) u59 59),Z1927,Z1927⟩,Z2987,Z5042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5064,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1021,Z7090,Z1021,Z1021⟩,⟨Z1937,(R Z7756 u52 52),Z1937,Z1937⟩,(R (R Z2995 u121 121) u126 126)⟩,⟨⟨Z283,Z5345,Z283,Z283⟩,⟨Z1195,(R (R Z7263 u35 35) u59 59),Z1195,Z1195⟩,Z2150,Z3454⟩,⟨⟨(R u9 Z463 9),Z6158,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u96 Z1457 96),(R Z7389 u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2334,Z3861⟩,⟨⟨Z702,(R Z6810 u19 19),Z702,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7559 u59 59),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2557 113),Z4827⟩⟩,⟨⟨⟨Z87,Z5108,Z87,Z87⟩,⟨(R (R Z1063 u5 5) u17 17),(R Z7152 u52 52),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1969,(R (R Z7782 u35 35) u52 52),Z1969,Z1969⟩,(R Z3099 u128 128)⟩,⟨⟨Z309,Z5524,Z309,Z309⟩,⟨(R u96 Z1241 96),(R (R Z7305 u59 59) u75 75),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2183,Z3522⟩,⟨⟨(R Z510 u73 73),(R Z6238 u75 75),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u89 Z1509 89),(R (R Z7417 u19 19) u52 52),(R u89 Z1509 89),(R u89 Z1509 89)⟩,(R u48 Z2363 48),Z4344⟩,⟨⟨Z737,(R (R Z6919 u19 19) u75 75),Z737,Z737⟩,⟨Z1800,(R Z7596 u19 19),Z1800,Z1800⟩,(R u113 Z2713 113),Z4876⟩⟩,⟨⟨⟨Z176,Z5213,Z176,Z176⟩,⟨Z1114,(R Z7189 u19 19),Z1114,Z1114⟩,⟨(R Z2024 u119 119),(R Z7825 u59 59),(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u127 Z3253 127)⟩,⟨⟨Z348,Z5798,Z348,Z348⟩,⟨(R u89 Z1335 89),(R (R Z7329 u19 19) u75 75),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R Z2239 u75 75),Z3635⟩,⟨⟨Z591,(R Z6314 u35 35),Z591,Z591⟩,⟨(R u32 Z1573 32),(R Z7468 u52 52),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u127 (R u112 Z2433 112) 127),Z4753⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6965 u19 19) u52 52),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1854,(R (R Z7618 u19 19) u52 52),Z1854,Z1854⟩,Z2776,Z4930⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5266 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1142,(R Z7222 u19 19),Z1142,Z1142⟩,(R u112 Z2071 112),Z3372⟩,⟨⟨Z389,(R Z6038 u75 75),Z389,Z389⟩,⟨Z1395,(R (R Z7362 u35 35) u75 75),Z1395,Z1395⟩,(R u112 Z2287 112),Z3761⟩,⟨⟨Z654,(R (R Z6426 u19 19) u52 52),Z654,Z654⟩,⟨(R u32 Z1629 32),(R Z7500 u19 19),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2481 112),Z4774⟩,⟨⟨(R Z931 u81 81),Z7028,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7668,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2882,Z4984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5068,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,(R Z7100 u19 19),Z1025,Z1025⟩,⟨Z1953,Z7762,Z1953,Z1953⟩,(R u127 Z3032 127)⟩,⟨⟨Z290,Z5426,Z290,Z290⟩,⟨(R Z1199 u119 119),Z7275,(R Z1199 u119 119),(R Z1199 u119 119)⟩,Z2164,Z3460⟩,⟨⟨Z471,Z6178,Z471,Z471⟩,⟨Z1486,(R (R Z7397 u59 59) u75 75),Z1486,Z1486⟩,Z2339,Z3870⟩,⟨⟨Z706,(R (R Z6816 u19 19) u59 59),Z706,Z706⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7571 u19 19),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2669,Z4850⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5157,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1070,(R Z7160 u52 52),Z1070,Z1070⟩,⟨Z1973,(R (R Z7789 u35 35) u59 59),Z1973,Z1973⟩,Z3105⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5618,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1247 96),(R (R Z7311 u35 35) u75 75),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2187,Z3589⟩,⟨⟨Z518,(R (R Z6258 u35 35) u75 75),Z518,Z518⟩,⟨Z1516,Z7427,Z1516,Z1516⟩,(R u112 Z2378 112),Z4733⟩,⟨⟨Z746,(R (R Z6926 u52 52) u75 75),Z746,Z746⟩,⟨(R Z1814 u115 115),(R (R Z7600 u19 19) u35 35),(R Z1814 u115 115),(R Z1814 u115 115)⟩,(R u113 Z2726 113),Z4906⟩⟩,⟨⟨⟨Z188,(R Z5220 u126 126),Z188,Z188⟩,⟨Z1125,(R Z7200 u59 59),Z1125,Z1125⟩,(R Z2028 u119 119),(R (R u127 (R Z3262 u119 119) 127) u128 128)⟩,⟨⟨Z352,Z5895,Z352,Z352⟩,⟨(R u89 Z1339 89),(R (R Z7334 u35 35) u75 75),(R u89 Z1339 89),(R u89 Z1339 89)⟩,(R u48 Z2253 48),Z3663⟩,⟨⟨(R Z616 u75 75),Z6330,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1599 96),(R (R Z7477 u52 52) u59 59),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u127 (R u112 Z2437 112) 127),Z4757⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6980 u59 59),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1860,(R (R Z7625 u19 19) u59 59),Z1860,Z1860⟩,Z2783,Z4939⟩⟩,⟨⟨⟨Z247,Z5279,Z247,Z247⟩,⟨Z1146,Z7230,Z1146,Z1146⟩,Z2079,Z3382⟩,⟨⟨Z401,Z6054,Z401,Z401⟩,⟨(R Z1411 u75 75),(R (R Z7367 u35 35) u75 75),(R Z1411 u75 75),(R Z1411 u75 75)⟩,Z2314,Z3813⟩,⟨⟨(R Z665 u73 73),(R Z6534 u35 35),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1645 96),(R Z7531 u35 35),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2507 113),(R Z4782 u126 126)⟩,⟨⟨Z967,(R Z7058 u75 75),Z967,Z967⟩,⟨Z1905,(R Z7675 u52 52),Z1905,Z1905⟩,(R (R Z2891 u119 119) u128 128),Z5007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5078,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1036,Z7130,Z1036,Z1036⟩,⟨Z1957,(R Z7773 u35 35),Z1957,Z1957⟩,Z3052⟩,⟨⟨Z294,Z5456,Z294,Z294⟩,⟨(R u32 Z1215 32),(R (R Z7281 u52 52) u59 59),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2169,Z3489⟩,⟨⟨Z502,(R Z6198 u35 35),Z502,Z502⟩,⟨(R u89 Z1499 89),(R Z7405 u52 52),(R u89 Z1499 89),(R u89 Z1499 89)⟩,Z2344,Z3876⟩,⟨⟨Z716,(R Z6867 u59 59),Z716,Z716⟩,⟨Z1756,(R Z7577 u19 19),Z1756,Z1756⟩,Z2673,Z4861⟩⟩,⟨⟨⟨Z158,Z5183,Z158,Z158⟩,⟨(R Z1093 u81 81),(R (R Z7175 u19 19) u75 75),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1977,(R Z7805 u52 52),Z1977,Z1977⟩,(R u127 Z3145 127)⟩,⟨⟨Z330,Z5693,Z330,Z330⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R Z7319 u75 75),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,Z2218,Z3615⟩,⟨⟨(R u9 Z525 9),(R Z6274 u75 75),(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1533 32),(R Z7453 u35 35),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2403 48),Z4740⟩,⟨⟨Z765,(R Z6944 u59 59),Z765,Z765⟩,⟨Z1845,(R Z7605 u19 19),Z1845,Z1845⟩,Z2749,Z4912⟩⟩,⟨⟨⟨Z192,Z5231,Z192,Z192⟩,⟨Z1131,Z7208,Z1131,Z1131⟩,(R u48 Z2048 48),Z3318⟩,⟨⟨Z360,(R Z5966 u75 75),Z360,Z360⟩,⟨(R u89 Z1343 89),(R (R Z7341 u59 59) u75 75),(R u89 Z1343 89),(R u89 Z1343 89)⟩,(R u112 Z2273 112),Z3710⟩,⟨⟨Z622,Z6346,Z622,Z622⟩,⟨(R u96 Z1603 96),(R Z7488 u59 59),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2471 48),Z4761⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7004 u35 35),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1868,Z7645,Z1868,Z1868⟩,(R u55 (R u51 Z2794 51) 55),Z4954⟩⟩,⟨⟨⟨Z267,Z5288,Z267,Z267⟩,⟨(R u55 Z1164 55),Z7235,(R u55 Z1164 55),(R u55 Z1164 55)⟩,(R Z2130 u121 121),Z3392⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R Z6094 u59 59),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1440 96),(R (R Z7375 u59 59) u75 75),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2319,Z3824⟩,⟨⟨(R Z670 u73 73),(R (R Z6578 u35 35) u52 52),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1650 96),(R Z7544 u59 59),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2549 113),Z4802⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R (R Z7066 u59 59) u75 75),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1922,(R Z7687 u59 59),Z1922,Z1922⟩,(R (R Z2968 u50 50) u57 57),(R Z5019 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5095,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1040,(R Z7138 u35 35),Z1040,Z1040⟩,⟨Z1963,(R Z7777 u35 35),Z1963,Z1963⟩,Z3086⟩,⟨⟨Z298,(R Z5479 u126 126),Z298,Z298⟩,⟨(R u96 Z1232 96),(R Z7297 u75 75),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2177,Z3510⟩,⟨⟨(R Z506 u73 73),Z6214,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u89 Z1504 89),(R Z7413 u19 19),(R u89 Z1504 89),(R u89 Z1504 89)⟩,(R u48 Z2351 48),Z3881⟩,⟨⟨Z723,(R Z6904 u19 19),Z723,Z723⟩,⟨Z1762,(R (R Z7591 u19 19) u52 52),Z1762,Z1762⟩,(R Z2677 u115 115),(R Z4866 u126 126)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5198,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1102,(R Z7181 u75 75),Z1102,Z1102⟩,⟨Z2010,(R Z7818 u52 52),Z2010,Z2010⟩,Z3163⟩,⟨⟨Z343,(R Z5723 u126 126),Z343,Z343⟩,⟨Z1307,(R (R Z7324 u19 19) u75 75),Z1307,Z1307⟩,Z2229,Z3619⟩,⟨⟨Z574,Z6294,Z574,Z574⟩,⟨(R u96 Z1548 96),(R (R Z7459 u35 35) u59 59),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2429 112),Z4744⟩,⟨⟨Z777,(R Z6961 u19 19),Z777,Z777⟩,⟨Z1850,(R Z7613 u19 19),Z1850,Z1850⟩,(R (R Z2759 u50 50) u53 53),Z4922⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5253,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1138,(R (R Z7218 u19 19) u35 35),Z1138,Z1138⟩,(R u112 Z2064 112),Z3335⟩,⟨⟨Z382,Z6002,Z382,Z382⟩,⟨Z1359,(R (R Z7356 u52 52) u75 75),Z1359,Z1359⟩,(R u112 Z2280 112),Z3756⟩,⟨⟨(R u9 Z630 9),(R Z6402 u19 19),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u127 (R u96 Z1607 96) 127),(R Z7494 u19 19),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,(R u112 Z2476 112),(R Z4766 u126 126)⟩,⟨⟨Z923,(R Z7020 u59 59),Z923,Z923⟩,⟨Z1873,(R (R Z7654 u35 35) u52 52),Z1873,Z1873⟩,(R u55 Z2844 55),Z4969⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5304,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1185,Z7252,Z1185,Z1185⟩,Z2136,Z3434⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z6114,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1450 96),(R (R Z7381 u59 59) u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2330,Z3845⟩,⟨⟨Z692,(R Z6662 u52 52),Z692,Z692⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z7552 u52 52),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u113 Z2553 113),Z4808⟩,⟨⟨Z1016,Z7077,Z1016,Z1016⟩,⟨Z1930,(R Z7748 u52 52),Z1930,Z1930⟩,Z2988,Z5058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5065,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1022,(R Z7097 u19 19),Z1022,Z1022⟩,⟨Z1942,(R (R Z7757 u52 52) u59 59),Z1942,Z1942⟩,(R Z2996 u121 121)⟩,⟨⟨Z284,Z5357,Z284,Z284⟩,⟨(R Z1196 u119 119),(R Z7270 u59 59),(R Z1196 u119 119),(R Z1196 u119 119)⟩,Z2153,Z3455⟩,⟨⟨(R u9 Z465 9),(R Z6162 u59 59),(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1458 96),(R (R Z7390 u59 59) u75 75),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2336,Z3866⟩,⟨⟨Z703,(R Z6811 u19 19),Z703,Z703⟩,⟨Z1712,(R Z7568 u19 19),Z1712,Z1712⟩,(R u113 Z2558 113),Z4828⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5120,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z7155,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1970,(R (R Z7784 u35 35) u52 52),Z1970,Z1970⟩,(R Z3101 u128 128)⟩,⟨⟨Z310,Z5561,Z310,Z310⟩,⟨(R u96 Z1242 96),(R (R Z7307 u19 19) u75 75),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2184,Z3524⟩,⟨⟨(R u9 Z513 9),(R (R Z6242 u19 19) u75 75),(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u89 Z1510 89),(R Z7418 u19 19),(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R u48 Z2364 48),Z4392⟩,⟨⟨Z738,(R Z6920 u75 75),Z738,Z738⟩,⟨Z1809,(R (R Z7597 u19 19) u35 35),Z1809,Z1809⟩,(R u113 Z2714 113),Z4878⟩⟩,⟨⟨⟨Z179,Z5214,Z179,Z179⟩,⟨Z1119,Z7190,Z1119,Z1119⟩,⟨Z2025,(R Z7832 u59 59),Z2025,Z2025⟩,(R (R u127 (R Z3258 u119 119) 127) u128 128)⟩,⟨⟨Z349,(R Z5800 u126 126),Z349,Z349⟩,⟨(R u89 Z1336 89),(R (R (R Z7330 u19 19) u59 59) u75 75),(R u89 Z1336 89),(R u89 Z1336 89)⟩,(R Z2240 u75 75),Z3639⟩,⟨⟨Z605,Z6318,Z605,Z605⟩,⟨(R u32 Z1574 32),(R Z7472 u59 59),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2434 112),Z4754⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6966 u19 19),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1856,(R (R Z7620 u19 19) u52 52),Z1856,Z1856⟩,Z2779,Z4932⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5271,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1143,(R Z7224 u19 19),Z1143,Z1143⟩,(R u112 Z2073 112),Z3375⟩,⟨⟨Z391,Z6042,Z391,Z391⟩,⟨(R u89 Z1397 89),(R (R Z7363 u35 35) u75 75),(R u89 Z1397 89),(R u89 Z1397 89)⟩,Z2295,Z3763⟩,⟨⟨Z658,(R Z6458 u35 35),Z658,Z658⟩,⟨(R u32 Z1642 32),(R Z7503 u35 35),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2483 112),Z4775⟩,⟨⟨(R Z932 u81 81),(R Z7029 u59 59),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1899,Z7670,Z1899,Z1899⟩,Z2885,Z4992⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z5069,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1027,(R (R Z7101 u19 19) u52 52),Z1027,Z1027⟩,⟨Z1954,(R Z7766 u59 59),Z1954,Z1954⟩,Z3035⟩,⟨⟨Z291,Z5433,Z291,Z291⟩,⟨(R Z1200 u119 119),(R Z7276 u59 59),(R Z1200 u119 119),(R Z1200 u119 119)⟩,Z2166,Z3462⟩,⟨⟨Z472,(R Z6182 u19 19),Z472,Z472⟩,⟨(R Z1489 u25 25),(R Z7398 u19 19),(R Z1489 u25 25),(R Z1489 u25 25)⟩,Z2340,Z3872⟩,⟨⟨Z707,Z6847,Z707,Z707⟩,⟨Z1749,(R (R Z7572 u19 19) u52 52),Z1749,Z1749⟩,Z2670,Z4851⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5158,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1083,(R (R Z7161 u52 52) u59 59),Z1083,Z1083⟩,⟨Z1974,Z7798,Z1974,Z1974⟩,Z3115⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5638,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1250,(R Z7313 u75 75),Z1250,Z1250⟩,Z2188,Z3596⟩,⟨⟨Z519,(R Z6262 u75 75),Z519,Z519⟩,⟨(R u32 Z1522 32),(R Z7432 u59 59),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2385 112),Z4734⟩,⟨⟨Z747,(R Z6927 u75 75),Z747,Z747⟩,⟨(R Z1815 u115 115),(R (R Z7602 u19 19) u35 35),(R Z1815 u115 115),(R Z1815 u115 115)⟩,(R Z2731 u119 119),Z4909⟩⟩,⟨⟨⟨Z189,Z5225,Z189,Z189⟩,⟨Z1127,(R Z7202 u19 19),Z1127,Z1127⟩,(R Z2029 u119 119),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z354,Z5954,Z354,Z354⟩,⟨(R u89 Z1340 89),(R Z7336 u75 75),(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u48 Z2260 48),Z3665⟩,⟨⟨Z618,(R Z6341 u59 59),Z618,Z618⟩,⟨(R u96 Z1600 96),Z7480,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2456 48),Z4758⟩,⟨⟨Z883,Z6994,Z883,Z883⟩,⟨Z1863,(R (R Z7630 u19 19) u59 59),Z1863,Z1863⟩,(R Z2784 u126 126),Z4940⟩⟩,⟨⟨⟨Z261,Z5280,Z261,Z261⟩,⟨Z1147,Z7231,Z1147,Z1147⟩,Z2083,Z3384⟩,⟨⟨Z403,Z6062,Z403,Z403⟩,⟨(R u32 Z1419 32),(R (R (R Z7368 u35 35) u59 59) u75 75),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2315,Z3816⟩,⟨⟨(R Z666 u73 73),Z6542,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1646 96),(R Z7532 u35 35),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2509 113),Z4785⟩,⟨⟨Z979,(R (R Z7059 u35 35) u75 75),Z979,Z979⟩,⟨Z1918,(R (R Z7676 u52 52) u59 59),Z1918,Z1918⟩,(R Z2892 u128 128),Z5013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5091,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1037,(R Z7131 u52 52),Z1037,Z1037⟩,⟨Z1958,(R (R Z7774 u35 35) u59 59),Z1958,Z1958⟩,(R Z3078 u52 52)⟩,⟨⟨Z295,Z5459,Z295,Z295⟩,⟨(R u32 Z1218 32),Z7284,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2170,Z3491⟩,⟨⟨Z503,Z6202,Z503,Z503⟩,⟨Z1500,Z7406,Z1500,Z1500⟩,Z2345,Z3877⟩,⟨⟨Z719,(R Z6869 u52 52),Z719,Z719⟩,⟨Z1759,(R (R Z7588 u19 19) u35 35),Z1759,Z1759⟩,Z2674,Z4862⟩⟩,⟨⟨⟨Z159,Z5184,Z159,Z159⟩,⟨(R Z1094 u81 81),(R Z7176 u75 75),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u55 Z1993 55),(R (R Z7806 u52 52) u59 59),(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R u127 Z3146 127)⟩,⟨⟨Z331,Z5712,Z331,Z331⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R Z7320 u19 19) u75 75),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,Z2223,Z3616⟩,⟨⟨Z531,(R Z6282 u75 75),Z531,Z531⟩,⟨(R u32 Z1535 32),(R Z7454 u35 35),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2405 48),Z4741⟩,⟨⟨(R Z772 u75 75),(R Z6946 u19 19),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1846,(R (R Z7606 u19 19) u52 52),Z1846,Z1846⟩,Z2750,Z4915⟩⟩,⟨⟨⟨Z193,(R Z5233 u126 126),Z193,Z193⟩,⟨Z1133,(R Z7213 u59 59),Z1133,Z1133⟩,(R u48 Z2050 48),Z3322⟩,⟨⟨Z377,Z5970,Z377,Z377⟩,⟨Z1347,(R Z7342 u75 75),Z1347,Z1347⟩,(R u112 Z2274 112),Z3733⟩,⟨⟨(R u9 Z624 9),Z6354,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1604 96),(R Z7491 u19 19),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2472 112),Z4762⟩,⟨⟨Z920,(R (R Z7007 u35 35) u59 59),Z920,Z920⟩,⟨Z1869,Z7649,Z1869,Z1869⟩,(R (R u55 (R Z2811 u53 53) 55) u63 63),Z4955⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R Z5290 u126 126),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1175,(R Z7236 u59 59),Z1175,Z1175⟩,(R (R Z2133 u73 73) u121 121),Z3395⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z6102,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1444 96),(R (R Z7377 u52 52) u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2326,Z3825⟩,⟨⟨Z671,Z6610,Z671,Z671⟩,⟨(R u96 Z1652 96),(R Z7546 u52 52),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2550 113),Z4804⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z7068,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1923,(R Z7733 u35 35),Z1923,Z1923⟩,(R (R Z2970 u50 50) u57 57),Z5022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5097,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1041,(R (R Z7139 u35 35) u52 52),Z1041,Z1041⟩,⟨Z1966,(R Z7779 u35 35),Z1966,Z1966⟩,Z3087⟩,⟨⟨Z299,Z5483,Z299,Z299⟩,⟨(R u96 Z1235 96),(R (R Z7298 u35 35) u75 75),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2178,Z3517⟩,⟨⟨(R Z507 u73 73),(R Z6226 u59 59),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u89 Z1505 89),(R (R Z7414 u19 19) u35 35),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u48 Z2352 48),Z4056⟩,⟨⟨Z724,Z6905,Z724,Z724⟩,⟨Z1763,(R Z7592 u19 19),Z1763,Z1763⟩,(R Z2678 u115 115),Z4868⟩⟩,⟨⟨⟨Z172,Z5202,Z172,Z172⟩,⟨Z1105,(R (R Z7182 u52 52) u75 75),Z1105,Z1105⟩,⟨Z2014,(R Z7820 u52 52),Z2014,Z2014⟩,Z3181⟩,⟨⟨Z344,Z5743,Z344,Z344⟩,⟨Z1322,(R (R Z7325 u19 19) u75 75),Z1322,Z1322⟩,Z2232,Z3620⟩,⟨⟨Z581,(R Z6298 u19 19),Z581,Z581⟩,⟨(R u96 Z1556 96),(R Z7460 u35 35),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u127 (R u112 Z2430 112) 127),Z4745⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6962 u19 19) u35 35),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1851,(R Z7615 u19 19),Z1851,Z1851⟩,Z2764,Z4926⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5259,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1139,(R Z7219 u19 19),Z1139,Z1139⟩,(R u112 Z2065 112),Z3337⟩,⟨⟨Z383,(R Z6006 u52 52),Z383,Z383⟩,⟨Z1360,(R Z7357 u75 75),Z1360,Z1360⟩,(R u112 Z2281 112),Z3758⟩,⟨⟨(R u9 Z631 9),(R (R Z6414 u19 19) u35 35),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u127 (R u96 Z1608 96) 127),(R (R Z7495 u19 19) u52 52),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,(R u112 Z2477 112),Z4769⟩,⟨⟨Z926,(R Z7022 u52 52),Z926,Z926⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z7658 u35 35) u59 59),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R Z2866 u52 52),Z4971⟩⟩,⟨⟨⟨Z276,(R Z5305 u126 126),Z276,Z276⟩,⟨Z1186,(R Z7255 u59 59),Z1186,Z1186⟩,Z2144,Z3437⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R Z6118 u19 19),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1451 96),(R (R Z7383 u52 52) u75 75),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2331,Z3848⟩,⟨⟨Z693,(R (R Z6766 u19 19) u75 75),Z693,Z693⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7554 u52 52),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2554 113),(R Z4811 u126 126)⟩,⟨⟨Z1017,(R Z7082 u19 19),Z1017,Z1017⟩,⟨Z1931,Z7749,Z1931,Z1931⟩,Z2992,Z5061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5066,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R (R Z7098 u19 19) u35 35),Z1023,Z1023⟩,⟨Z1943,(R Z7758 u52 52),Z1943,Z1943⟩,(R (R Z2997 u121 121) u126 126)⟩,⟨⟨Z285,Z5368,Z285,Z285⟩,⟨(R Z1197 u119 119),(R Z7272 u52 52),(R Z1197 u119 119),(R Z1197 u119 119)⟩,Z2156,Z3456⟩,⟨⟨(R u9 Z466 9),(R Z6170 u75 75),(R u9 Z466 9),(R u9 Z466 9)⟩,⟨Z1466,(R Z7391 u75 75),Z1466,Z1466⟩,Z2337,Z3868⟩,⟨⟨Z704,(R (R Z6812 u19 19) u52 52),Z704,Z704⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7569 u19 19) u35 35),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2574,Z4831⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5132,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z7156 u59 59),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1971,(R (R (R Z7785 u35 35) u52 52) u59 59),Z1971,Z1971⟩,(R Z3103 u128 128)⟩,⟨⟨Z320,Z5562,Z320,Z320⟩,⟨(R u96 Z1244 96),(R Z7308 u75 75),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2185,Z3525⟩,⟨⟨(R u9 Z515 9),(R Z6246 u75 75),(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u89 Z1511 89),(R (R Z7421 u19 19) u59 59),(R u89 Z1511 89),(R u89 Z1511 89)⟩,(R u112 Z2375 112),Z4396⟩,⟨⟨Z739,(R (R Z6923 u35 35) u75 75),Z739,Z739⟩,⟨(R Z1812 u115 115),(R (R Z7598 u19 19) u35 35),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R u113 Z2724 113),Z4889⟩⟩,⟨⟨⟨Z180,Z5217,Z180,Z180⟩,⟨Z1122,(R Z7193 u35 35),Z1122,Z1122⟩,⟨(R Z2026 u119 119),(R Z7834 u52 52),(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R (R u127 (R Z3259 u119 119) 127) u128 128)⟩,⟨⟨Z350,Z5879,Z350,Z350⟩,⟨(R u89 Z1337 89),(R (R Z7331 u19 19) u75 75),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R Z2241 u75 75),Z3641⟩,⟨⟨(R Z612 u75 75),Z6322,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u32 Z1575 32),(R Z7474 u52 52),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u127 (R u112 Z2435 112) 127),Z4755⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6969 u19 19) u59 59),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1857,(R (R (R Z7621 u19 19) u52 52) u59 59),Z1857,Z1857⟩,(R Z2781 u126 126),Z4933⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5272,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1144,(R (R Z7225 u19 19) u59 59),Z1144,Z1144⟩,(R u112 Z2074 112),Z3378⟩,⟨⟨Z392,Z6046,Z392,Z392⟩,⟨(R u89 Z1399 89),(R (R (R Z7364 u35 35) u52 52) u75 75),(R u89 Z1399 89),(R u89 Z1399 89)⟩,Z2312,Z3764⟩,⟨⟨Z660,Z6466,Z660,Z660⟩,⟨(R u96 Z1643 96),(R Z7510 u59 59),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2485 112),Z4778⟩,⟨⟨(R Z933 u81 81),(R Z7051 u59 59),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1900,(R Z7671 u59 59),Z1900,Z1900⟩,(R (R Z2887 u119 119) u128 128),Z4994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5071 u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1028,(R Z7102 u19 19),Z1028,Z1028⟩,⟨Z1955,(R Z7769 u35 35),Z1955,Z1955⟩,(R u127 Z3044 127)⟩,⟨⟨Z292,Z5454,Z292,Z292⟩,⟨(R u32 Z1206 32),(R Z7278 u52 52),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2167,Z3465⟩,⟨⟨Z478,Z6186,Z478,Z478⟩,⟨(R u89 Z1497 89),Z7399,(R u89 Z1497 89),(R u89 Z1497 89)⟩,Z2341,Z3874⟩,⟨⟨Z714,(R Z6863 u52 52),Z714,Z714⟩,⟨Z1751,(R Z7573 u19 19),Z1751,Z1751⟩,Z2671,Z4852⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5160,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1089 u81 81),Z7164,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1975,(R Z7801 u59 59),Z1975,Z1975⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5658,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1281 89),(R (R Z7314 u52 52) u75 75),(R u89 Z1281 89),(R u89 Z1281 89)⟩,Z2189,Z3613⟩,⟨⟨Z522,(R Z6266 u75 75),Z522,Z522⟩,⟨(R u32 Z1523 32),(R Z7444 u35 35),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2387 112),Z4736⟩,⟨⟨Z748,(R (R Z6930 u59 59) u75 75),Z748,Z748⟩,⟨(R Z1817 u115 115),(R (R (R Z7603 u19 19) u35 35) u59 59),(R Z1817 u115 115),(R Z1817 u115 115)⟩,Z2734,Z4910⟩⟩,⟨⟨⟨Z190,Z5227,Z190,Z190⟩,⟨Z1128,Z7205,Z1128,Z1128⟩,(R u48 Z2035 48),(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z356,Z5958,Z356,Z356⟩,⟨(R u89 Z1341 89),(R (R Z7337 u52 52) u75 75),(R u89 Z1341 89),(R u89 Z1341 89)⟩,(R u48 Z2261 48),Z3668⟩,⟨⟨(R u9 Z619 9),(R Z6342 u59 59),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1601 96),(R Z7481 u59 59),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2457 48),Z4759⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7000,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1866,(R (R Z7632 u19 19) u59 59),Z1866,Z1866⟩,(R Z2785 u126 126),Z4942⟩⟩,⟨⟨⟨Z262,Z5281,Z262,Z262⟩,⟨Z1148,(R Z7232 u52 52),Z1148,Z1148⟩,(R u9 Z2090 9),Z3385⟩,⟨⟨Z404,Z6070,Z404,Z404⟩,⟨(R u32 Z1424 32),(R (R Z7369 u35 35) u75 75),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2317,Z3817⟩,⟨⟨(R Z667 u73 73),(R Z6570 u35 35),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1648 96),(R (R Z7533 u35 35) u52 52),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2516 113),Z4799⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z7062 u52 52) u75 75),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1919,Z7679,Z1919,Z1919⟩,Z2946,Z5014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5093,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,(R Z7135 u59 59),Z1038,Z1038⟩,⟨Z1959,(R Z7775 u35 35),Z1959,Z1959⟩,Z3080⟩,⟨⟨Z296,Z5473,Z296,Z296⟩,⟨(R u32 Z1221 32),(R Z7285 u59 59),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2171,Z3495⟩,⟨⟨Z504,Z6206,Z504,Z504⟩,⟨Z1502,(R Z7409 u59 59),Z1502,Z1502⟩,Z2346,Z3878⟩,⟨⟨Z720,(R Z6871 u52 52),Z720,Z720⟩,⟨Z1760,(R Z7589 u19 19),Z1760,Z1760⟩,(R Z2675 u115 115),Z4863⟩⟩,⟨⟨⟨Z160,(R Z5185 u126 126),Z160,Z160⟩,⟨Z1095,(R Z7178 u75 75),Z1095,Z1095⟩,⟨(R u55 Z1997 55),Z7809,(R u55 Z1997 55),(R u55 Z1997 55)⟩,(R u127 Z3147 127)⟩,⟨⟨Z333,Z5720,Z333,Z333⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R Z7322 u19 19) u75 75),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,Z2226,Z3617⟩,⟨⟨Z567,(R (R Z6286 u59 59) u75 75),Z567,Z567⟩,⟨(R u96 Z1546 96),(R (R Z7455 u35 35) u52 52),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2410 48),Z4742⟩,⟨⟨(R Z773 u75 75),Z6952,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1847,(R (R Z7610 u19 19) u59 59),Z1847,Z1847⟩,Z2754,Z4916⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5237,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1134,(R Z7215 u19 19),Z1134,Z1134⟩,(R u112 Z2058 112),Z3328⟩,⟨⟨Z379,Z5974,Z379,Z379⟩,⟨Z1350,(R (R Z7353 u35 35) u75 75),Z1350,Z1350⟩,(R u112 Z2275 112),Z3735⟩,⟨⟨(R u9 Z625 9),Z6374,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u127 (R u96 Z1605 96) 127),(R (R Z7492 u19 19) u35 35),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,(R u112 Z2473 112),Z4763⟩,⟨⟨Z921,(R Z7016 u52 52),Z921,Z921⟩,⟨Z1870,(R Z7652 u35 35),Z1870,Z1870⟩,Z2840,Z4957⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5298,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1177,Z7237,Z1177,Z1177⟩,(R (R Z2134 u73 73) u121 121),Z3397⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R Z6106 u75 75),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1445 96),(R Z7378 u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2327,Z3829⟩,⟨⟨Z676,(R Z6622 u59 59),Z676,Z676⟩,⟨(R u96 Z1653 96),Z7547,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2551 113),Z4805⟩,⟨⟨Z989,(R Z7069 u19 19),Z989,Z989⟩,⟨Z1924,(R Z7734 u35 35),Z1924,Z1924⟩,(R (R Z2971 u50 50) u57 57),Z5023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5105,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,(R Z7142 u35 35),Z1042,Z1042⟩,⟨Z1967,(R (R Z7780 u35 35) u59 59),Z1967,Z1967⟩,Z3092⟩,⟨⟨Z300,(R Z5486 u126 126),Z300,Z300⟩,⟨(R u96 Z1236 96),(R Z7299 u75 75),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2180,Z3519⟩,⟨⟨(R Z508 u73 73),Z6230,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1507,(R Z7415 u19 19),Z1507,Z1507⟩,(R u48 Z2360 48),Z4104⟩,⟨⟨Z735,Z6910,Z735,Z735⟩,⟨Z1796,(R Z7594 u19 19),Z1796,Z1796⟩,(R Z2679 u115 115),Z4869⟩⟩,⟨⟨⟨Z174,Z5203,Z174,Z174⟩,⟨Z1107,(R Z7183 u75 75),Z1107,Z1107⟩,⟨Z2016,(R (R Z7821 u52 52) u59 59),Z2016,Z2016⟩,Z3182⟩,⟨⟨Z346,Z5744,Z346,Z346⟩,⟨Z1325,(R (R (R Z7326 u19 19) u52 52) u75 75),Z1325,Z1325⟩,(R Z2237 u75 75),Z3632⟩,⟨⟨Z588,Z6302,Z588,Z588⟩,⟨(R u96 Z1557 96),Z7461,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2431 112),Z4746⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6963 u19 19),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1852,(R (R Z7616 u19 19) u59 59),Z1852,Z1852⟩,Z2770,Z4927⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5263,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1140,(R Z7220 u19 19),Z1140,Z1140⟩,(R u112 Z2067 112),Z3339⟩,⟨⟨Z385,Z6030,Z385,Z385⟩,⟨(R u89 Z1388 89),(R (R Z7360 u59 59) u75 75),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u112 Z2285 112),Z3759⟩,⟨⟨(R u9 Z637 9),(R Z6418 u19 19),(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1627 32),(R Z7496 u19 19),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u112 Z2478 112),Z4770⟩,⟨⟨Z927,(R Z7024 u52 52),Z927,Z927⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7660,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2878,Z4974⟩⟩,⟨⟨⟨Z277,(R Z5308 u126 126),Z277,Z277⟩,⟨Z1188,(R Z7258 u35 35),Z1188,Z1188⟩,Z2145,Z3451⟩,⟨⟨Z459,(R Z6134 u35 35),Z459,Z459⟩,⟨(R u96 Z1452 96),(R (R Z7385 u52 52) u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2332,Z3854⟩,⟨⟨Z694,(R (R Z6777 u59 59) u75 75),Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7555 u52 52) u59 59),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2555 113),Z4816⟩,⟨⟨Z1018,(R Z7086 u35 35),Z1018,Z1018⟩,⟨Z1932,(R Z7752 u59 59),Z1932,Z1932⟩,(R (R Z2993 u121 121) u126 126),Z5062⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24457 ok24457)
