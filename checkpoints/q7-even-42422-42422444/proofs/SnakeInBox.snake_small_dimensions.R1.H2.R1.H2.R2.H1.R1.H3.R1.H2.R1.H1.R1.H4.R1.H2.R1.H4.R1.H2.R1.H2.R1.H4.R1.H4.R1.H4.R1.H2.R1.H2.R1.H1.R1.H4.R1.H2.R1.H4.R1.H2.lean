import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s32022 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1135014318145765392) (lf 1106053) (lf 1106053)) (node (lf 128105521160329) (lf 9298140914424935563348) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906121) (lf 7305658327697637818380) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925323) (lf 9224480031222948347974) (lf 1925323) (lf 1925323))) (node (node (lf 42334217707533) (lf 7895909108658213191704) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703087) (lf 738678859104550926) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 7748515294555805351950) (lf 7583965263) (lf 7583965263)) (lf 66528440393785)) (node (node (lf 7674566190327676371080) (lf 9372026940224896368670) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622809) (lf 1157562554328760358) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568553951430) (lf 1108013059601661974) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3293453)) (node (node (lf 10551960982613844549646) (lf 9372026949020989390894) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 9445588753034933305504) (lf 747672307484508168) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070879) (lf 9224281855247157641254) (lf 14967070879) (lf 14967070879)) (lf 3457353))) (node (node (node (lf 13221798021) (lf 7526956208386795044880) (lf 13221798021) (lf 13221798021)) (node (lf 1053944579064430763) (lf 9372081028500401651824) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8634058124478226456770) (lf 8560181039900245147660) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 15772278959)) (node (node (lf 112711552868493) (lf 7527091320773662916632) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686353) (lf 1107974028549603342) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 9076743918260092289038) (lf 1728595) (lf 1728595)) (lf 69827243499579)) (node (node (lf 116560313417880) (lf 7896134297435675148328) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094124085) (lf 945863684692525124) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 7748398213060121411620) (lf 16711884953) (lf 16711884953)) (lf 3391773)) (node (node (lf 160531650773029) (lf 8043744286519220420662) (lf 160531650773029) (lf 160531650773029)) (node (lf 125907571875973) (lf 6272640657369000624136) (lf 125907571875973) (lf 125907571875973)) (node (lf 1810649) (lf 8560181056392919564330) (lf 1810649) (lf 1810649)) (lf 3490133))) (node (node (node (lf 84122371432583) (lf 9371657637358869921808) (lf 84122371432583) (lf 84122371432583)) (node (lf 103915460059301) (lf 909815644542287880) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849485) (lf 1044913185855029262) (lf 121509793849485) (lf 121509793849485)) (lf 68727329169461)) (node (node (lf 1216014783430656015) (lf 9371720694350722990108) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16443220149) (lf 141303619682326) (lf 16443220149) (lf 16443220149)) (node (lf 134704738771155) (lf 765703198936973334) (lf 134704738771155) (lf 134704738771155)) (lf 1153060609606975676)) (node (node (lf 10330573028833030774792) (lf 9371765739143089799212) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228341791) (lf 1157562556476244038) (lf 4228341791) (lf 4228341791)) (node (lf 16846151899) (lf 9076707901557701165092) (lf 16846151899) (lf 16846151899)) (lf 3408169)) (node (node (lf 3154452519) (lf 9371864833728054919240) (lf 3154452519) (lf 3154452519)) (node (lf 118210990497927) (lf 8560181037701221892104) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 9076897056040585953322) (lf 15638241445) (lf 15638241445)) (lf 3408241))) (node (node (node (lf 7379454317793297612932) (lf 7896026197850478526480) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879702699) (lf 1157518572118163468) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 7305658328797149446158) (lf 14027448519) (lf 14027448519)) (lf 69827109511223)) (node (node (lf 7600842271574514024582) (lf 7379454321087469649950) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1107989974287311014) (lf 1157559255659610148) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 47834326425623) (lf 891820483057057814) (lf 47834326425623) (lf 47834326425623)) (lf 2105599)) (node (node (lf 1286173) (lf 7896161321232462676012) (lf 1286173) (lf 1286173)) (node (lf 96718788214909369626001440) (lf 1157560360539963508) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832804045) (lf 7453367402570055188518) (lf 14832804045) (lf 14832804045)) (lf 3375425)) (node (node (lf 89462576903014139050622984) (lf 9150566957436944203852) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 99135754527527676485861384) (lf 738667307118805004) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 9076843027138708570180) (lf 66528037642313) (lf 66528037642313)) (lf 3473785)))) (node (node (node (node (lf 1597575) (lf 963877535123947578) (lf 1597575) (lf 1597575)) (node (lf 8560118005452542083208) (lf 9372081013107238862932) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262138234951729288) (lf 9076545758776975998988) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772246187) (lf 9224317903835385970762) (lf 15772246187) (lf 15772246187))) (node (node (lf 1207006484530069517) (lf 6420178589958019465240) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3288670225) (lf 765700456868823054) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 7748524301755060109326) (lf 5436416017) (lf 5436416017)) (lf 113643749955257345633878072)) (node (node (lf 679959) (lf 8043555127638289121320) (lf 679959) (lf 679959)) (node (lf 1414197357364871227) (lf 909820594022334506) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 8120901717) (lf 6272640672762163413028) (lf 8120901717) (lf 8120901717)) (lf 3375377)) (node (node (lf 1318945) (lf 8855355988668131672116) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 909801896485765128) (lf 1728707) (lf 1728707)) (node (lf 17114587343) (lf 9224317884044176670758) (lf 17114587343) (lf 17114587343)) (lf 3195211))) (node (node (node (lf 11208351879) (lf 6346382602065745772560) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 1157502079175065608) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 9076707888363561631756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 139654084542638)) (node (node (lf 6346382602072256233604) (lf 9371864807339775852568) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1491124) (lf 141298250317846) (lf 1491124) (lf 1491124)) (node (lf 1522266157846528083) (lf 9224416950041839468558) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 139105067163867)) (node (node (lf 3691192343) (lf 8855401018067335692328) (lf 3691192343) (lf 3691192343)) (node (lf 8389107741) (lf 1098986072023400516) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195851) (lf 7748515306650433257508) (lf 67626341195851) (lf 67626341195851)) (lf 3522845)) (node (node (lf 95119098552453) (lf 9372062982216054931510) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172896167502018) (lf 7748380183268449107976) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1777873) (lf 7748542331546732412970) (lf 1777873) (lf 1777873)) (lf 3318163))) (node (node (node (lf 110511187370119) (lf 6420241635954756255760) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915460010125) (lf 1044923633363648520) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 6125057700878335901710) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1675407238955171892)) (node (node (lf 113809185431687) (lf 7600896313666168111132) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416622757) (lf 747687708901818404) (lf 12416622757) (lf 12416622757)) (node (lf 14832804051) (lf 945847186716147734) (lf 14832804051) (lf 14832804051)) (lf 2089087)) (node (node (lf 14698143901) (lf 9298059827641410191404) (lf 14698143901) (lf 14698143901)) (node (lf 12819325111) (lf 1157559258209747018) (lf 12819325111) (lf 12819325111)) (node (lf 16846119115) (lf 9224317882944665042980) (lf 16846119115) (lf 16846119115)) (lf 3162411)) (node (node (lf 100616656707719) (lf 8855392028460266979400) (lf 100616656707719) (lf 100616656707719)) (node (lf 927851487757353094) (lf 7748542312855034740744) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1099005867796758692) (lf 8560181070686570725444) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3539313))) (node (node (node (lf 1155211) (lf 9150485859658302554128) (lf 1155211) (lf 1155211)) (node (lf 105015105904807) (lf 909815644810723340) (lf 105015105904807) (lf 105015105904807)) (node (lf 13893198023) (lf 9002758783581515202574) (lf 13893198023) (lf 13893198023)) (lf 13798732086666477617206)) (node (node (lf 26939175837705) (lf 7527091324072197799966) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825541145) (lf 765703206922960934) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748167) (lf 1107993268392067094) (lf 119311441748167) (lf 119311441748167)) (lf 3187075)) (node (node (lf 10478164998020239958028) (lf 8043744281021662281772) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564833) (lf 7305541231908302716936) (lf 1564833) (lf 1564833)) (node (lf 14832738461) (lf 9076680881059448520742) (lf 14832738461) (lf 14832738461)) (lf 3506497)) (node (node (lf 101716168335525) (lf 9372026965513663807564) (lf 101716168335525) (lf 101716168335525)) (node (lf 110514274869385) (lf 891789696731103244) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 7748542346939895201862) (lf 132506789388489) (lf 132506789388489)) (lf 3219847)))) (node (node (node (node (lf 1122437) (lf 1117024662070427760) (lf 1122437) (lf 1122437)) (node (lf 32438747504683) (lf 9372081014206750490710) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081294923) (lf 8560054939110678544396) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389238829) (lf 9076897073632771997770) (lf 8389238829) (lf 8389238829))) (node (node (lf 95118293049483) (lf 8043492068447412797464) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879702697) (lf 1157533965415399438) (lf 11879702697) (lf 11879702697)) (node (lf 16174948559) (lf 9224263827654508593166) (lf 16174948559) (lf 16174948559)) (lf 136905641238745)) (node (node (lf 14295441541) (lf 9371765736944066543656) (lf 14295441541) (lf 14295441541)) (node (lf 138001394393259) (lf 1157552658992398378) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384969) (lf 7748380198661611896868) (lf 14564384969) (lf 14564384969)) (lf 3490065)) (node (node (lf 270353) (lf 9372080995515052818484) (lf 270353) (lf 270353)) (node (lf 178125984563269) (lf 1125974681820774408) (lf 178125984563269) (lf 178125984563269)) (node (lf 761937) (lf 9224480013630762303526) (lf 761937) (lf 761937)) (lf 3342667))) (node (node (node (lf 1122313) (lf 7526974222785304559632) (lf 1122313) (lf 1122313)) (node (lf 4094009387) (lf 738678858701897736) (lf 4094009387) (lf 4094009387)) (node (lf 42336231399437) (lf 9076842996352382992396) (lf 42336231399437) (lf 42336231399437)) (lf 16175145169)) (node (node (lf 7527046286980775231620) (lf 6346391615862070296604) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325524299813) (lf 108862456250390) (lf 64325524299813) (lf 64325524299813)) (node (lf 119860996235458) (lf 765702099425329174) (lf 119860996235458) (lf 119860996235458)) (lf 1144052860663447738)) (node (node (lf 47832447000599) (lf 9372026945722454507560) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091067) (lf 1157536168196784198) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439179) (lf 7748524313849688014884) (lf 121510733439179) (lf 121510733439179)) (lf 3195173)) (node (node (lf 125905424130181) (lf 8855419042361449857082) (lf 125905424130181) (lf 125905424130181)) (node (lf 8412670172895966150788) (lf 7748398197666958622728) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1712289) (lf 9224281857446180896810) (lf 1712289) (lf 1712289)) (lf 3514795))) (node (node (node (lf 110512261111941) (lf 7600833256674315042832) (lf 110512261111941) (lf 110512261111941)) (node (lf 846773498580123788) (lf 725157614727577612) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990906280989720716) (lf 7453223274187839537166) (lf 990906280989720716) (lf 990906280989720716)) (lf 1135043461982748852)) (node (node (lf 96217938911367) (lf 7896134290838605381660) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 1157532867380150308) (lf 1499191) (lf 1499191)) (node (lf 14564368581) (lf 1125991174495322134) (lf 14564368581) (lf 14564368581)) (lf 17114816703)) (node (node (lf 12550660235) (lf 8043699245025388494892) (lf 12550660235) (lf 12550660235)) (node (lf 12819292335) (lf 1098993768604794962) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 7305676356389798494246) (lf 8389369941) (lf 8389369941)) (lf 3309867)) (node (node (lf 100066833784966) (lf 9150566955237920948296) (lf 100066833784966) (lf 100066833784966)) (node (lf 44535120453701) (lf 9002956938666584981512) (lf 44535120453701) (lf 44535120453701)) (node (lf 974919) (lf 7748542345840383574084) (lf 974919) (lf 974919)) (lf 3309941))) (node (node (node (lf 11476787339) (lf 9371864802941729341456) (lf 11476787339) (lf 11476787339)) (node (lf 11745452175) (lf 1044923633632083980) (lf 11745452175) (lf 11745452175)) (node (lf 14966972615) (lf 7453250295785603809294) (lf 14966972615) (lf 14966972615)) (lf 140204310192311)) (node (node (lf 79724190736521) (lf 9371846796239801221150) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639145) (lf 909818394999078950) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068499) (lf 1044943972181000214) (lf 135804653068499) (lf 135804653068499)) (lf 3449251)) (node (node (lf 1810589) (lf 9298140892434703007788) (lf 1810589) (lf 1810589)) (node (lf 1548449) (lf 639585915353808904) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 8560181054193896308774) (lf 6376087583) (lf 6376087583)) (lf 3195205)) (node (node (lf 128104984289447) (lf 9150548944137946316878) (lf 128104984289447) (lf 128104984289447)) (node (lf 119310502125705) (lf 6125057699778824273932) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108474212521) (lf 9224281872839343685702) (lf 128108474212521) (lf 128108474212521)) (lf 3391869)))) (node (node (node (node (lf 11074117765) (lf 5756068777307456864272) (lf 11074117765) (lf 11074117765)) (node (lf 102816082665643) (lf 9298276025712291807322) (lf 102816082665643) (lf 102816082665643)) (node (lf 181425459019851) (lf 8560172032700990390284) (lf 181425459019851) (lf 181425459019851)) (node (lf 200119438377004) (lf 9224416987425234813010) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 95117487743109) (lf 6420241640352802766872) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879686289) (lf 1157540562485264398) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 9076707889463073259534) (lf 14027432081) (lf 14027432081)) (lf 2056315)) (node (node (lf 14295670941) (lf 9298059825442386935848) (lf 14295670941) (lf 14295670941)) (node (lf 1532075) (lf 891820489163980868) (lf 1532075) (lf 1532075)) (node (lf 16711885013) (lf 9224119724561060380708) (lf 16711885013) (lf 16711885013)) (lf 3424537)) (node (node (lf 1319057) (lf 9371864823832450269238) (lf 1319057) (lf 1319057)) (node (lf 125907840344261) (lf 7305649318299359805448) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827033) (lf 8560172049193664806954) (lf 1827033) (lf 1827033)) (lf 3277139))) (node (node (node (lf 40134926082057) (lf 6198817656675055681552) (lf 40134926082057) (lf 40134926082057)) (node (lf 3020201997) (lf 765700456466169864) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082885) (lf 765690004797308942) (lf 114912724082885) (lf 114912724082885)) (lf 2007157)) (node (node (lf 43432789811215) (lf 9371657643955939688476) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515701) (lf 115459526115350) (lf 1515701) (lf 1515701)) (node (lf 64327672045637) (lf 1044925280483049494) (lf 64327672045637) (lf 64327672045637)) (lf 8389615733)) (node (node (lf 1253401) (lf 7822230229749414133804) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 1157540566243360838) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 9224263839749136498724) (lf 122610245066955) (lf 122610245066955)) (lf 3326245)) (node (node (lf 1026915284316102788) (lf 7600977402648716738632) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5839118407) (lf 7748515291257270468616) (lf 5839118407) (lf 5839118407)) (node (lf 1925315) (lf 9224317886243199926314) (lf 1925315) (lf 1925315)) (lf 3309933))) (node (node (node (lf 110512261243017) (lf 9150359758868735950864) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189349391) (lf 738678858970333196) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322848423588720623630) (lf 9076536752677232869390) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 9298276040562678857908)) (node (node (lf 7600770206283894702214) (lf 9298140883638609985564) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 135802102669479) (lf 945846092506480676) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406084) (lf 1044928579017981974) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1056895)) (node (node (lf 119857371906186) (lf 9371864818334892130348) (lf 119857371906186) (lf 119857371906186)) (node (lf 17114325167) (lf 1157562557281550418) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 9002776811174164250662) (lf 14832853205) (lf 14832853205)) (lf 3424565)) (node (node (lf 57727112241189) (lf 9372062992111659581512) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 639588114377064460) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121098345) (lf 9002956971651933814852) (lf 8121098345) (lf 8121098345)) (lf 3277175))) (node (node (node (lf 13624500363) (lf 6198808653873847435288) (lf 13624500363) (lf 13624500363)) (node (lf 7010555477762724118670) (lf 1125988426924900364) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8191291231262545068174) (lf 9076563774274997141518) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136356019486902)) (node (node (lf 114910844559503) (lf 9371864810638310735902) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416622745) (lf 1044926383820439590) (lf 12416622745) (lf 12416622745)) (node (lf 999917878962176198) (lf 1044946171204288534) (lf 999917878962176198) (lf 999917878962176198)) (lf 3383707)) (node (node (lf 1302559) (lf 9298276000423524368428) (lf 1302559) (lf 1302559)) (node (lf 2105529) (lf 9002650693891923230728) (lf 2105529) (lf 2105529)) (node (lf 8523603999) (lf 7748542329347709157414) (lf 8523603999) (lf 8523603999)) (lf 3342661)) (node (node (lf 97318121808009) (lf 9298276019115222040654) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107668906181) (lf 7748371178268217606156) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992018976014504) (lf 9224317901636362715206) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3383707))))) (node (node (node (node (node (lf 1138821) (lf 963877534184423468) (lf 1138821) (lf 1138821)) (node (lf 6789194545579406164104) (lf 9298239993616737894484) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769540) (lf 7453232280287582666764) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925291) (lf 8560235117180634153034) (lf 1925291) (lf 1925291))) (node (node (lf 42334217805837) (lf 9371648634557661675544) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288703017) (lf 1157515273717448718) (lf 3288703017) (lf 3288703017)) (node (lf 7583965261) (lf 8560172033800502018062) (lf 7583965261) (lf 7583965261)) (lf 66528305946681)) (node (node (lf 7674638256168252850316) (lf 9372080983420424912926) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1531963) (lf 882798996258062378) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 1126027458379579414) (lf 8120901719) (lf 8120901719)) (lf 3326221)) (node (node (lf 12819095695) (lf 9372080992216517935150) (lf 12819095695) (lf 12819095695)) (node (lf 1614019) (lf 765686706262425608) (lf 1614019) (lf 1614019)) (node (lf 14967038159) (lf 8560235097389424853030) (lf 14967038159) (lf 14967038159)) (lf 3490121))) (node (node (node (lf 9597689991) (lf 7895891089861657165840) (lf 9597689991) (lf 9597689991)) (node (lf 1053937981860438154) (lf 9372081032898448162936) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8043708269824413548682) (lf 9076689873965052117004) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 139654084772046)) (node (node (lf 112710479093893) (lf 9371765728147973521432) (lf 112710479093893) (lf 112710479093893)) (node (lf 8855234388183685070992) (lf 1157560353694859278) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5839167571) (lf 9224317870850037137422) (lf 5839167571) (lf 5839167571)) (lf 1702429936701104186)) (node (node (lf 116560313385092) (lf 8855364989270316662824) (lf 116560313385092) (lf 116560313385092)) (node (lf 4094124061) (lf 1157540566109143108) (lf 4094124061) (lf 4094124061)) (node (lf 9150562459341049888920) (lf 8560054952304818077732) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3440925)) (node (node (lf 160532187643941) (lf 9371909859828724056118) (lf 160532187643941) (lf 160532187643941)) (node (lf 125908377247941) (lf 7231871349203642138632) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810641) (lf 9002902914162754109482) (lf 1810641) (lf 1810641)) (lf 3539285))) (node (node (node (lf 92918464454791) (lf 6346436645261274316816) (lf 92918464454791) (lf 92918464454791)) (node (lf 95119232770189) (lf 1157536164036034568) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 1098956382188781582) (lf 114912724033677) (lf 114912724033677)) (lf 1675407239156768852)) (node (node (lf 1216014783430770703) (lf 7527055294175667142684) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1482917) (lf 135247849332758) (lf 1482917) (lf 1482917)) (node (lf 14564368595) (lf 882796790993436694) (lf 14564368595) (lf 14564368595)) (lf 9445872513900345000124)) (node (node (lf 119309428007049) (lf 7527172396562072010796) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309023) (lf 1157540566511796298) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855819) (lf 8560235096289913225252) (lf 138003407855819) (lf 138003407855819)) (lf 3424553)) (node (node (lf 1324087980348211239) (lf 8855365006862502707272) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 118211393151111) (lf 9002902895471056437256) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547845) (lf 9224480015829785559082) (lf 16443547845) (lf 16443547845)) (lf 3457393))) (node (node (node (lf 7379454317793767399558) (lf 9150404794865009737744) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318524477583) (lf 882794047046451212) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858267791) (lf 7453232281387094294542) (lf 114912858267791) (lf 114912858267791)) (lf 66528440148023)) (node (node (lf 1187857) (lf 7895963155152276619294) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 1157560355171254308) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003799) (lf 909834881834975254) (lf 65426781003799) (lf 65426781003799)) (lf 2105597)) (node (node (lf 1279055281669775372) (lf 9150539918246993887276) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 1564861) (lf 1157562559563251828) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 7748515307749944885286) (lf 16980353237) (lf 16980353237)) (lf 3408193)) (node (node (lf 89464347826477860678582280) (lf 9298140910026889052236) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455614661) (lf 747674506507763724) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642281) (lf 9224416979728653418564) (lf 66528037642281) (lf 66528037642281)) (lf 3506553)))) (node (node (node (node (lf 1597579) (lf 1144026468625399884) (lf 1597579) (lf 1597579)) (node (lf 8560118009301034123400) (lf 9150666042126304673878) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769480) (lf 9224119711366920847372) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8389533773) (lf 9003056054142271029322) (lf 8389533773) (lf 8389533773))) (node (node (lf 1207006484530167821) (lf 6862900447727854010392) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 7583703081) (lf 1157518572252381198) (lf 7583703081) (lf 7583703081)) (node (lf 7583965201) (lf 8560181040999756775438) (lf 7583965201) (lf 7583965201)) (lf 136905775554793)) (node (node (lf 12147990681) (lf 7379517376979811090472) (lf 12147990681) (lf 12147990681)) (node (lf 12685107371) (lf 1157536166317735978) (lf 12685107371) (lf 12685107371)) (node (lf 8120901705) (lf 7231871364596804927524) (lf 8120901705) (lf 8120901705)) (lf 3408145)) (node (node (lf 270367) (lf 9371864822732938641460) (lf 270367) (lf 270367)) (node (lf 1613893) (lf 1044909887320145928) (lf 1613893) (lf 1613893)) (node (lf 14966972575) (lf 9003056034351061729318) (lf 14966972575) (lf 14966972575)) (lf 3244363))) (node (node (node (lf 13355835527) (lf 6420169578360718196752) (lf 13355835527) (lf 13355835527)) (node (lf 3288703019) (lf 1157503178686709768) (lf 3288703019) (lf 3288703019)) (node (lf 1679437) (lf 8560235083095773691916) (lf 1679437) (lf 1679437)) (lf 139653681889454)) (node (node (lf 7526974222789667537028) (lf 8043744270026546003992) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1523892) (lf 91270269943830) (lf 1523892) (lf 1523892)) (node (lf 120410953392339) (lf 9076897040647423164430) (lf 120410953392339) (lf 120410953392339)) (lf 139105067032763)) (node (node (lf 5838675991) (lf 9150548923247225389096) (lf 5838675991) (lf 5838675991)) (node (lf 12685107381) (lf 1157559257807093828) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694859) (lf 8560172045895129923620) (lf 67626072694859) (lf 67626072694859)) (lf 3359007)) (node (node (lf 125905692598437) (lf 9372080996614564446262) (lf 125905692598437) (lf 125905692598437)) (node (lf 7822338331541218279556) (lf 9076545756577952743432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2105561) (lf 8560199070791429079082) (lf 2105561) (lf 2105561)) (lf 3408225))) (node (node (node (lf 110512261111943) (lf 6715389541134645952528) (lf 110512261111943) (lf 110512261111943)) (node (lf 6936768500368374268044) (lf 1157552656710696968) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 936861435992506508) (lf 6272631653468280750094) (lf 936861435992506508) (lf 936861435992506508)) (lf 136905641074869)) (node (node (lf 113810124972175) (lf 7527172387765978988572) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443187381) (lf 1157516374705487908) (lf 16443187381) (lf 16443187381)) (node (lf 134704470319301) (lf 1044926379994693654) (lf 134704470319301) (lf 134704470319301)) (lf 14093889002893308837950)) (node (node (lf 12550643851) (lf 9371846803936382615596) (lf 12550643851) (lf 12550643851)) (node (lf 12819325103) (lf 1157560357721391178) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675210) (lf 9076843009546522525732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195179)) (node (node (lf 100617059360903) (lf 9298113886230101524552) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 8560199052099731406856) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 974953) (lf 9002902928456405270596) (lf 974953) (lf 974953)) (lf 3178869))) (node (node (node (lf 11476770955) (lf 7600977371862391160848) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 1157536164304470028) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 9076545759876487626766) (lf 113813078204559) (lf 113813078204559)) (lf 140204444672215)) (node (node (lf 82209907429036952849072140) (lf 7896026205547059920926) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 1157518573862993958) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415315) (lf 1126007667169984534) (lf 135804250415315) (lf 135804250415315)) (lf 3252619)) (node (node (lf 10478164998020239958028) (lf 8855401020266358947884) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105535) (lf 7453115184498247565320) (lf 2105535) (lf 2105535)) (node (lf 16980353181) (lf 9224254833649393369126) (lf 16980353181) (lf 16980353181)) (lf 3522881)) (node (node (lf 92919941079177) (lf 9298276018015710412876) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035271) (lf 909804095509020684) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388457) (lf 8560199086184591867974) (lf 132506789388457) (lf 132506789388457)) (lf 3244411)))) (node (node (node (node (lf 11074084997) (lf 1135039060579942512) (lf 11074084997) (lf 11074084997)) (node (lf 163830319906859) (lf 9150666044325327929434) (lf 163830319906859) (lf 163830319906859)) (node (lf 1486237360290627659) (lf 9076563773175485513740) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 200119438671948) (lf 9224480033421971603530) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 112710479093899) (lf 9371657641756916432920) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702673) (lf 909815644944941070) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 7748542316153569624078) (lf 14027448465) (lf 14027448465)) (lf 9445854497302812229816)) (node (node (lf 14295670937) (lf 7527172394363048755240) (lf 14295670937) (lf 14295670937)) (node (lf 12819325099) (lf 1157559256062263338) (lf 12819325099) (lf 12819325099)) (node (lf 16711885015) (lf 8560036937906308562980) (lf 16711885015) (lf 16711885015)) (lf 3522833)) (node (node (lf 1319071) (lf 8855337975369133785142) (lf 1319071) (lf 1319071)) (node (lf 178126521434181) (lf 6125057697579801018376) (lf 178126521434181) (lf 178126521434181)) (node (lf 729169) (lf 7305793452179133595690) (lf 729169) (lf 729169)) (lf 3359055))) (node (node (node (lf 22541666230281) (lf 7600761199080276983824) (lf 22541666230281) (lf 22541666230281)) (node (lf 3020251149) (lf 1157515273314795528) (lf 3020251149) (lf 3020251149)) (node (lf 6241755211) (lf 9224416948942327840780) (lf 6241755211) (lf 6241755211)) (lf 16175145137)) (node (node (lf 7527046286980976582788) (lf 7526983236581629083676) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1387172460931514421) (lf 141300532297750) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 119861130453186) (lf 882795691481792534) (lf 119861130453186) (lf 119861130453186)) (lf 1135045110511911098)) (node (node (lf 3691241495) (lf 9372062974519473537064) (lf 3691241495) (lf 3691241495)) (node (lf 12685058221) (lf 945864778902454305) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139091) (lf 8560181053094384680996) (lf 138003542139091) (lf 138003542139091)) (lf 3227941)) (node (node (lf 125906229502117) (lf 9150566947541339553850) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 8560054936911655288840) (lf 1630279) (lf 1630279)) (node (lf 9445732885817342951584) (lf 8560235099588448108586) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539297))) (node (node (node (lf 92919001391241) (lf 7895981161854204739600) (lf 92919001391241) (lf 92919001391241)) (node (lf 846771849111306380) (lf 1157503178955145228) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695823) (lf 7748371179367729233934) (lf 1695823) (lf 1695823)) (lf 1135043461982617780)) (node (node (lf 113810124955783) (lf 8043708243428550230044) (lf 113810124955783) (lf 113810124955783)) (node (lf 65424633159703) (lf 1157533966891794468) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443449557) (lf 882798990016725014) (lf 16443449557) (lf 16443449557)) (lf 17114783935)) (node (node (lf 14698373279) (lf 8855355984270085161004) (lf 14698373279) (lf 14698373279)) (node (lf 12819292319) (lf 1157559258746617938) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 7453250308979743342630) (lf 6241820701) (lf 6241820701)) (lf 3326251)) (node (node (lf 100067236438150) (lf 9298239987019668127816) (lf 100067236438150) (lf 100067236438150)) (node (lf 48933166964805) (lf 9076743914961557405704) (lf 48933166964805) (lf 48933166964805)) (node (lf 974887) (lf 8560199085085080240196) (lf 974887) (lf 974887)) (lf 3342709))) (node (node (node (lf 13624270987) (lf 9372026932528314974224) (lf 13624270987) (lf 13624270987)) (node (lf 12819226791) (lf 1157552656979132428) (lf 12819226791) (lf 12819226791)) (node (lf 122609439662223) (lf 7748398200965493506062) (lf 122609439662223) (lf 122609439662223)) (lf 139654621749462)) (node (node (lf 97316511015053) (lf 7600977379558972555294) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639129) (lf 1157536166049300518) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 1098987168514752534) (lf 135804116164807) (lf 135804116164807)) (lf 3482023)) (node (node (lf 12684861581) (lf 9150666019036560490540) (lf 12684861581) (lf 12684861581)) (node (lf 2105533) (lf 6272532570977943535624) (lf 2105533) (lf 2105533)) (node (lf 6376054815) (lf 9002902911963730853926) (lf 6376054815) (lf 6376054815)) (lf 3227973)) (node (node (lf 101716168335497) (lf 9371909873022863589454) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147913) (lf 6272631652368769122316) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 8560235114981610897478) (lf 132506789159081) (lf 132506789159081)) (lf 3416479)))) (node (node (node (node (lf 13221601413) (lf 5829855753602429288464) (lf 13221601413) (lf 13221601413)) (node (lf 129205167038635) (lf 9372081016405773746266) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410416455883) (lf 9076680866765797359628) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175161551) (lf 9076897078030818508882) (lf 16175161551) (lf 16175161551))) (node (node (lf 112709673787525) (lf 7527046284777389129752) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686381) (lf 1157552657113350158) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 9224281842053018107918) (lf 16174948553) (lf 16174948553)) (lf 69827377979483)) (node (node (lf 14295670917) (lf 9371846801737359360040) (lf 14295670917) (lf 14295670917)) (node (lf 16845856939) (lf 1157533969039278148) (lf 16845856939) (lf 16845856939)) (node (lf 14564368537) (lf 7231889378995314442276) (lf 14564368537) (lf 14564368537)) (lf 3473689)) (node (node (lf 1351717) (lf 7896134305132256542774) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 7748371176069194350600) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827025) (lf 9076680883258471776298) (lf 1827025) (lf 1827025)) (lf 3293523))) (node (node (node (lf 1188989885655154697) (lf 6346391609265000529936) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 4094009357) (lf 882794046778015752) (lf 4094009357) (lf 4094009357)) (node (lf 114912724082829) (lf 882783596853772302) (lf 114912724082829) (lf 114912724082829)) (lf 68727597867093)) (node (node (lf 43433863553039) (lf 7379472334386467536924) (lf 43433863553039) (lf 43433863553039)) (node (lf 16443187381) (lf 141301337702422) (lf 16443187381) (lf 16443187381)) (node (lf 12544308438262711230546) (lf 1098968476816801814) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 8389566525)) (node (node (lf 10330573015638421454856) (lf 9150395803058917769260) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16980091053) (lf 1157552660871446598) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356819) (lf 7748542328248197529636) (lf 138003676356819) (lf 138003676356819)) (lf 3162407)) (node (node (lf 1026919682362613892) (lf 8855355999663247949896) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1468220762757857351) (lf 8560172030501967134728) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15705342146) (lf 9003056036550084984874) (lf 15705342146) (lf 15705342146)) (lf 3342701))) (node (node (node (lf 6198790635083801870468) (lf 9371720687753653223440) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 25841409253391) (lf 1157515273583230988) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322848423588720590862) (lf 9224110705267177717774) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 2023543)) (node (node (lf 7600842263877932630150) (lf 9372026939125384740892) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819292327) (lf 1157540563961659428) (lf 12819292327) (lf 12819292327)) (node (lf 1761367) (lf 1098971775351734294) (lf 1761367) (lf 1761367)) (lf 1056893)) (node (node (lf 119859250970780) (lf 8855364991469339918380) (lf 119859250970780) (lf 119859250970780)) (node (lf 17114325151) (lf 1157559260223012968) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 9076563787469136674854) (lf 14832853197) (lf 14832853197)) (lf 3359035)) (node (node (lf 57727112241161) (lf 9372081006510169096264) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 6124958620587021942796) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161865) (lf 9076743947946906239044) (lf 7584161865) (lf 7584161865)) (lf 3408249))) (node (node (node (lf 1155085) (lf 6346382606463792283672) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1157562552583929868) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 9224137726864941989902) (lf 1712209) (lf 1712209)) (lf 139654554370230)) (node (node (lf 97316510998665) (lf 9298086841542593069086) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622837) (lf 1157552658723962918) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101266) (lf 1098989367538040854) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3211529)) (node (node (lf 34636696838159) (lf 9372062976718496792620) (lf 34636696838159) (lf 34636696838159)) (node (lf 1450145) (lf 9076437670186895654920) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 8560199068592405823526) (lf 14967070935) (lf 14967070935)) (lf 3162439)) (node (node (lf 128105521160357) (lf 9372062995410194464846) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502109321) (lf 9076536751577721241612) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117020815994978472) (lf 9003056051943247773766) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3473791))))) (node (node (node (node (node (lf 1597573) (lf 963877534318641198) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034123428) (lf 9372026969911710318676) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7969930299079227113608) (lf 7748380185467472363532) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250187) (lf 9002956974950468698186) (lf 16846250187) (lf 16846250187))) (node (node (lf 1206988891270283277) (lf 6198817661073102192664) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3288702993) (lf 747686058359308302) (lf 3288702993) (lf 3288702993)) (node (lf 5436448785) (lf 9076680867865308987406) (lf 5436448785) (lf 5436448785)) (lf 113643749955258445950812216)) (node (node (lf 7674638256168252850312) (lf 6420241649148895789096) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 67624059232299) (lf 1157532867782803498) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973401625) (lf 1108019656671526934) (lf 5973401625) (lf 5973401625)) (lf 3211535)) (node (node (lf 14966579343) (lf 9371765743541136310324) (lf 14966579343) (lf 14966579343)) (node (lf 1630403) (lf 882780298318888968) (lf 1630403) (lf 1630403)) (node (lf 17114587351) (lf 9002956955159259398182) (lf 17114587351) (lf 17114587351)) (lf 3539273))) (node (node (node (lf 11208302727) (lf 9371630615761105649680) (lf 11208302727) (lf 11208302727)) (node (lf 1053944578930204810) (lf 10805583894) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8634004080183119200394) (lf 7748542315054057996300) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139654084772014)) (node (node (lf 112711552835717) (lf 7896125281440327368728) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550856885) (lf 1125988427059118094) (lf 12550856885) (lf 12550856885)) (node (lf 6107603027) (lf 9003056021156922195982) (lf 6107603027) (lf 6107603027)) (lf 1702428837122097210)) (node (node (lf 116560313417860) (lf 9150512894450206359592) (lf 116560313417860) (lf 116560313417860)) (node (lf 8389107765) (lf 1044942876494856260) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 9076563786369625047076) (lf 1794139) (lf 1794139)) (lf 3473693)) (node (node (lf 160532187676709) (lf 9150666024534118629430) (lf 160532187676709) (lf 160532187676709)) (node (lf 125907840311429) (lf 7305658325498614562824) (lf 125907840311429) (lf 125907840311429)) (node (lf 2105565) (lf 9076689890457726533674) (lf 2105565) (lf 2105565)) (lf 3359063))) (node (node (node (lf 110510650499207) (lf 7527028265980833103888) (lf 110510650499207) (lf 110510650499207)) (node (lf 103915460059277) (lf 945844441561317384) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 1107963581577740302) (lf 121509793800333) (lf 121509793800333)) (lf 1675407239156768820)) (node (node (lf 96216999387275) (lf 7600842270470639566876) (lf 96216999387275) (lf 96216999387275)) (node (lf 16443154597) (lf 141303753916438) (lf 16443154597) (lf 16443154597)) (node (lf 121510330785989) (lf 891803990382395414) (lf 121510330785989) (lf 121510330785989)) (lf 1153060609606779068)) (node (node (lf 972878685320454280) (lf 8855337969871575646252) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228243487) (lf 1044946175029739594) (lf 4228243487) (lf 4228243487)) (node (lf 14698569931) (lf 9002956954059747770404) (lf 14698569931) (lf 14698569931)) (lf 3457321)) (node (node (lf 100617059377319) (lf 9150512912042392404040) (lf 100617059377319) (lf 100617059377319)) (node (lf 963883583378350274) (lf 9076689871766028861448) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16443547813) (lf 7453376426261984362564) (lf 16443547813) (lf 16443547813)) (lf 3482023))) (node (node (node (lf 7379454317793767399556) (lf 9371765723749927010320) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879702695) (lf 1157532865769537548) (lf 11879702695) (lf 11879702695)) (node (lf 14027448463) (lf 7748380186566983991310) (lf 14027448463) (lf 14027448463)) (lf 8523800663)) (node (node (lf 9346855575561) (lf 7527046288075924013086) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639465) (lf 1125990077601628196) (lf 3825639465) (lf 3825639465)) (node (lf 65426780905495) (lf 1044942872669356054) (lf 65426780905495) (lf 65426780905495)) (lf 2105593)) (node (node (lf 1279072873855819788) (lf 9298113870836938735660) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 1564857) (lf 1157562559697469558) (lf 1564857) (lf 1564857)) (node (lf 14832803997) (lf 8560172046994641551398) (lf 14832803997) (lf 14832803997)) (lf 3440961)) (node (node (lf 89464347826477860678565896) (lf 9150666036628746534988) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119310502125765) (lf 765688905285681164) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129453998121) (lf 9076897070334237114436) (lf 62129453998121) (lf 62129453998121)) (lf 3162491)))) (node (node (node (node (lf 106661890015364) (lf 1080980471888609364) (lf 106661890015364) (lf 106661890015364)) (node (lf 8560118009301034107016) (lf 9372026971011221946454) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443753096) (lf 7305676342096147333132) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8389533741) (lf 9076843030437243453514) (lf 8389533741) (lf 8389533741))) (node (node (lf 95117487743115) (lf 7526983234382605828120) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703057) (lf 1157532865903755278) (lf 7583703057) (lf 7583703057)) (node (lf 14027448525) (lf 9002902898769591320590) (lf 14027448525) (lf 14027448525)) (lf 136905775456473)) (node (node (lf 14295474329) (lf 8855256902879259574312) (lf 14295474329) (lf 14295474329)) (node (lf 1548475) (lf 945849391041364010) (lf 1548475) (lf 1548475)) (node (lf 8120901657) (lf 7305658340891777351716) (lf 8120901657) (lf 8120901657)) (lf 3440913)) (node (node (lf 270365) (lf 9298140896832749518900) (lf 270365) (lf 270365)) (node (lf 1459212463857270853) (lf 1098953083653898248) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587295) (lf 9076843010646034153510) (lf 17114587295) (lf 17114587295)) (lf 3260747))) (node (node (node (lf 13356032135) (lf 6715317483540607893520) (lf 13356032135) (lf 13356032135)) (node (lf 24741897609229) (lf 88519813021704) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448843) (lf 9076743917160580661260) (lf 5436448843) (lf 5436448843)) (lf 1974385)) (node (node (lf 7527046280383705464964) (lf 9372026936926361485336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1523894) (lf 93469293232150) (lf 1523894) (lf 1523894)) (node (lf 981902380739748034) (lf 9224480000436622770190) (lf 981902380739748034) (lf 981902380739748034)) (lf 140204578660539)) (node (node (lf 30238650343447) (lf 9298140890235679752232) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107373) (lf 1157560357318737988) (lf 12685107373) (lf 12685107373)) (node (lf 12765570287955625001034) (lf 9076680879959936892964) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3490079)) (node (node (lf 99517145063557) (lf 8043699252721969889338) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412634141899923931268) (lf 9224119709167897591816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1777825) (lf 9002920928561263624234) (lf 1777825) (lf 1777825)) (lf 3440993))) (node (node (node (lf 92918464454789) (lf 7379472327789397770256) (lf 92918464454789) (lf 92918464454789)) (node (lf 846773498580123812) (lf 1157559253780561928) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989769868) (lf 7231862345302922264590) (lf 990906280989769868) (lf 990906280989769868)) (lf 134705544077493)) (node (node (lf 113811198713999) (lf 7600977378459460927516) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685058213) (lf 1157518573728776228) (lf 12685058213) (lf 12685058213)) (node (lf 14295916741) (lf 1098969576328445974) (lf 14295916741) (lf 14295916741)) (lf 17114816759)) (node (node (lf 14698127499) (lf 7600977387255553949740) (lf 14698127499) (lf 14698127499)) (node (lf 12819325087) (lf 1157562556744679498) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 9224416962136467374116) (lf 6241869909) (lf 6241869909)) (lf 3244331)) (node (node (lf 100067236446375) (lf 8855401035659521736776) (lf 100067236446375) (lf 100067236446375)) (node (lf 963883583311200390) (lf 9076707886164538376200) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 860231) (lf 9076689904751377694788) (lf 860231) (lf 860231)) (lf 3228021))) (node (node (node (lf 13624254603) (lf 7896125277042280857616) (lf 13624254603) (lf 13624254603)) (node (lf 11745452199) (lf 945844441829752844) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 9224119712466432475150) (lf 14966972619) (lf 14966972619)) (lf 140204444672183)) (node (node (lf 82209907429036952849072136) (lf 9150404802561591132190) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 1157532867514368038) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415303) (lf 909835981346619414) (lf 135804250415303) (lf 135804250415303)) (lf 3350935)) (node (node (lf 1286285) (lf 9298122878036193493036) (lf 1286285) (lf 1286285)) (node (lf 1548473) (lf 7748263089678137262088) (lf 1548473) (lf 1548473)) (node (lf 6376087639) (lf 7453376409769309945894) (lf 6376087639) (lf 6376087639)) (lf 3547567)) (node (node (lf 128104447402149) (lf 9372062994310682837068) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614601) (lf 1044912086343401484) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899593) (lf 9002920943954426413126) (lf 136904835899593) (lf 136904835899593)) (lf 3277179)))) (node (node (node (node (lf 13221568645) (lf 1144046259834699888) (lf 13221568645) (lf 13221568645)) (node (lf 163831125213227) (lf 9298239996915272777818) (lf 163831125213227) (lf 163831125213227)) (node (lf 181424653697099) (lf 7305793435686459179020) (lf 181424653697099) (lf 181424653697099)) (node (lf 200119438671916) (lf 9003056058540317540434) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 112711552835723) (lf 6346436649659320827928) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174686383) (lf 1157536164438687758) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 8560199055398266290190) (lf 14027432137) (lf 14027432137)) (lf 9445854497302006923448)) (node (node (lf 12147990661) (lf 7600959370658021179432) (lf 12147990661) (lf 12147990661)) (node (lf 1564859) (lf 1157560355573907498) (lf 1564859) (lf 1564859)) (node (lf 14564384921) (lf 9002758795676143108132) (lf 14564384921) (lf 14564384921)) (lf 3375385)) (node (node (lf 1319069) (lf 9150485880549023481910) (lf 1319069) (lf 1319069)) (node (lf 178126521466949) (lf 6272631650169745866760) (lf 178126521466949) (lf 178126521466949)) (node (lf 106390194915959185433296928) (lf 7453367404769078444074) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162451))) (node (node (node (lf 40133852274697) (lf 7895909104260166680592) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288702989) (lf 747686057956655112) (lf 3288702989) (lf 3288702989)) (node (lf 5167996941) (lf 738668406630432782) (lf 5167996941) (lf 5167996941)) (lf 16174948529)) (node (node (lf 1171471) (lf 7600770212876601507868) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136868) (lf 111061479538710) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1744981) (lf 891802890870751254) (lf 1744981) (lf 1744981)) (lf 1144052309766652090)) (node (node (lf 5838725143) (lf 9372080988917983051816) (lf 5838725143) (lf 5838725143)) (node (lf 12685058205) (lf 945864784204152902) (lf 12685058205) (lf 12685058205)) (node (lf 14832853203) (lf 9002902910864219226148) (lf 14832853203) (lf 14832853203)) (lf 3260709)) (node (node (lf 810742502202318980) (lf 9150666026733141884986) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5302198343) (lf 9076563770976462258184) (lf 5302198343) (lf 5302198343)) (node (lf 1925349) (lf 9002956957358282653738) (lf 1925349) (lf 1925349)) (lf 3178861))) (node (node (node (lf 110511187435657) (lf 8043555114444149587984) (lf 110511187435657) (lf 110511187435657)) (node (lf 846773498580074636) (lf 88520081457164) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535523139655) (lf 8560027918612425900046) (lf 44535523139655) (lf 44535523139655)) (lf 1117027413064843444)) (node (node (lf 113811198697607) (lf 9298086840443081441308) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416639143) (lf 909817295487451172) (lf 12416639143) (lf 12416639143)) (node (lf 14832804037) (lf 891806189405683734) (lf 14832804037) (lf 14832804037)) (lf 9445881521099733975230)) (node (node (lf 14698373259) (lf 9150503889449974857772) (lf 14698373259) (lf 14698373259)) (node (lf 17114325175) (lf 1157560358258262098) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 7748398214159633039398) (lf 6241755165) (lf 6241755165)) (lf 3359023)) (node (node (lf 1384489) (lf 9372026963314640552008) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 9224317867551502254088) (lf 57729259987013) (lf 57729259987013)) (node (lf 581671) (lf 9076707919149887209540) (lf 581671) (lf 581671)) (lf 3228023))) (node (node (node (lf 1400971) (lf 9372080975723843518480) (lf 1400971) (lf 1400971)) (node (lf 11745419407) (lf 1157559254048997388) (lf 11745419407) (lf 11745419407)) (node (lf 13893165199) (lf 8560054940210190172174) (lf 13893165199) (lf 13893165199)) (lf 139654621749430)) (node (node (lf 114908697059469) (lf 7896125284738862252062) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622839) (lf 945847192018108454) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 1107994367903711254) (lf 135804653068487) (lf 135804653068487)) (lf 3514795)) (node (node (lf 14832345229) (lf 9298239971626505338924) (lf 14832345229) (lf 14832345229)) (node (lf 1515697) (lf 7453124191697502322696) (lf 1515697) (lf 1515697)) (node (lf 8523604047) (lf 9076689888258703278118) (lf 8523604047) (lf 8523604047)) (lf 3260741)) (node (node (lf 128105521160359) (lf 9150666037728258162766) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035269) (lf 7231862344203410636812) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621449416) (lf 9002956972751445442630) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3506557)))) (node (node (node (node (lf 1351813) (lf 6198790635077291409424) (lf 1351813) (lf 1351813)) (node (lf 102816082649227) (lf 9298276037806919712880) (lf 102816082649227) (lf 102816082649227)) (node (lf 113813212455051) (lf 7453376395475658784780) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175161519) (lf 9224480037820018114642) (lf 16175161519) (lf 16175161519))) (node (node (lf 95118293082253) (lf 9371720692151699734552) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879653521) (lf 1098966829294845966) (lf 11879653521) (lf 11879653521)) (node (lf 14027399313) (lf 8560235084195285319694) (lf 14027399313) (lf 14027399313)) (lf 69827377979451)) (node (node (lf 98966516727940) (lf 9298077839840896450600) (lf 98966516727940) (lf 98966516727940)) (node (lf 2056379) (lf 909834887673495620) (lf 2056379) (lf 2056379)) (node (lf 16711885001) (lf 7305676355290286866468) (lf 16711885001) (lf 16711885001)) (lf 3490073)) (node (node (lf 29140078370853) (lf 9150512902146787754038) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 8560027915313891016712) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105567) (lf 7453376411968333201450) (lf 2105567) (lf 2105567)) (lf 3391829))) (node (node (node (lf 1188989886728896521) (lf 7526983229984559317008) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 97318390292645) (lf 1157532865501102088) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849541) (lf 891790796242731022) (lf 121509793849541) (lf 121509793849541)) (lf 68727597867061)) (node (node (lf 43433863667727) (lf 7600833263271384809500) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685058213) (lf 127554154201110) (lf 12685058213) (lf 12685058213)) (node (lf 12544308438262711230532) (lf 1107975676205760534) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 114852675792889672658288700)) (node (node (lf 10330573028833030774806) (lf 9297969755648862617644) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16980091037) (lf 1157559257941311558) (lf 16980091037) (lf 16980091037)) (node (lf 14967070931) (lf 8560199067492894195748) (lf 14967070931) (lf 14967070931)) (lf 3211559)) (node (node (lf 1026919682631049348) (lf 9150503904843137646664) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118211393167559) (lf 7453376393276635529224) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443580645) (lf 9076843012845057409066) (lf 16443580645) (lf 16443580645)) (lf 3285391))) (node (node (node (lf 7379382255801213173892) (lf 7527055287578597376016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11142112670088899641358) (lf 1157516373094875148) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912858300615) (lf 6272640660667535507470) (lf 114912858300615) (lf 114912858300615)) (lf 8523817079)) (node (node (lf 7600842271574581174410) (lf 9372080982320913285148) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16577454263) (lf 1044925284308811812) (lf 16577454263) (lf 16577454263)) (node (lf 52232641470535) (lf 1107978974740693014) (lf 52232641470535) (lf 52232641470535)) (lf 1056889)) (node (node (lf 119859250954378) (lf 9298086849239174463532) (lf 119859250954378) (lf 119859250954378)) (node (lf 516157) (lf 1157560359734657128) (lf 516157) (lf 516157)) (node (lf 16980353243) (lf 9224137740059081523238) (lf 16980353243) (lf 16980353243)) (lf 3473723)) (node (node (lf 26940786647049) (lf 8855401037858544992332) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259970569) (lf 7305550241306580729868) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161833) (lf 9224317900536851087428) (lf 7584161833) (lf 7584161833)) (lf 3424633))) (node (node (node (lf 24740957921293) (lf 7526974227183351070744) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719401) (lf 88520215674894) (lf 3288719401) (lf 3288719401)) (node (lf 5436465229) (lf 7305793436785970806798) (lf 5436465229) (lf 5436465229)) (lf 2039929)) (node (node (lf 114910844559501) (lf 9371900839435329765406) (lf 114910844559501) (lf 114910844559501)) (node (lf 12416524441) (lf 1157559255793827878) (lf 12416524441) (lf 12416524441)) (node (lf 1108004270019068102) (lf 1107996566926999574) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3178765)) (node (node (lf 52228882882575) (lf 9372080991117006307372) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105521) (lf 9224011622776840503304) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 9002920926362240368678) (lf 14967070927) (lf 14967070927)) (lf 3211591)) (node (node (lf 128104447385737) (lf 9372081009808703979598) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 6272640659568023879692) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621220008) (lf 9076843028238220197958) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3506559))))) (node (node (node (node (node (lf 1138823) (lf 1144021519950659638) (lf 1138823) (lf 1138823)) (node (lf 8560081976655523119240) (lf 9298276022413756923988) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560226109437932765320) (lf 8560036924712169029644) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846250155) (lf 9076743951245441122378) (lf 16846250155) (lf 16846250155))) (node (node (lf 1207006483456327693) (lf 6346391613663047041048) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 7583703085) (lf 1157516373229092878) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 7453376396575170412558) (lf 7583965257) (lf 7583965257)) (lf 113643749955258445145505848)) (node (node (lf 7674638256168252833928) (lf 7527046293573482151976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 67624193450027) (lf 1157533967294447658) (lf 67624193450027) (lf 67624193450027)) (node (lf 5973385289) (lf 1126035154961088534) (lf 5973385289) (lf 5973385289)) (lf 3293455)) (node (node (lf 999903581619609742) (lf 7527172400960118521908) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1663171) (lf 891787497707847688) (lf 1663171) (lf 1663171)) (node (lf 14967038111) (lf 9076743931454231822374) (lf 14967038111) (lf 14967038111)) (lf 3162443))) (node (node (node (lf 13355786375) (lf 5829873768000938803216) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064422538) (lf 141302814277665) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8634058123378647646346) (lf 8560199054298754662412) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 131957100495022)) (node (node (lf 112711552966797) (lf 9298077831044803428376) (lf 112711552966797) (lf 112711552966797)) (node (lf 12483739828) (lf 90170758299670) (lf 12483739828) (lf 12483739828)) (node (lf 6107619411) (lf 9076842997451894620174) (lf 6107619411) (lf 6107619411)) (lf 1702429936633724986)) (node (node (lf 2080579607) (lf 9298113868637915480104) (lf 2080579607) (lf 2080579607)) (node (lf 4094009373) (lf 1157552660737228868) (lf 4094009373) (lf 4094009373)) (node (lf 51133398278219) (lf 7305793448880598712356) (lf 51133398278219) (lf 51133398278219)) (lf 3490077)) (node (node (lf 99517413531813) (lf 9372026953419035902006) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377182341) (lf 7453232278088559411208) (lf 125908377182341) (lf 125908377182341)) (node (lf 1810593) (lf 9224263843047671382058) (lf 1810593) (lf 1810593)) (lf 3359067))) (node (node (node (lf 92919001325703) (lf 7895963147455695224848) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318390243469) (lf 1157540562082611208) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769924) (lf 1125977980355657742) (lf 990906280989769924) (lf 990906280989769924)) (lf 1675405039931916340)) (node (node (lf 87420906365063) (lf 9371765730346996776988) (lf 87420906365063) (lf 87420906365063)) (node (lf 2007221) (lf 141304022384662) (lf 2007221) (lf 2007221)) (node (lf 134705007206611) (lf 909818389160312854) (lf 134705007206611) (lf 134705007206611)) (lf 1153060609204125884)) (node (node (lf 12550660253) (lf 9150485875051465343020) (lf 12550660253) (lf 12550660253)) (node (lf 8523341855) (lf 1157552661139882058) (lf 8523341855) (lf 8523341855)) (node (lf 16846119123) (lf 9076743930354720194596) (lf 16846119123) (lf 16846119123)) (lf 3522857)) (node (node (lf 96218610196615) (lf 7896161336625625464904) (lf 96218610196615) (lf 96218610196615)) (node (lf 7896134315035445444742) (lf 9224263824355973709832) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15369543845) (lf 7748524331441874059332) (lf 15369543845) (lf 15369543845)) (lf 3506545))) (node (node (node (lf 9597722763) (lf 7527172381168909221904) (lf 9597722763) (lf 9597722763)) (node (lf 11879702671) (lf 1157533965281181708) (lf 11879702671) (lf 11879702671)) (node (lf 122609439695047) (lf 8560036925811680657422) (lf 122609439695047) (lf 122609439695047)) (lf 69826975031351)) (node (node (lf 44531361898509) (lf 9371720695450234617886) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639541) (lf 1157562554194542628) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215052822) (lf 1098986069003108374) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2105585)) (node (node (lf 1279072875734892573) (lf 9371900847131911159852) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1564849) (lf 630578716099051528) (lf 1564849) (lf 1564849)) (node (lf 16980353229) (lf 9002893904764476096550) (lf 16980353229) (lf 16980353229)) (lf 3473729)) (node (node (lf 97318121824421) (lf 9298239989218691383372) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147973) (lf 882782497342144524) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 9224480030123436720196) (lf 66527500509225) (lf 66527500509225)) (lf 3187075)))) (node (node (node (node (lf 9463472261) (lf 981902379597906006) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 9298276023513268551766) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 7748398199865981878284) (lf 1663051) (lf 1663051)) (node (lf 7583932461) (lf 9224416983027188301898) (lf 7583932461) (lf 7583932461))) (node (node (lf 112709673787531) (lf 7600770210677578252312) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879702701) (lf 891801246435426318) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 9076689875064563744782) (lf 14027448521) (lf 14027448521)) (lf 136905775456441)) (node (node (lf 12147957893) (lf 9150404808059149271080) (lf 12147957893) (lf 12147957893)) (node (lf 16845873339) (lf 1157540564364312618) (lf 16845873339) (lf 16845873339)) (node (lf 14564384981) (lf 7453232293481722200100) (lf 14564384981) (lf 14564384981)) (lf 3457297)) (node (node (lf 270361) (lf 9372026952319524274228) (lf 270361) (lf 270361)) (node (lf 1459212463857270853) (lf 1107960283042856968) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778329) (lf 9224416963235979001894) (lf 778329) (lf 778329)) (lf 3293515))) (node (node (node (lf 891803995215036551) (lf 7379400270195359711248) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 3020251173) (lf 141296371154952) (lf 3020251173) (lf 3020251173)) (node (lf 5167996997) (lf 9003056020057410568204) (lf 5167996997) (lf 5167996997)) (lf 13577380161131920359472)) (node (node (lf 7527046286980976582794) (lf 9372080980121890029592) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1482805) (lf 107762944606230) (lf 1482805) (lf 1482805)) (node (lf 117661972979906) (lf 747687700647411734) (lf 117661972979906) (lf 117661972979906)) (lf 1144052860663447770)) (node (node (lf 47830836387863) (lf 9298239969427482083368) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107357) (lf 909835987185123398) (lf 12685107357) (lf 12685107357)) (node (lf 12765696389844770185298) (lf 7453376408669798318116) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3178789)) (node (node (lf 125906229469349) (lf 9298077849736501100602) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 7305676339897124077576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2105553) (lf 9076707904856236048426) (lf 2105553) (lf 2105553)) (lf 3490145))) (node (node (node (lf 110510650499205) (lf 7527046280379342618640) (lf 110510650499205) (lf 110510650499205)) (node (lf 792728653582860428) (lf 1157560353292206088) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990904631520952460) (lf 7305649321597894688782) (lf 990904631520952460) (lf 990904631520952460)) (lf 1135043461982748884)) (node (node (lf 113811198697611) (lf 9371864809538799108124) (lf 113811198697611) (lf 113811198697611)) (node (lf 16443154597) (lf 882795697723179044) (lf 16443154597) (lf 16443154597)) (node (lf 16443416787) (lf 1107976775717404694) (lf 16443416787) (lf 16443416787)) (lf 17114816735)) (node (node (lf 14698373277) (lf 7896125292435443646508) (lf 14698373277) (lf 14698373277)) (node (lf 17114325179) (lf 1157552661676752978) (lf 17114325179) (lf 17114325179)) (node (lf 6241869853) (lf 7231889380094826070054) (lf 6241869853) (lf 6241869853)) (lf 3260715)) (node (node (lf 95668787273862) (lf 9150548940839411433544) (lf 95668787273862) (lf 95668787273862)) (node (lf 1646665) (lf 8560235080896750436360) (lf 1646665) (lf 1646665)) (node (lf 860199) (lf 9224263857341322543172) (lf 860199) (lf 860199)) (lf 3277173))) (node (node (node (lf 1171595) (lf 9150503874056812068880) (lf 1171595) (lf 1171595)) (node (lf 12819226795) (lf 1157540562351046668) (lf 12819226795) (lf 12819226795)) (node (lf 13893197967) (lf 7305676343195658960910) (lf 13893197967) (lf 13893197967)) (lf 136905775308983)) (node (node (lf 82209907429036952849055752) (lf 9150485867354883948574) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 1157533967026012198) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631495) (lf 945864778902454294) (lf 122609976631495) (lf 122609976631495)) (lf 3416479)) (node (node (lf 1548445) (lf 9371909854331165917228) (lf 1548445) (lf 1548445)) (node (lf 1548465) (lf 9224002615577585745928) (lf 1548465) (lf 1548465)) (node (lf 6376087631) (lf 7748524314949199642662) (lf 6376087631) (lf 6376087631)) (lf 3178821)) (node (node (lf 97318121824393) (lf 9372081008709192351820) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906183) (lf 1107962482066112524) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835899561) (lf 9076707920249398837318) (lf 136904835899561) (lf 136904835899561)) (lf 3309947)))) (node (node (node (node (lf 1155205) (lf 1144052856904466556) (lf 1155205) (lf 1155205)) (node (lf 163831125229611) (lf 9372026973210245202010) (lf 163831125229611) (lf 163831125229611)) (node (lf 181425459003467) (lf 7748515293456293724172) (lf 181425459003467) (lf 181425459003467)) (node (lf 200118633070636) (lf 9076843034835289964626) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 86321394720901) (lf 6420223625954293252120) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879686313) (lf 945844441963970574) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 9002920913168100835342) (lf 16174948557) (lf 16174948557)) (lf 9445854496202495295672)) (node (node (lf 14295474309) (lf 7896107275837910876200) (lf 14295474309) (lf 14295474309)) (node (lf 16845889723) (lf 1157562554597195818) (lf 16845889723) (lf 16845889723)) (node (lf 14564368585) (lf 9076545771971115532324) (lf 14564368585) (lf 14564368585)) (lf 3408153)) (node (node (lf 1319065) (lf 9371846809433940754486) (lf 1319065) (lf 1319065)) (node (lf 117111747322053) (lf 7231862342004387381256) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827037) (lf 7748515309948968140842) (lf 1827037) (lf 1827037)) (lf 3227987))) (node (node (node (lf 40134926016521) (lf 9371648630159615164432) (lf 40134926016521) (lf 40134926016521)) (node (lf 4094009381) (lf 1157516372826439688) (lf 4094009381) (lf 4094009381)) (node (lf 5167947789) (lf 747675606019391502) (lf 5167947789) (lf 5167947789)) (lf 1153054011328954544)) (node (node (lf 25840603766799) (lf 7895918118056491204636) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622757) (lf 141300800765974) (lf 12416622757) (lf 12416622757)) (node (lf 64327135158341) (lf 909817289648668694) (lf 64327135158341) (lf 64327135158341)) (lf 2072701)) (node (node (lf 47832447049751) (lf 7527055302971760164908) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091061) (lf 945864782056669254) (lf 16980091061) (lf 16980091061)) (node (lf 14832853195) (lf 9076689887159191650340) (lf 14832853195) (lf 14832853195)) (lf 3309861)) (node (node (lf 1026919682631073957) (lf 9372026955618059157562) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5839069255) (lf 7305793433487435923464) (lf 5839069255) (lf 5839069255)) (node (lf 1876163) (lf 9076743933653255077930) (lf 1876163) (lf 1876163)) (lf 3244397))) (node (node (node (lf 110512261177481) (lf 8855211853688846254096) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 141296639590412) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 9002749776382260445198) (lf 43435743043599) (lf 43435743043599)) (lf 1135041811574325428)) (node (node (lf 6420178585566483398790) (lf 9371873816738053865500) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16577405111) (lf 1157536165915082788) (lf 16577405111) (lf 16577405111)) (node (lf 16443416773) (lf 909820588183601174) (lf 16443416773) (lf 16443416773)) (lf 2105473)) (node (node (lf 102265185861770) (lf 9298077842039919706156) (lf 102265185861770) (lf 102265185861770)) (node (lf 12819226783) (lf 1126015366369067090) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 8560054953404329705510) (lf 8389369885) (lf 8389369885)) (lf 3391797)) (node (node (lf 22542605918217) (lf 9298276015816687157320) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 9076842994153359736840) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 8560235113882099269700) (lf 1908841) (lf 1908841)) (lf 3252619))) (node (node (node (lf 1663115) (lf 5829873772398985314328) (lf 1663115) (lf 1663115)) (node (lf 12819226767) (lf 1157560353560641548) (lf 12819226767) (lf 12819226767)) (node (lf 14966972559) (lf 9002776797980024717326) (lf 14966972559) (lf 14966972559)) (lf 1144050661371592886)) (node (node (lf 114908697059465) (lf 9298077834343338311710) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416622761) (lf 1157540564095877158) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 1126008766681628694) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3547567)) (node (node (lf 14832345229) (lf 9372026947921477763116) (lf 14832345229) (lf 14832345229)) (node (lf 1515681) (lf 7748272096877392019464) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 9224263840848648126502) (lf 6375989279) (lf 6375989279)) (lf 3293509)) (node (node (lf 128104447402121) (lf 9372026966613175435342) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455598217) (lf 7305649320498383061004) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117024664621449384) (lf 9076743949046417866822) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3359103)))) (node (node (node (node (lf 1613957) (lf 6346364587667236257808) (lf 1613957) (lf 1613957)) (node (lf 837765199746654346) (lf 9372063014101892137072) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 129207314784459) (lf 7748524300655548481548) (lf 129207314784459) (lf 129207314784459)) (node (lf 16174932143) (lf 9224471042715391262824) (lf 16174932143) (lf 16174932143))) (node (node (lf 112710479126669) (lf 7600842268271616311320) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686377) (lf 1157559254183215118) (lf 16174686377) (lf 16174686377)) (node (lf 16174948497) (lf 9002956941965119864846) (lf 16174948497) (lf 16174948497)) (lf 68727731871803)) (node (node (lf 116558702772356) (lf 9371864816135868874792) (lf 116558702772356) (lf 116558702772356)) (node (lf 16845856939) (lf 1157536168062566468) (lf 16845856939) (lf 16845856939)) (node (lf 14564270233) (lf 7453250307880231714852) (lf 14564270233) (lf 14564270233)) (lf 3375389)) (node (node (lf 1315079681447624741) (lf 9371900852629469298742) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117111478853765) (lf 9076536749378697986056) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826977) (lf 7748524317148222898218) (lf 1826977) (lf 1826977)) (lf 3424597))) (node (node (node (lf 1188989886728962057) (lf 7895918111459421437968) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 97318390292621) (lf 1157533965012746248) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 909805195020648462) (lf 112713566560397) (lf 112713566560397)) (lf 66528305913909)) (node (node (lf 1215997190170869775) (lf 9297933718055750565916) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1548469) (lf 141302814277654) (lf 1548469) (lf 1548469)) (node (lf 119311307530437) (lf 1125990074983677974) (lf 119311307530437) (lf 119311307530437)) (lf 1153060609606975708)) (node (node (lf 84628054252200188107210760) (lf 9371756731943835041836) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341807) (lf 1157560357452955718) (lf 4228341807) (lf 4228341807)) (node (lf 14967070923) (lf 9002920925262728740900) (lf 14967070923) (lf 14967070923)) (lf 3309863)) (node (node (lf 1368103) (lf 9298077857433082495048) (lf 1368103) (lf 1368103)) (node (lf 113812943986823) (lf 7748524298456525225992) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638241477) (lf 9224416965435002257450) (lf 15638241477) (lf 15638241477)) (lf 3375473))) (node (node (node (lf 7379454313395251101828) (lf 7527091316375616405520) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318524510375) (lf 765700456734605324) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448523) (lf 7231871352502177021966) (lf 14027448523) (lf 14027448523)) (lf 69827109511255)) (node (node (lf 7600842271574581174406) (lf 6346436652957855711262) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16577388711) (lf 1157552658589745188) (lf 16577388711) (lf 16577388711)) (node (lf 65426781003847) (lf 1125993373518610454) (lf 65426781003847) (lf 65426781003847)) (lf 1056881)) (node (node (lf 119859250970762) (lf 9371873825534146887724) (lf 119859250970762) (lf 119859250970762)) (node (lf 466993) (lf 1157562558757945448) (lf 466993) (lf 466993)) (node (lf 14832853149) (lf 7305793449980110340134) (lf 14832853149) (lf 14832853149)) (lf 3350935)) (node (node (lf 57727112224777) (lf 8855419052257054507084) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 7748272099076415275020) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8121032777) (lf 9003056050843736145988) (lf 8121032777) (lf 8121032777)) (lf 3449251))) (node (node (node (lf 42333143965709) (lf 7600761203478323494936) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719377) (lf 141296773808142) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 7453367389375915655182) (lf 5436465225) (lf 5436465225)) (lf 66528440393833)) (node (node (lf 6493974569610265067656) (lf 8043744273325080887326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16711622825) (lf 1157560355305472038) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568621101254) (lf 1099005860212703254) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3244301)) (node (node (lf 10551960982613844549654) (lf 9298113871936450363438) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 2105505) (lf 738665108095549448) (lf 2105505) (lf 2105505)) (node (lf 17114587355) (lf 9076707902657212792870) (lf 17114587355) (lf 17114587355)) (lf 3424585)) (node (node (lf 128104984289417) (lf 9298122900026426048596) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035209) (lf 7231871351402665394188) (lf 128107132035209) (lf 128107132035209)) (node (lf 2056427) (lf 9224416980828165046342) (lf 2056427) (lf 2056427)) (lf 954870333050617872))))))
set_option maxRecDepth 524288 in
private def p32022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec3068941014202940538865118e3c6417582ed1222228c00680471d310e6e37086e7134e1b8c4d5839b1e25196637286e30b86193a1cdc6e10dce269c1cd89110cb200c437189ab0b560de430689411e1e21940198f22934716f437286e30c9d140e00b800c8737196401886e10dca26a437389a70dc626ac40385af0b5616941bc860d1e36250478788650736111c228840d080a01b403d80a5014e175c46385031e2a18f44c28ea51dd5140e37086e51352201c28189a30782003278ac6e30dc226ac194855703221b944d486d71e293c6637186e113560ca42ab81910dca26a436b863b0a123c563448f250fb50e6e37086e313563c6c37289a90dae0e2c1cb899f0c7614242a8839b0bae1a243ed86ef0f3a12f21cdc6e30dc226ac1cd86e7134e1964018860d1282201c2d785ab06fa0de41b9840b041600b40e9826d1e42094232cc6e10dca26a437389a70dc626ac2d785ab06fa0de478a85d70bc6244478c840d041a183430585c7128226640d38397130a196431e8a4c9e331b8437389a70dc626ac78986e10dce269c37289a91e2a178c488805710ca0164451805100963c6440385af0b4a3c9c796c44d1e5701dc0064f29834e0952793c6e10dce269c245818f100e01ec077870b0dde1c8478f88c70126003278fc6e30dc226ac2ab8169865205a278ac6e10dce269c37189ab0b5e1694306860b1282266478d8f1f1e2a114403d80a1014e21944638191051a155c1948f110e163c96377872102d53c6e37086e5135216ac1bc82ed1e363c8e74c88a29e4302540064f1f8dc21b944d4899f0dc626ac31d8f1f149629342de864e9e3f1b8437289a9133e142437189ab0c761b5c34487e10de61d143ee86f10e1a1b9c4d3860b133218344a085af0b4a0df41b98f191e22114412a839907fa066c5ad81e50cb2069c4884f1180f6028443281911e213c761c9876f0ef53c6e17582ed122201644514f1985160a34488805710c93c5e2d583791d313c5637086e7134e1b8c4d583971e27182c4cc4f11891603ba3f8c7f30fe13c3e2d7837f06fa02840834eb989763ae43ed4f0d9e160e52374c6e90e5e06921c6c38d1e171de4784ce6b03493c1e39b8e778f521dda39cc7391cee0e52782c04b00a20032726c5b51c993c0e2ab816a9e030c741564eff8b8a393277ec31d02ad3bee37286e10ce53be6034800c9c9310c472449078bc6241a77bc5af0b56006c007840c9deb151c3574ef386fa0dac016802b04f13bc6037800c9ddf1b9c37085b50c453bb637085890b653bae14b81a704053ba636e85030ada16521e6c38507993b6624a8ed89d773aec0b54ec18b3a1b847604ee7891e003476183830809052e0a5800c9dcb16fc1d84ee380d202b276bc1950abe3b5a770c75705691d863b085749dbf0654197834907013b762e081ba911302ec05c88889db70a3c1284ed9872e101276bc57d0b653b161c1848f0afa3b3c76285b30836145c1d846378dce126c31b4ed5838e080a532ca6314ca0e02769c59d0b3e0e02768c6e70c6d3b3e2ac855b07613b3620d8478913f180c312488f911e02dc44f4ec5891e3b142d94ecb88361132764c007001601dc1e584789d8f0e0c1d747618ec20d82762c3e508f13b0e1c283bf00193b0623c86010c493afe03480a89d7b1bdc3d94ebb8b2a1c843f987aa9d731fcc3ce47af8dea1ebc2ca4eb78b3211e275ac3bf005d1d863b087f78ff21fda759c5a108193ac62df83ae9d5f0c5c16d82ac95cf296c52c838095cb2b9457383809d5b065c74c85ab07013aae0b582b50e461f7c3ac4ea986660a5c1c04aeb8a2e12541cb840c910b064c0cb888495d32ba457583809d4f0bcc08e4ea5805a0032746c3831d193a8e31986269d43146c74c4e9f8586047274ec4151c8b391410a4e9b832e147c0a24e99832e0512382c7050fd21e2274bc7a90fdd3a461948e909d2b180c2dd46d98c0e1b623adc7f90eb51b6618d82268d9717fc2dd43c5870a0f122bac6d90aea1b2a749c6d90d953a4636d855706c205ac3b18e8f8fe61c823b3c6df0c5e0d843e187c50ecd3a0674087869d1b133425847eb8fae1faa745c38307ce0f12744c5c50b753a1e3df87f90f253a163a487b58fce1ed2741c7491d031ba43da86189cff0b3c0de474d86fa0dcc010801b04a91bae375874c9cfb096c10b4e7b858606ea505c0671cb51d4e37386e514151bb637687529cf31d4c1c88e778dda1de273ac4191ce7391410b4e718fd21c12737c01d0019269637386e50bca179c4d24a0b8bca179c5054e6d802a38ca3c5c7d70f1539ae37687389cd31b9437182c70ca1399e11781a51ccb39543a44e638ede1e52730c11b00191e6e3d4879a8f331ef43cc4e5f87ce17d272ecb61096e2cb272dc01b0019396600e81249caf132c3274e558fce1cba37ec7e70df9394e02281049ca303c40118e4f80ce036a4fdc66313f5393637286e3058a1942725c42f1c93105c723ce39072139163a88e438f521e3a720c0671c7f00ac0064e3d885e38ee20b83951c731e1c3b7c7e70edd38de37286e109e619ca71ac0671c67008c0064e3180ce0032717c42f072938b611781a48efb1fa43be474d8e9a0852715c7d70e9938a627c86728e7b1fa439e4e278dce1b8413686249c4b0b7c33a4e23890e0a2c2f2862e9c430df41bc81c50409) (ReplayFast.packedGroup 6 0x17143284ea58fba0f747524f3593d23ccc2d585af080a202c51e8b1b164e0f647814f338b7a2662781c6e70dc61b844ed860b13a927a637286e313d216f4328880b1c9a0e144e082cf1e5e005c40349c18dce1b8c37089c11e062882797c37d06e609544e08f0e9e47005c78dc06d00193b86783839293d339344058f1713d1201e403800c9d57179c4984e898b8a06ea4f4c38506fa0de41b989e9041a0b3c00e85c5037a003408e809100ea09424f4c5af0b56103437286e30dc227b43058a2313b622bc49a85e113d1393600486591e363c8c7708f271d56202c1be83791e5e08347268e889e632cb42178b4a9e5f16bc2d5840d0c1627b248dc5e312353c9e37286e3021a042c3294f25806e292a791c9a31dc13aae37186e10b5e16ac1bf837d06f23aac01581051d3221d445789a30dc61b843728a230dce28842d785ab081a276c2f0803514953aae37186e10dca288c3738a210b5e16ac20289a31d56276a78dc025004e3c4a78ac4ff1e213c4e37286e30dc216ac2ce837906d60b1c154865305c2133c7144f118dca1b8c3708a230cc62842787c6e30dc21b9c510837d06e60954781c60f12f93b860008ee1058e0492770c0010dca1b842d5859d06f20dac26782c7023a3b8478b802709f219cc17082a893831b9c37089c09dc30df41bc837306d600947564eab8bc21f745938ea587ae2cea4f6c6e70dca17f43708a1f115a24c44ea85e713d300e452549c18c1626a63088976934716f437286e31346046432849998dce1b942d785ab080a17d232cc4d70cb1265e48f839093170ff41d64959872a247e78381a291f31b9c37281f70bed06ce1be81b30dc21b8c4f786e713d20dcc12a89a8901706cc78a88070dc2202c1b9837d04aa005c006824d0b3a0dfc1b5816d063202ac0ab80c7030d233e0198a4a9153003c00641b38dc21b8c4f786e713d226a477f88cf03661b9437089ed0dce27a4454891f0bc6202c37189ef11f2256435c86cb16bd256637288cf03661b9c45485f691f3233c0d986e50dc227b437389e91152247c2f185f716b5233e37286e113da1b9c4f488a9123e178c4cb80190dc627bc4c581bb0c7a17142e08b5a9153066c37086e513da1b8c4f786e713d21b5c45489c10a1617843068959034e262c31e832505ce1a244cc87da91531b8437189ef0dce27a478786e1119e0164454805710e21b944f686e313de18f447c48cf8dc21b944f686e313de1b9c4f48f11132e006403d819b0dca1b844f686e313de16bc1bf837d1d4a21c408280671dc2233c05885570652069c4c582e7031a3aaa770c9970dc21b8c4f786e713d202744d44ea58dc21b8c4f786e713d23a943708191132e01ec0cd86e513da1b8c4f7898b064a0b9c15a87590de21c8c0b68f03119d26663778ee091f31b9437089ed0a1a0b9c37189ef064a1b9c4f4848b051a06444cb807b03361b5c2ce837f06d60ad43ab86ef0e161c5c3b180eb027a0d8405a817b030e23e24cbc19b0dca1b844f686e713d20df41b989970bc2178c4e0891f133221c478981911e2a09440d3898b0dca1b844f682e70dc627bc19286e713d2178c48f85e113820ad43ab86ef0e2e3c6c018805911523c7e28681409e37175c1be83790416389e3018e269e3300b41054f158dc21b9c4f486e3135227ba789c6e10dca27b437389e9132e178c48f86e313de3c4631e8f0f9d4a262a4ccc5af06fe0df402b8106932f265c2e086e50dce17dc370899913161b8c4f786e713d23a960d389a98c1a25624d3c5c10dce1b940f685f693331b9437182af132e1704328837306fa1b8437389e90dc627bc306895904a21b944f6863d132e29d42e086e70dca1b842d7837f06fa17dc0fe8107149a21c40728a9f0c0609c4312499786e60df437086e713d21b8c4f7860d12b2094477f8b5b0d722d7c30389858dc61b844a0c31b0d612446014800c918f0e44451cf0703411fce39087f30e2d219637987c2900f0df41b9825500d609323eeca3f147a0f54525439b8042005410640a58dce1b8c37089ab134e250437086e7134e1b8c4d58f130dc20294451818f0dce269c403839b00f6029c05088c710ca0a34788870b0dde1c8478f439b900e1b8437289a90dc626ac3ee863d130a029445182ed0dce269c1cd89970bc2142c24385af0b4a0df41b9845104aa0e2c0cd81a707c224443c2828b03ca1bde37b87468fbb1b8437289a9014a228c17686e7134e0e6c4cb85e10a16121c37189ab0dae16bc2d286890c161f844cc86f30f02201c1f087dd07161142403c6e1014a228c1cd8997006200d47878864814b029437086e7134e1b944d4839b132e178428586e313561b5c1be83731d4a3c54089810d130a231c19282e70d12201c3ed82550dde066c7704f15814a1b8437289a90dc626ac31e811313093a9637086e7134e1b8c4a089aa933f07f40dc47dd80f61b8437389a70dca26a41cd89970bc2142c24386d705da1a243ee86f1100e063c38688c7013a219414680ee900f01ec37086e7134e1b944d4839b132e178428586e313563c54305886501422662052c6e10dce269c37289a90736265c2f086e31356201c4cf863b014a3a943a689418c1a2502752c3af1d62170c5ad40a58dc61b844d586e51352267c37389a70736265c2f088070b5e16ac2d283790c162664223845100da)) (q (ReplayFast.packedGroup 6 0x163c2b785710ada27dc4808a0d030e034c23584ff0cb605740068e2500223ab4456834505da175c34386750fb60a94377898f0eae18f415946f98a4a01dc0b0815d0a4a01dc0b081590632103c4bb86e30dc21b9c51083290aae063404888150b5e16940b3871f0df21e9c29684a10512003400e801f08a2295a144c59d06d60dfc0c386e70dca1b842d58f39005600a445684f90ce60a227a6c01f0019295e1b9837d049626da4bbc09114ae1b84373809106e60df47a6825512ee08e45544f5b80e200327acc5af0b4a0df41b9807500ee3d5e1288f55889a26da7a6c19b1e9a1bbc3ab86e30dc21b9c51083290dca287c15a82c3131d3d4e039800c856b18f417382b482d31b8437385af06fa0dfc048810710e61e7439086e31442155c0c686e5143e169431d850902d212f403f838b08a206ca7a6c6e10dce06343728a1f0e2e3d34456850d05da04f27a6c6e10dce3d344c781e1058e2b02331ca0d0cc602927a6c6e30dc21b9c51086e5143e18f415780910b5e169456086530cb23b5626b84509c4b1b943708e249d77093405947458e361f143a249e9831e27a275cc6e30dc21b9c51085570aa2236c08c8a049caf1b943718e569d231f7c38c40cd8b5e0dfc1be80cd0209024604886e70dc22054726c0171df126de4e0880a935316fc2fa489f8dce1b8444f49a388ea18a23eec6e70dc216bc76086288f431b9c37286e106fa0de42fa85b50b823b5431247638dce1b841be836b038e09e430186228e17001c00086e70dc21b942ce837f06fa0de41b5802b005a061c1058203120217043b185f5141a3b0c09789f7017229fa0cec00700021b9c370859d06fe0dac761802b13ee28ac0c380b91201024637086e70dc6288404883290339024637086e70dc62884048855703391a160c7814101de1c643ef870c813b1b8c37086e714421b9450f8119131e18f445685ab0056008c0148ed9068a27544d180351499024637086e50dce287c04888ad05da143436b809d0056008c01483450bae1a1434386890cb618e4144870a8d0b1b843738091115a063c03d86e314421a143ed46f5940a04644c743458b5e16ac1be83790416102c4f642898dce1b842d5859d06f20dac27f82e1141a04c4052409d8dc21b943738a1f012222b4286818f00f61b5c2d785ab0b4a16741bf836b030e240414483450dea04bc506876308f213e44fb87a10956133450b8447101610443ee8a951d76270405c88db013a21ca3d0c00101221d060b6811e8deb1b8437286e7143e024445682ed0a1a063c03d86e3144204f438b86858dde1c840b4819c868b1b84373859d06d60dfc0c389010dca287c04888ad05da14340c786e314421d0421f8345141a04bc09e87170dde3d340ce43458dc21b9c2ce836b06fe061c48086e5143e024445682ed0a1a1b5c2d5876309f213fc250865b068a18e426786851d722812242c6f50f410d162ce85ab0dc21b9c04888ad06d60dfc0c389010ec613fc32d84f9000e1b9450f82ed0a1a063c03d86e31442205436b85af0e1604b40528345096226a476081cb005e00c40a08f470e2e18f424249a98dc21b9c40a860108511d8e37386e10b5e0dfc1be83c3004e0f044fb810513aa21cc01a80b914551d0637086e70b3a0dac1bf81871202001c04888ad102a1b941be83791c9a1c2c0978a0d0e82108c21283450b6a009c01683c113da17d41054741800e1b84373881507860d1430084268e171b8437286e7143e024445682ed0a1a063c03d86e314422b0409e863b0c7a1c5c5028485931e1bbc08c872102d2236a1a2c59d0b56151427c42898dc21b9c2ce836b06fe061c48085af0b5615c42bb8573142e27dc50683c309f2151423c42858b8217d20f0c6e30dc21b9c51086e5143e18ec31e8a050226263a048c37d06f20dcc1b58ead001e01ec37386e10dc6288440a86e5143e0244006804700923ce40208023126217f448d890110e60bac5138abf15360a240bd8e91033b05b446d409186fe1b8c37086e7144216741b58067030e24040ce88db012602444d4880a833b062c033806b006201ec37186e10dce28843728a1f0dae0df41b58557065205a439086ef0e821d8c2428977050a24c4175828306c20d141a18341130202944db8279037e0a940f0819d131d0a1637086e700b2014c4ea8873050a3d4a242c6e30dc21b9c5108557031601ec0b487210dde1c2c033806b00620df41b9836b011a0254439880b090a03bc13f8289130224c413c81eb04993d4e37386e10912063438585ab06f203bc01880351ea33a644564f4f8b5e169403b84489e9b16bc2d2872102d201ec2284f4b967a2b0437386e10b5616745a984f91e9313845064f4785da1a147a2c1410fc61ec438e4f4387aa2cb426f8b22922301cc4884f258bca3c927a0c6e70dc209d43124ea58cea2cfa3eec6e70dc2120c23e89f687b33a943ee8b1b07b22c9a79fc6e70dca07542f185fd16b53cf62fa804b0bed3aae161812292371b9c370891b0bc23aaa48dc6e70dc2246c4ea48cf8bc6233a79dc4b5023d1bce379870e9e7316ac2ce837f06f20dac74c8023030d3cd63fc872a9e0701e40064ee5803e3b924f4c1410fe605aa32cc6590b6e39a232cc6e50dc60b1c79b880b1382393432c89e90022201a4f4c80b13d23ccc79a8ea50b5616bc2028f029e6f) (ReplayFast.packedGroup 6 0x14b609784bd89fe284222cc6e50dce17d20cec875119e24d2046c00d011a023c0ce897c85130bac176893500b222ba0cec6e30dc2024430789ee812b1b8c37088170b5e169432c80951cd216d42e1819d1e46111a04ac0950dc61b841bf85af06fa0de400084bd08b200b401580270406041443a858f0b7a0a2222cc6e30dc216bc2d58e690b8616f420189db07b2009478941e19356060633b8130812b02540f08e6882c7004400640958cb21b8c3708817002e02540b1800c82cb16f42dd41638cb2058c37086e3014221d405388dd002e01ec40b837d06e6060420780910916064437186e10dca288c2d5859d1e72240c22c89fd0836286c2a7857102ca1c7c39487f90eda1e9c3d9852d1dd2128450883c309f11166048848b051a064405c857701d61c243fc879308b1060608e811f059e193412686090b75058e04886e10dc61964050887509160a3405388dd012a005c03d881706fe16741b586f10a061bd42de818106ba27f40b1818712050d7637386e50b5e167423c83bf0be906061bf85ab06f2008c01581451e66135c08f4163832202e42bb80eb0e121c3c3fc87c50e561c940c0835d02c51bd637186e10dca288c048837f0b5e16741be837906d6163c33180250046081423c8187126a27f448185e301722a6a378c6e50dc616bc2d282cf088e135c32946ef8f621a263e3862e8cc7024437186e10b5e16ac1be8379041a102c49a8f2513b5163e37186e10dca288c048837f0b560df41bc802d004e08140a28935119e22ba2b6c22f15bd12f62e28e7e875f0e1400a83e907590d162d28450856b170c72b41318dc61b84788813114210ace3d8872685131b9c37285f6826304c4562419d8b5e16940ce85ba83c30df41b985c504a906762e1845082d3095c314411b8b8616ea04ec09d106e020c42d409d80fe020446040918dce1b842d7837f06fa2054048811b11b6027400881691e4e19640ce8027001a01bc7a7810307d201720cec0910b4a1b8437381690cb2027400888150b5e3cb437086e50dce287c08d88db03c205a479388ad031e027401886d70a1a3d1c32d85ab0b3a0de41b5802505c213fc3314169813a0784048837f0dc21b9c2d7859d06fa0dac0b48007004600940138103153e3d2c0c38873120202e405b89f7130209e423c83190a8a057a0b4c0910dc21b9c04e8011102a04567ac800c813b07840488115013a29d208ac1690122169437186e50b5e045476a8652822b1b84373811b11b602442d281151e4e05a440a85af05123cb437086e7115a16bc1be837f0122041c439870b126227b4019819c85131b9c37080910b4a046c46d8119140a3ae408a86e5143e3c9c45682ed0a1a05a40f088150dae16bc2d584510716170c25e83af0f3a102c37785d70fb61a2208ac6e50dc6045408b8652813b05a437086e70b5e0df41bf8091020e21cc0f085a5149a039454f809d003e114204ec6e10dce16bc1be837f0122041c43981e1149a046c46d806f1e2e22b4019893102d220541bc800d00520274755820282d31b8437385af06fa0dfc048810710e607842d583790cb229340b4893100663d420f0c6e10dce046c46d86e314421b9450f863b0c7a1bd20d9c06f1c7d05a637086e70b5e0df41bf8091020e21cc4db86590dc628843728a1f0366263c31e8a4d14ea039454f809106e61b84373806f0cb229d4405881506fa095421b801d03562cac00683b1099a00ac7a5411b81221b8c37086e714421b9450f85af06fe0df41bc837306d605a40838ead10e622b408d880b00fe28a401989310cb229d431e898f138206ce1be83731e51046e2d2811b012216bc22641698dc21b9c01881b3140a078445686e31442155c19486e5143e14340b441e182361b8c37086e714420ca42ab818d01221b9450f85af0b4a0df41b98113131e059c39186f10eb20ad40cd82551ea906ce37086e50dce287c28486e3144218ec08d83290aae063404885af0b4a059c39186f10f3e12f41c584491016196421b8a7482d3063417681410fe6059a08dc6e10dca1b9c50f8169140a14243718a210c76046c03b83290aae06340b088150dae00440b3800d023e1c8402380490dde24c448d87db05d61a220b4c11b0dce1b841598a170a8a01dc4bb80910b5e16ac2d2816909b2114432c41698dce1b8440a85ab0b3a0dfc1b58015001a008c013818709f22404506812f115a078426b8f4a82371b9c3708169023628120b4c6e10dca1b9c50f837d06d60dcc1bc8ead115a0bb428685af06fe024408388730dc628841948557031a1b5c2d5863b02d2059c37787230e2e1f6c37881410d121e7c01a85d7097a27541c5840c82371b84373837d06d60dcc1bc89771d5a22b42d7837f0122041c43982b3142e151403b88150b56167408d800d068a06cc01989310e1613e41448a0d025e24020d9c6e10dce16bc1be837f0122041c43985ab1452067403f8ed903650d1637086e706fa0dac1b983791d5a22b42d7837f0122041c43985ab0b3a27544f680350e16291c27c8f49147d046e37086e706fa0dac1b9837912ee3ab445685af06fe024408388730566285c2a2811b13aa00d40848a4682371b9437185af0b5616941cf840d09b2046c2de8650856701dc37186e10dce28841948161102a1b9450f86d70b5616741bf837d06f20dcc1b585250df2))) (q (q (ReplayFast.packedGroup 6 0x13cc11b8a4d028a293c4578681028108de37186e10b3a0dac1bf81871206062c04680430dca288c40b80910dae0de400881f7001a201c170897d13560a1c171834306c2270411d8327046e27bc46e809314b50bae37186e10dca288c04886d70b56167427d865b0d0e0d7c31741e58dc61b844ed837f0b5e16ac1be83790062041443a8035028a22ba09eca9f153619fc551408d811a1b8437185af06fa0dfc0f2810510ea064400e80450766010c40b85ab0b3a0de41b58145030e22bc48180350066276c49a813d077a27f432c80b914fe04b44d581c5058609e4006821d055504f637186e10dca288c28682ed012a0de41b58a11025e15cc560813d0e2a1fe43d284e70cb619fc7888abf1356269c170408d83ca1b8c37086e514460dfc2d58379028a22bc28682ed01190a1626c84b71411023604886e10dc616bc1be837f03ca041443a848b051a1a1400e808c83cb066c37186e10dca288c0488031050a04fc1f0805700aa24d445785e305d607940c7850d0e8a05021f0c2850b2204fc018801d00861b8c37086e51446024443a83e10bc624d402c88af05da1434029868487c31b84371887503220a142c8813f0062066c3728a2301221b5c31787c30f921f143b6871b0e8e079449a8059115e0bb478f41e585d60792142c031008a0ecc37186e10dca288c04886d713b6121c2f0850b07be1e0c3d887c7050a21d4146862e850b0dfc2d7837d02061b8c370801d0086205c77c4045850a1b8437185af06fa0dfc022810510ea1b9c37284590cc616fc2fa86e70dc21b8c2d7837d06fe0114082887508b2198c14285bf0dca1a242fb85d707c20244245828d14461b5c2d5859d0fba389c31781c50f8626ac3e282e314ae1f8476c8a090a121a1c32d8f148d130a1437086e30b5e0df41bf8045020a21d433185bf0dce1b941bc8677840617da22cc6890dc21b8c2d7837d008a010c40b86e70b5616741b584590816269c3ee82790c06188c781847888b30f8437086e30b5e0df41bf8045020a21d43728a230122276c2f084591536292c0728a7288b30a142e38458850b0f8437086e30b5e011437386e50b56101433b89db050a0f62344c3e1003e007433bc5af0dc61b842d284511e1e27ba1f0c04305131b8c37088171c99045621f806d015503be286848b051a06442f0803501de0f84389876d0f09011637186e10dca288c0488031008a17842f189db126a04fc02c8057115e21d4176850d09161a1437086e301221b9451180450bc2276c2f1893500a20236021805380f61b8c37088170229011637186e10dca288c029828900a604fc02283fd0b221b84371808d10ea064401886770f621c4407786f10f921db43a3871d0dca288c344893500b23c7c45746f181221b5c317468980f61b8c37085af0b4a0df41b981e50336114412a89ef010225f233bc0530b2204fc04886d70d11164e17581e2811b014c02186e30dc2205c1bf85af06fa013c04681028b2300c437186e10dca288c048837f0b5e0df42c985910916120c43a89ef0206015c02a80a1013e01ec49a88af12fa2374175832713d101162d785ab00a6100c00a8044827f024437186e105160a3449a805710e9014e37186e113b600c41bf859d06d6061c4818053115e19dc09f8abe8cef1b8437180530086205c37386e50bfa07dc008805d001a16bc1be837f02061b9c370859d06d601b403584bd88f209e431440538dc61b842ce836b06fe061c4818043102e1b9c3728011008a17f40fb81fd00a621d400684bd0c9b2a0c02186e30dc2205c006880712fa08e41178a5300d62a2a25ec6e30dc216bc2ce837d06d602e405b89fd130611e403c8278808b1b8c370859d0086205c2d78a9b1676003403b864c80871b8c37086e51446024436b837f0b5616741b5804513b6121c2f0850b0cee00c401381871206010c59d8abf027e22bc020804710ea24d414682eb0c5e1f0c3e287e1097a1a1a09fc18b0dc61b843728a230a1602442f086d70b561674176812f142213fc32d8f450d0d010e37186e10b3a0dac1bf8677030e240c0c58027006202443728a23008a276c2f084870dce1b5c02185fd10ea011c14688af0c5e1b8c37086e514460bb428580910bc2121c36b85ab0b3a1f0c3e387c50f621f8438d87830d0e04fc1ef84bd8cb6139425e467781221b8c37086e5144601144ed85e106fe16bc2d5837d06f2041443a8145115e00d42968a4a8c9b2d1c23c845713f914b637386e50f4217f2022c6e70dc61b842d7859d008a21d432683bf08f214b433b8ec08a5b19341df80910dc21b8c022887509160a340c886e514461b5c1bf85ab0b3a0dac018804b0092061c49a88af1206178c175850d0c5e1f0c3e287e10e361a1c09f865b0a5919de02286e70dca16bc2d5837d06f20dac20584050b7e17dc0e3820304f219dc37886f50baa28dc0728a5c8deb28fc0728a668de300040038243087e02b233bca910baa2a1a32cc6e10dce18a2326c6e30dc227f4326804510ea1b9c1bf85ab0b3a0de41b58145030e22bc48180b9145600cc31487631269193604884810dc21b8c0228875051a06443728a230dae0dfc2ce836b0062012c0c389351206178c05c862f01da163e3e385778f621c42022c37f0b5e0df472940438dce1b941bf85af06fa041402280430bf915c6146848b01d5) (ReplayFast.packedGroup 6 0x190a2f2c8ef017221a21f0c6e707c217942f385e31385179637386e513ea17944e246638cc60d12344c54508511a163de87d88d031ef43f646638cce102232cc02700191936012800c8a5b14b44f943e18dce1b941f04459968211645b2462f96762d7426f8b4e8ae70c6415643458dca0d142b94591845e085222cc4df16b10d1637284590ea60d122b9c459139e178c48b450b8dce1b8c0488a150d3a26c2273c7e70e5e0682272c4e50a162cfa272c4e509cd14b64cd866113e1142e59c84e31565139626f84e51575116637384588a13114c0b444e796aa1384562445992521d4c4e6435f8dca1b84048891b06be17944ec44098dce1b9420489a51326178c4ca44098dce1b94486890f0bc2242a203c69d0d3639d21f0c923124a178448a435f8dca1b8448d8932868b1784495434396c22d5415a8b2c85d71b9c37286e30c22183c50e892f0bce274a173c6a10d3e00ca144c37906d60a22171c01903710a2617082ac850f1b8c40589af0d3626b2142c23314b908ee21a8a7a846f217443580bd107901964f189df0c1a2542031c0650002018a10fc299020507961c4815f0966161c0c341e1893e0a8408241a9880e16a4204419d891a3b320c0c4950ab616ca0a8c6df0c5d051610c8eda82830a64128413f802a16fc4c5413d8b2e166c22641118a22160c24785b2808b00440224053831a0c8c0b340458b4e165c1a6818702a238ca021c01d1db900d61c484cf096100ce02180330046044403886e30dc2205c0b140338dc21b8c2d7837d06fe04f4083887503221b9451185ab06f2051445782ed0a1a014c3ef87190066276c01a814080671b84371837f06f216ac0a288af00a61f7c38c85af06fa04f408388750dca288c28682ed0322011449a80330281011637086e30b5e04f402285ab080a010c015811100e2205c737837d00e20de41b9820304d60c6412a821e80a71b8437185af06fa0dfc09e810710ea0114048848b051a064402180b50b56169438680ed0ae200d401989db126a114420289ef136e00ac79781a900a504f6021811100e21b8c3708817002e003400b8111008a010c37186e10dce1b942d785ab06fa0de40158029080a276c1ec85fd040617041218131858606f2088c04500861b8c37085af0b560444011802b080a276c29683d882230a241be8373022209444db41118b5e0d14022c043003e0114033807100e616bc2d2837d06e63d5a022c6e30dc2205c006837f06f2010c2d58023028a00a402280950b7e1b9c372859d06fa0dac08882e10bee3bec10184f90586045e266812282231b84371837f06f2010c2d58023028a22bc02280950dca26ac0c086e50dc216ac2ce867509fd011637186e10dca288c40b80910b5e16ac0228111022e17842f189db126a3c1420541178222011437186e1102e007c00680430dc61b841bf85af0b560df41bc80230052292c205820b028a276c49a8039115d04460378042811b11341d5404580861b8c370881700563bc400a8021008901561358226808b010c37186e10dca288c40b809106fa0de41b9820d126a178c56f801f001a282c0388a7304962c44116897c80871b8c37086e5144602441be8379008a02340218055012a2a6c2f085e313b624d41f4820c812b1b9c372805987ce26a202ac043008a025437186e10dca288c1bf85af06fa015471b813d00b221d4082803107e608da02cc043011a016432684b5011a010c5418a8d0dc61b8400880170222045c5158a53115e237401a803300fa043e451839280b302540218a9f011a015402286e30dc21b94511881706fe16741be837906d6282431f8991095e061c53f890300b200440878a2b115e00d4019812d13b624d44d583bd0406071432c405980860234326405580862a3404a8a9f0dc61b842d585a5050a2a62021c04506fe16ac1bc804300aa0fcc0a280588217005c035800c80b31b8c37088af0dc21b8c2d7837d06fe0114021805507e6041443a859d06f20dac0c38903016e02e44c189fd077a284477d812f026228bc4d5803305c2071449a4057802e048a02ac043011a011437186e10dca288c048837f0b3a0df41bc836b00aa178c49a820d00ae016443a88af030e240c05b80b9130627f471083bd03c1015602186e30dc20dfc2d58379021622bc02a814482171b8c37086e51446143408540558086011437186e106fe16741b5801100aa21d40c38903017227f476180691eb1042e09f80310b22042a09fc08d0dc61b843728a2301220dfc2d7837d06f20414106819c82171b8c37086e514460bb451380910dae292c0a0813f0dde1c72021c04507661b8c37086e5144602444ed84870bc2142c0f283df0f021f1438d8237144e010c45782ed0281010e37086e30086264404886e51446276c2f081e5046e289c243850b008a0ecc1ef877f0fbe1eb436b837f0b3a0dac089810b030e2afc50488dd120605f42a985948087079404886e30dc21b9451189db0bc208dc525808d0022289c04a8b5b15be121c285804507660f7c3c187b10ed2010c40b86d706fe16bc2ce837d06d60b9c158800d030e2afc034890302f6040c1b0828d10e908de37286e7008a010c37186e1102e0f2c2fe809113b6121c511850b076617841ef87810f8a1c6c3c187b10f8e1da43f1809506fe16ac2ce837906d6061c481818b05d6)) (q (ReplayFast.packedGroup 6 0x13fa50fc01f0759286e299853b0b65285e1bd8371032a066475d4a118a2212ba506c5d10b9635c2505c4c9096128262ff85d31322358a502c563096127f62e985cb1ac927ee26284b093ef174c2e58d8293eb358c12d8c8090d310643cfc52509650c96192879f10d200b408485d1196927ce252839493e303cc05448698f3e0c944348109154e2aa44ea8f010f623abc16a82bf070127b6181815a93d30c743d449db821230d24ecc109196927462ff811a8fc7144c27d47c1821230f2192c79f10d227442e887c1064a002411785ff02ca275c21788370ee60e5408484b719e50c963cf822f10d227443f185d10f821f642eb8325085e275e0848ce093ab09944d2c1f1039d1f063cf886913a21f8c2eb822f005a26943ec8325882e149c145c22f0fb21054229881705a21a642ff88370e6606840d281d5039e095c10987490f6a185c30c862d05161204192868502a218f43e049a5885e10d43cf89d1134a042400b8be6934b00b41c28109001a01a45f347f382b206540ba85b28fc7138c26f822f0fe61f8c67089a50bfe20da3f1c7f309b608bc01687e307991fce21784e309be08bc3f98ce08e0f1c1c3a847e388a61f8a4e8c79f133621a24e7c02d133908c630b861304621af24e6c391138b02244e1c7030ef1121e19f8e550ede1ed40d281a10722185c19082e504fa121c3b349c18dda084a4dbc3e3079126c61f383c8935f075c0d049ad821233124d5c0150e8d1c6e38d825c8f3f174c3cf49a9821232ca3cfc79f0fe2042411785ff198622262178888934b1dcc25183948f3f17fc4c8879e933b0f9c1e5499b8bfe26424ccc5bf00361d1c1d6850f0ac216ca4cac5f90bea0bfc4c9c5130d251fc60848cae8f831af43f887c093230e0c2df85ba931f10bc1c888370ee51e7e2e9879e931708bc3d049839c56084a4c0c4a5082d25f66958977845e21d2497c233086a24bc49ac525082d24ce12d82129263008421584110f6e12d4254492f842a18641818744925710bc494c41508a60f241e78726924b07ac0da49238cfe191a48dc38112330c3c155491790ca05423d6c5c70f59245624c8104921f1484091490d859a06f2485c6cf0c45240e1818214920309940f381ce91df11141d848ed86a6061a475c43511bb039404448db858e1ec2467c491053e3b42457c109170d22b60ef81a090d321a42e585d111470424678488f845e10d441b8733034921a62e58869111e0424117802d0bfe2174672486990d2223e0848cb890d3042411785ff10d210d4444c8370e6621d60d282af0f6121ce380875090d300b41c28bed10c701a472d486184ea073a42ec42f0fce20dc229877307920f3c1c848379c561e2c3b58213082a185c12b872e902f074c0e8825703aa201a40ac2570425201e10987f99cca0682342c6270c46095c36482130cd21a143a747cf8e6e1d443e747f389b600b41e68453094e1f6420c47ed885e1fa672384148fcf08bc21787e38fb210523efc7730fb71dac30c47d98f0e1e4472a87d78dda1f3e0d0821303aa095c0e747cb80d2006c1c1800c82370e0c08d47c58f5e1ff23e1c10919991ef635b862d0c251ede2e383b08f6708cc21a86188f630c7415547ad804206f23d5ce6307291ea6034816d02b91e9e1f4802700b91e9621a84148f43085418187848f1f0c0c3c7479f8b961e4a3cec2ef05c11e4e0848cca8f1f0abc155478585560abc0d2478382da005c092408d870602323b6c06f1d911b6e444888e8d1301dc344468785ee3aa20c7c6dd0d0d059e0c6816682d706340b540eb832203aa09dc18f02751af636d86bc8e531db4394475f8f621e0a396c7b10e591c0e3af87028e031ea4380477f8fbe1dfa3c0c7f90f4d1dde3de87ce8ed71f5c3db46ff8fae1bfa37dc7e90df51da63f387ca8b2b1eb42ca47658f5616521b0c76906c11d6637386e10c4515c61c18a0a82ff062c0bf40ed832203b20cec57d0339087e0cc821e822b006c08a4145865a05122a7c1910ae1014e2a780528eaf0e0c772475587063b3a3a9c2f71dd51d1e1c18eb0820f066408341018332040207fc19901fd04160cc8104875b0e0c1d641038332040a212c3870849061e0c9818687570e0c1d543b187060ec2257c389095d12b61c484ac8dbf1b7c71143a987060ea21e5c38507950f1e1c283c687930e141e444b1871212c2210c387084110a61c3842888470e1c2114427870e109a363c6e30d8d1a5e37286968d2b1b9434a46938dca1a4a36ac6e10da91b1637186c48d871b8c36146c18dc61b0235fc6e30d7d07860cc81e0827f0e0c09f47438e1a2c1a0f1c1e306c21d943ef87428e8b1adc359472f8c5a114c313472b86c2165475e876a8e4f10bc1c84723896a0e4a390c8f913311c76152811c8e371efc333c7f90ea90156038805489670e24259452d8cce1b94370852c8d4f1a9c38cce970f1d1c5e03880e08e27003c77c470d8dc21b9c301862504e216bc311859d08f21c3403c837f06d6151418c81e48e1b1c34388c6e50dc216ac2ce8e288e1f12dc1c9470d86320a2671382888e0f1ea4383470b8f521ddc1ca46638cc60d7a384c8eb0172218237cc2c30551199e37286e10cce27ec05246678cbe199c4ce46f58dca1b8c4eb869b13a11bc61bf85af06fa041400781028ddf178c48c46a191da02e443145e78d72) (ReplayFast.packedGroup 6 0xe5450487730f160ac420a84b308a613a43ac83c90faa095c10b83030d66158c0f183710d8d0e761f885ff13222b3c56884c90986078a059c52f023502be0598003015d0c862e5811b071217fc2dd8111064234ac2e484cf085e2b7456f84b10d9e1494230841707921e1c1e7876f0e4d0c862e58add15be10cc3c283a3074e0e7419047858b962b7456f86cf896212bc2748a1a886711844db41e3943616cc27784b28223046c1c4827d0bfe078c0b28111005a196c0eec52f0866151c2594111823609f40f181dd071217fc0b2865b0a5e0444219c5ff0956143c27f85970d9e0c9635a86af06621b1a088c4b30cb61744088822f0fb2149420b8419085e114c26183890bfe16ec2df8b1b1632059450d86310c4e205c42e8231838a17f2088c3890bfe16ec2df822f079e17c42f48325039e2c6458d825704261d2472a82310992130c21984b30222188c36784fe88672c6c58c85ff1436123c31186ad0f09077632d827d0236078c1c485ff02ca08bc3ec8837056207741e483cb09d2205c42e843303aa06843998e2b042a0c0c35982ab0ac61a1619b86c68867073c216c61f0bf9077608d827d045e078c1c485ff0b7605943ec865b10ea20dc15883f113aa0f3c2f88325039e074412b82d104261d2472a87b503c60fbc08d83890bfe16ec2df81dd11110ac629284ab0832114c1e641dd845e06840ee81a502360e242ff85bb03c617a41f781650b7e175c10784b309b613bc1de87590d0a223c158863d0c3218543d98433085a05443e382b302d622fc2b2856311aa104446c48bf8b660dc40ca824d0d8e22fa447cb29141616ca444ca3d1476286c25984ef099216ca43ac3f303ee0f241e581cf03a213a430f85fd10bb0bd43494837845e1f6441b822f071217fc2dd85f10bd2073c12b82130e9239540d282af0bfe12c425783bd0c461ab415548378792114c36f841887e311841f583c883c709f408d81e3005a17fc11785d10b960a2c4448dc88517133429741e383c609f408d85ff045e17442e583f11b921f642178837082e1dcc1ca84b50a9a12bc26d828a87e3078c13e822f02361f641f8801f099a0eac215872b882e1b7e29284b08cd31334257453b885624d21f8c5ff071216ec32d839d046312c429d8a21095d078e13e811b071217fc2dd822f0b96078c2e487d907e20f3c1188325006219a41e684e9081a126c313825704261d2472a897c8cd3114c23083bd08321034292851709590fc611787d907920f2c229846108e213a43f38419164e2c9429283f084630e242ff85bb03c617241e782310eb20f3427484ef064a2c945dd83ed14360fc62d98399898e12c2192c22f131d08c611787d908a6118423883bd0fce10645938b25177614941f8872b0959078e1c485ff0b7608bc10787d904620f241e5845309d2105420c842b086a149425883a703c508c62ff820f0dbe0e841f283e307320e743ac84b10a4a286c20b8a17086a29c20f1c4c503c6285c53841e388c217fc1908eed0dc61aba08dc27d064a078c192811b1a5217fc2e885cb1a62350c1c281651a8a08c4119866917f11f560e785f30c4d19a601683851c9908c62e88d31005a10bc41b87730faa24a4016842f0f0e1e443da86ed0c32185c109862d04ae18940e986c905a21c9c1ca83cf0c760f2c26d8668823717fc192811b15b22b6c32d85d10b9634c46a1802d139e0f9c2df83c908a61184238899917f208cc21a84150f0e1ed430b862d0bf217d40fa899283c7223c1188a670ba2175c2ff81bf03c600b442e41e3845e2cdc5998dc7085e263c41b87330ee606940d0839503c61904741485d8bfe08bc1c287d910ba08bc40b89d516422c8c43a87491caa069415782db05aa246a43ac22f0426095c0e781d503421ccc3b588750f5f393460b4231911e299c2e882310bfe002401681651be908c62eb85ff045e06fc34c8a8b166e2ccc6fa8dc70b7a10bc3f388370fb2263c3998773082e0f3c23f81a503420e542b781d503c6153428387af0bf21d243fa862d0f6a08c2545c5ff045e0e140b2885d1bb1299e2e8888f0bfe172c1178df31bae00b442e488f8ba217fc4c8888f14af172c6f9488f805a172c4474a538dd61cca447c5ff13220e0c2ff88630f6230ac157888e925f019c28148758bfe24ba434c4170f0314943c0427d8ba609f23c0c4b1096a0e52395c4c70b651b7e22983bd10d1121e2df83e7075909f613e83251a2217fc2438d0b085e1b7c20b8525096212d41ca87731c561dac49789e917e11b7e3c3876f072a12d4297c5470961121e2ff899107b7172c6894321879211c41d583c9098a12fc23085b284fb0c9443a85cb0a5d078e28382e5085e08bc10a821306420cfc243827d0f0e078c20a841707b615bc2a6872a8a5f1a64117842f0dbe1cdc3998e771c8638ac3b58391072a105420b82130c2e11fc2b7854d050205443df87810a5d1b7e117842f034a06844c587510e9239dc72187b507220e5420b86190c2e141c2a686410dbe121625d84850f8d28fe10a8303055528263a889779cee390c49448759412174c4bb822f10ea1cdc3998e431c561dac4cd85ff125e28fc5ff49778ba625dc39b87331c8638ac3b585cb0bfe24bc6038a3f8a8e27a2504c325141227da517c2ff0d2528ae2e88d5e944f0e243654a238ba2174c6b74a218a22)))) (q (q (q (ReplayFast.packedGroup 6 0x13dc2728345157d08ae11585b51d621d0c38680a30e22137e2e88b14845716d4758822a88b318f4374422b81461c44272822b01461c4422c8ecd167511662ce85ab014608ac38884f70af216942df85bd0b822c6c26c8b3d15a612dc1178960845716d437386e10c4a08ac2bc80a30dce16bc2d585a50e2211642c984df045e183457185c70b8a170420184d91cba18bc7a189c88b2711642ce85ab01461c4427b822b0af21b9c2d785a5046608bc306861113ba174453b8ae3087e17142e08403165a136472e8b5d07aa271a22cc59d0b56028c2da871109ee095c11585790dce1b84311846f08a6164c26f84e109ba2a8c109874b1ce2030c22c86f70121116605185b50dca1b8c370860b0dee25ec405841b0d5e116435c8b610bb216f431746f7868e3a4c3fe872d02fd164e37085b50dce188c371896b12de182c4a7841b0d5e25a434d85d116c908ae371822b014616ac2ce871109ee13944b6422b841e028c2da86e70dca1b8c37085af0b5616942e689450b8e17142e08b270806136471f89cb0c4a08ac5038a0307a20f5c1ec8ec902a207ac0df87c9124e1bdc2c949458b6a1b9c37086250b6a083c764822f1c4a174457147f7845e2b8a2bcc0a30b6a1b9c37185af0b563ac43868b39161e25143fb857912ea08bc56d85c70b822c8c5a7840307aa274a3fbc37d06e61fdc1264579928a028c2da8eb116721b84373862308de2a643868b0f0c4a095c2298579045e2b6c3fbc5c10b9a2d3a2bcc0330dca1b8c10989790e9639c406180c10ba217641a38579051a122c3fb8150928b028c2da8eb10e1a2c3c59c86e50b5e16ac1be83731e463c645a985d70b861714126840316462b6c4a283d5045e182c4a388c69e47028c2da86e10dc61ae45ac85490d5d25163868b0f16721b9c2d785ab1e322d4c2eb85c30b8a100c5918adb07aa08bc4a24f1f80f2089421383030a4a1a9278ccb4f0b7a2d4a78bc2af0f053c563b586169e27024430580329ddf2d7c2de8b629d83008c50b40a38b6a028c0f2437f9d621c320f2c0770a8a109a051ceef08de16bc2d28eef083612c41d18451096610742db85b50dce1b94370837f0b5616741b5818703ca0564051814b07861c3427f8ec10cea072c7644707842e1c1c0614f1180f20892776c079044d3af6036843f084926fe12680a8937b173475e49bb886a261e35c895692271b9c37286e306fa0dcc4dd89bf137a3bb431e85e31286244c4c34f0b885e3bb637386e3137618344df4ebd8b9e3af476649139e16244a4a3c5e3128d086e10d8e578bfe1b8c3708ed48437086c2eb85cf1dda38945804a1d805a0f2a171c24305c50f862eb85df07c1284e5098acd0466296a509c22f047229824dac0131dd5204625584fa8bbf0df41bc83c9004e3c6210dc3cf0d32176c0488a1d0d36086c2ef881092e716bc2d28ec70752006c22648118dce1b942d785a50b3a284c4f2854b089a111c00d84cd1d8d086e50e86b90bb6024434e83cf0dce1b9421586110bbe26d44b9821b0e9a0eb210dc6e50dce20441be83730b76086c1268eff1cad28762ed86e70dca1b8c2ef8a1c9caf2d242178b2a8a13395c37386e10426142420c4f0f88a618a2785c1a704990e6e1be837907353c1626b8ec69e0738fc1ca4eed96be172c5b24eeb83d606e2774c02100193b963908b1b0baa2bb276ecb5d0ba6389c57d49858e1a38dc2d2859d130a152a76cc5a50b3a12ac2a54ed5863a1ac20eec1dd082919fe33f8b4a9d873b0c3ac48a9804e22a24d9c6e50dc6286434e89b29d9f172c2e78b151c4e2bfa766c5cb0b9a2cfa764c6e70dc20df41b5827908de188a75ece2515dd3aee38687430b9a2c4275ccf0b07213ac637386e108d2188a755c6810e9d3aa61de85f49d2f12dc2544e83804e0f2a73fc02702c539d603582228ff31fe410a4e5b83421cdc72d87329cd32194392409780de055c04b80d6957f042455f4e5b9c8638ac20c8e5785ce0852729c41b0a9538fe5a784b716b538ce18c82269c6300b410147f78f7e1fdc74944e7845a139a714c0290ae1388e0f58a4b804a073a51bce231496076451b4e2383ae077c57d4e2190161a6c20b4d7180420eb2670c33904a12cce1c082d503ea0742594c02d03a52c9628b850f07892c661e785f8960f16dc0064ac1845206d255ec78b08292aee55f8abd07012ace38187908dbf12d436f4aa98466282410a4a9185860aaa546c4b5095d1ede2e38229037a0abc21586110f6e2a2e25a864894e317042dd4a6f820a02b2533c447015d28f636882e090d310bc434479f8f3e105a51dc2c30f6128862d3844694370e2477c4a1787123bc24e7c06f02b92706199828f070126ae35a86b10aba1a124c7c233042525f65378a6d070124d625b86489253125c768491b886a10bc5ff4903870a16ea46cccc3096e3332444c0210b8e222246ac4570829124624883c8917f07b40e7488f87ba1c9a444c1bd055608a44814837858a0aa23eac7870f0b1dbc717421f8932087a367c0191c610e9e1198088873b0e1436542b1985609f611988dc83bb27043c8411b805a00ac632411187fa26aa059c111023609f4059802d03b902ce059811b022207761c485ff0cb60ac40b281dc86431c2c3a842b18ba2078e2e58d32816709f408d83890bfe0444190816507e202cc25a839d085e) (ReplayFast.packedGroup 6 0xa43ee4287814608744de8b47019e007c39040eb843a028c06789bd168e23e452189a715ae1b9c37285f5079e17dc0ea870d161608bc0d087310df600f4390838301d60a1c53580e51de22a52143c0a3043a033c4de8b4711f2290c4d38ad70dce1b942fa83cf0bee07543868b0b045e068439886fb007a038c1b9837d049a3b8a075c21d0146033c4de8b4711f2290c4d38ad70dce1b942fa83cf0bee07543868b0b045e068439886fb007a1ccc3b58e2b0b5e1694215844d0c2e01ec245828d02a21f1c2bb80eb016a20543ee421d819e00b405186e70dca1b8c3708e27161608740e786250c5207542ff8b4d050e2d1c2fa89a7012a0f3c1de8ad7163e19cc1178b4b118e068478987331c56085432e86650d3a283a143c287019d08760678e27161608745a382878b9638945a5425581460e7210ec0cf005a028c37386e50bee269c0e28ad7043308bc40b40cf81461b9c37286e106fa0de457980cf04ae08642e985cf16962d1c71b85f70bea02541f98b4303aa080c1e78b1f0cea0b440e18eff0e7e2d2473b870e819f2bcc06785d51661033e06786e70dc2268a067c0cf15e60df41b582790dce1b843ee862901461b9c37286e10ba6173c5a58b471d5219ca067c70d019b0e1474a80a3819e028c0668b4b043a38dc5a18109156d087605180cf0b6a1b9c37086230b5e167410e8478819b028c06782551c4e2c2c37086e30b6a03343588b4d0dca0df41b985cb168e16f42e08b4915ae093435c822f006619744bc42558146033c2e98af2819b0c7405180cf0dca1b8c1be8373169a03342e385bf0b862b5c5a38b490d7209547138b0b049a08bc712867f12f1095605180cf168e173c57940cd8146033c2da86e70dc2188c0668a9508ea08767a082199662175457940cd819e028c58f85af0b4a111c2da86e70dc2189405a8287086e29ac12a82190b6a1b9c3708625043a16bc31180a30b3a11e42db86f10199086610c80170f91095605180cf163e0a1c21b8a6b0b6e09547264287816a033c05185af0b4a111c5a685b50dce1b8431286e50dc60df41b5880b063209e47128b4b0b9619745a389eb0b7a1ae45a440cf8b6a1b9c37082870e1a188c37283a5080e00041e180cf0ce60a2414340cf819e0a1c035870d0b6a1b9c37086250c4616dc10c87c9019b196406643a58b6a1b9c37082871c4e1c3431186e506f20dac1d283c30ce60b842b943a5850e16bc05185a5088e0e94067806b160d11661be8379001e3bdc106835e880f033c2db8e4c85d70c0c17381ae850f033c00b80cf00d22c1c12ac5b50dce1b843128623014616bc2ce8ef301aa11e20d7c6e31016278c34e8286819f16d437080cf0dc63b520d5c69b13ce17644f540658dce1b8c03240cf819e06ac11d85e10b8606bc21a8a74835f17842df837306fa095437386e50dc61ae421a8a73003e06bc4ba85d912f106be2da837d06f2284c3868e2700ea3b0c10282ea83570dcc1be80cf04aa028c2d785a5089a1b842da86e70c46114c37286e306f20dac0d781ab15ca29ec11c841512ae255422c878683571ae405185af0b4a11341b9837d04aa16d437189570356284a0d7c0a30b5e1694226880b06e60df406782550b6a1b9c370862504ae188c22986e3035e3bbc2038adf14e608e44ab81dd0d362c444a889851db9101e1b9837d04aa028c2d785a5089a1b842da86e70c46114c37285bf0b7a2b845958a75047210544a989550f0e39543b781a107220f3c79f41af86e60df40678255014616bc2d2844d0dce1b941bc836b0bae101c0d78ae514f61bdc11c8e2712a625541028906880f175c1b9837d04aa1b8c1bc84e512ae08147138a12835f028c2d785a5089a202c2da86e70dc2189412b862308a61a6c20384130f0e39541b9837d04aa028c2d785a5089a1b9c37281af159a284c4a989550bc606820d7c5b5035701d418c8224819f028c2d785a5089a16d437386e10c4a095c31184530b8e17142e085e11016033c0d58b5b16c613942038b131c4e24720d5c5c70bc2170437085b50dce188c22981af16be06ac35c82291d021052447c7b50f0d06be06780a30b5e169422685c70bc213940d786b90def16d437386e10c4a095c3118453162e29ec0d8c23303b906be06780a30b5e169422685c70bc2139471386b90b9e2c020d5c5c70bc217042e280a30b5e169422686e10b6a1b9c31184530dc62c9c5398b5f0d72255c20a82330f0e2c4475d8edd0ede38dc78140cf8b8e17842e085c5014616bc2d2844d0dc606ac0d78b5b14e62d7c35c80cf12ae389c1198b10835f06bc0d585c70bc2170405185af0b4a11342d5888f019e389c0f5840d036117861be837906e60dac21a842f14c906c637b89130bc21cb2067c5b50dce1b8431286230b6e06c406a80cf1cdd06c62e0837d06f2082c0d880a30b5e16d437386e10c4a188c2db859d06d609e423c80750cb1223e2e285c70b6a1b9c370862308a62cac21784150f0e1dbc4478a4d03d624762e78afc8ffb10bc46347c980d602b2396c6e50dc627ac30689548def1b9c37286e313ce279431e89888b2708bc589457994b6077c51444e58dce1b9437189e7123a178c4f5437f80d205b405840a38b6a0dfc051422b86fa0de40138e30814716d42bc822b06e60df412685c70b8206ac2d580a30b5e167475884030e22)) (q (ReplayFast.packedGroup 6 0x1b942d785ab0bee17d40fe840507063ba2052c0a301d616bc2ce80a508f2012c06a8721022f0e0c0378f4c81ab028c37386e501d617d42fb85af0b3a029423c870d0096033c2d5837d06f20dcc1b58ae901aa07f4202838300423bc2075c9bd15f626f459d8e2501d502964de80a515f6045c0d38131137a1c3458880cf0b5e16ac2d2837d06e6111c2018b27085e25340ee89b904a2095c1ec8e510fb904c60d38117137a1c34588804b019e1b9c37185af0b4a0df41b98131049a25744ad860b129a077422682570ae21f720d3c9bd1676033c37386e108ae18a413a8a9a82630e0c08b80a30e1a012c1be8373004204c4775886304a104c601080a3137a2cec3868b110096033c2d785ab0b4a102c1d6842b089a15c454d87dd08ae095c0ee4117814626f43868b11009608a42b6823314e6006477587cb0b5e16ac20589bd019e16942238b2707b23c2a052c70d0096033c05186e70dca16bc2d5837d06f20dcc1b585f70bea029457480d503fa101409882850ae2045a098c0a506d60df43868577014a033c098843514ba1b9437380a30bee0dac1bc837306fa1c3457480d503fa16bc2fa85ab080a05a602585708263029437286e7014617dc067836b06f20dcc1be870d15d203540fe85af0bea16ac20280210dc2045c0b480cf0096084c3a88e43082e1d642ff8b010a56285c57b411786d60df4386857681ab028c37386e50bea0f3c2fb81d506fa0de45658203045e0ff43fe8aec814b028c37386e50bee1c3437089a70c52095c13a81c50cea029426f8742814b02943fb822f0ba22b4a052c70d06e60df412680cf014a1b9c37181dd12b6182c4ae40a5819e012c40b8ad308ae2a0a025c0a30dce1b941be837906e60dac02580a501aa1c344de8ae9162200a410240d5814a012c1be837906e60dac0168ae901aa3bec1e1813081ab0294016802b150e16bc1be8027020a16741b5818701461b9c372837905c22bfc06a83c3078217d42ef8afb04360f841af84090cc2179206ac0a5005a0de41b582e100960dcc1be8ae901461b9c37281170bee03541df8130822f00b41bc802b004e028c37386e106fa082c1ae81a6814b028c37386e50dc202942fb85f5022e00ac1df81a78ec618a208bc04b0baa1d0a052c04b1d7616bc1be80270056041408b83bf0782173c052413791c6248405c88468263180c3ac40a586f20dac0df8efb05c216740c386e506fa0dcc54d8abb16ba14b416980a50e12197c3504117837e045c77d83c306fa00ac00480a30dce1b841b585bb0c52180c13c411786fa0de40df8027041616bc015810500960024051836b05c2045c1e1813104360f841af84090b7604dc3018b14826f16741b581870dca0b4c33085e514fd04c676e8b10822f0df41bc81bf004e082c015859d06d6061c02580090146045c74a8b10822f0de41b581bf05c2028c10d83450cc610245628a4f026e076c47040d595f6198c57f404b80960354013820f02620dcc1be824d0002028c1bc8117041639ea08bc0d50056083c77980a30dce1b8414340d58262012c11480cf01461b9c37286e1137a071c011811704ae035410987590bfe1d2c39e81a715de2cec2fb81d50386174c1688ea4834f08741d2822904261d243da87510f3616ac1bc8e99041e0dcc1be824d0002028c37386e50dc616bc2fb85f5034e101432885d516022bf435c861902460ee4266893115ed087611482130ea200040ee822b0856390c20c80a316762d04217852b1dca2ce426683b0822f071c01185ab06f23a6405189bd0262083c1b9837d0096093400086e70dca16bc10e822b15de2cec2fb85f5034e10142e98b3f022e1c42115c0a30dce1b941d285f5079e175411543a58baa2bea115c20f06e60df412680a30dce1b9437085af0b562bec2fb85f5034e10142e88aff0ce6222426d874b0efa0eea10ec6e70dc23c3a0e3c131041e1782098c20f06e60df4025824d0452033c05185af0b5600b40128029134e26f459d840b1536115c3ee825703ba10ac2178d71164d012e00080a30262012c016821d038e06e210ec0a3009600b44de8131043a1b9c372856d040b17dc0e3c1c70fb9012e098821d041e028c37386e50dc20df41bc836b04f208ac26d83a5009617dc2b689bd1df60b843fb8663077e18a2025c0a30dce1b941be83790406012c102422b874a04c410e80a30dce1b9411589bd09ca3cf42b6404b809617d2115c20f06fa0dac13c86e70dc2009c11584e50c520f0c75a8344874b083c098837d06d609e400080a30dce1b841bc81b9074a083c09885e186fa0dac2bbc2790fb904c610e8001014600a40158023137a04c4272c0a30dce1b941be83790cee15b2203c23314ed08760518001026208721d2c02704160a1e1ae8628843b083c05186e70dca0a1c1d2821d150600b4779802704562b2c51985f704b62b7c0ed8904874b028c37386e506fa0de4014802b004626f410185f715bd0a1e05186e70dca0df41bc8287005200ac01189bd040617dc57d82898baa2cea143c20f01461b9c37285af0b5616741be837906d608740168ef3004e08ac74c8187020a17dc51b889511be210c48280b7024e29fa10ec20f01461b9c37286e106fa0dac4de87dd04f2071c0e585f70cea2cec075c5d116b9033e05186e70dca033c10e89bd168e17dc14380eb038e) (ReplayFast.packedGroup 6 0x24fa04acf211181024e2d785a500ca113403d80910066183401f86e10dae024c04a8893110622740c583290aae05ac050872505663a3c41286f30fea0a34245854f0d7a05ec0be83610d061d9204ac0930b5e1694032844d088e0244019860d007e1b84093838b00f6239c45c80a10652155c420816b01de0acc47887f5072e1af431d88fc812716bc2d28065088e0e2c226807b012200cc30680510096028c37286e30dc2024c053809f11ce227442d812f01de25bc4a583bd072e193c4af80d912ce02e431d8a9e80cb3c4c405403f80a2029405186e70dca17d42fb83f306fa0de401f82031c4e033c098842f01aa00fc2d785a500a2029404a84470d321b8c2ce837d06e609340328957034e08bc3fb8e370a96063c56d41a782620194067842f01aa16bc2d28051014a025422386990dc6167458a8e370a96063c587413181aa1b9437380a3014a17dc1be85f500a20fcc1bc803f0406025409840d58dca1b9c05180a50bee0df42fa805107e60de401f820303aa0254067804b01aa2b447138b05045e068439987d91c56142206ac6e5014a01442d785a5012a111c06786e3085e202c06a8051014a1b9437380a30bee0df42fa83f306f200fc1018e2700cb029401f86e50dce028c2fb837d0bea01441f983790406033c21786b9034e16bc2d28095088e202c34d83cf0d32012c3718373049a019432784b51db20e3c1e6877308a62af20d3c0a30dce1b942fa83cf0bee075457088c71c4e164a01fc0a5134e3bfc01f81a703561ae42e98afc835716bc2d28051014a025422380cf085e202c37286e301a9069e0528051012a174c576403f9dfe02944d385af0b4a014404a844701461b9c37285f507e617dc34c80cf0dc616ac2ce803f165a2cac71b86b90a961364591852b13c6285450c8a010c1e18fc4b88753131900fe06780a50bae014404a80a30dce1b942fa85f703aa0f3c2d785a5088e3bfc217803f0b5e169402880a5012a111c05186e70dca17d41f98699019e1b8c2ce8a4f149a38dc35c854b148e063e29589e2807f10bc39387710ee61bec3c5803f007a388437386e50dc6279c0c789ea81d70bb428680ea831f0bb4286848b051a03ae0c7815110ca1f82052c0a500a203ac71b8ecf014a2c44066c0cd00a103ae0758017043603ae2d286990b3a152c07585af0b4a113405280cf034e2c44539843500ca06bc0a2889e834f16bc2d2844d019e1b9c37285cf034e29847138a5c834f10d410e40eb8b5e169422680cf0dce1b94371837d06f20dcc1b5852b169e25f421a81ab1015029606780a501d614ac2e785cb034e02942e580eb041e014437185af0b4a0df41b98e37050a08142268251080e202c34d8956840b012c1be83791436003c00c820d0409086e028838500963be2102c0a501d61494051821b00a20e1402586e70dc601a40068ef708b21bd434d86ef13a503ae052869900a216942ce80eb0a9638dc1158204850b033c0288385009610d4798886314ed08ae02580cf0b9610d479887cb14ed08160288e370942028c10d80cf0096105c3c3876f0f6a172c1c88343165a1ae43e587b314ed03ae05286e70dca16bc2d280eb088e081410ec9e10bb2277a102c0eb014a033c21785cf0b962bb4098ce25165903ae0528051019e08140988e3701d610d42e58a76840b083c025837d06e6081403287cb04a108162d785a5040904c67898051014610ac1d780a5041e033c21a8131096a25cc1d880211dee0e6c3a6857914262422098c1310b9e172c0d3caf71c4a2d52098c0cf00a2012c0d384a909b60f3422984190f1a1e4434086ed043a0c0c09841a78f2e069c181821d8a1617644d941a78fd638ac098c2150c221a92052c0cf014a04c421a80eb14e504c605281a7019e1a6402585a50b3a105c3c387b50262152c15a8b5b0d72007c3d98a1b14e504c606781a7082e1e44376878d0d0202942d785a502620bac102c0eb089902960d3804b00a2029422983c9079e033c7258b26834f012c02880a508a60f2406785af0b561494208852b05ce2d3c71b81a7164e10345548a73038f003c50d41a796ba1b9437182b516b61ae401984b1072e035632e89ea814b033c02580a5082a106421784350a562c9c5398b4f0036286a052c0cf0d3216942ce87870f1a1e443da86810dda02942a58b4f0a5604c406a80cf0b5e16942238b27085e0baa06ac0cf01aa1a7407587b314e504c635282150d7215b477f8b5a81d701441c2804b10c503560288385009616bc2d28f131016218c22640a58f221bb43c3876900a21b943718e3716ba035415a80a516b61ae4019865d13f1035606786e70dca1b8c2d785a5088e2c9c217880b0cba27ac4f2869d0c1a0852052c0511c6e2d7405186e50dc60ad45ad86b9006619743328a0f0c860ef425a897280a326f4052828901d6035402840eb814a06fc38686e70dc216bc2ce837d06d612f2028ce57014a26f406780510512028c37386e50bee17540ea874315a62d041178e5a80a302940df837d1cae028c4de804b019e1b9c37286e10b4a16741bc84530c4616e4075854b0e2201bc00681310bee17d40288202826316742d584f70e1a0dcc1be824d162215b45a78b5f0c5e14ac4b440eb814a26f414480a5037e012c05186e70dca0df41bc85f70bea080c0288a1681ab01bc02580a30dce))) (q (q (ReplayFast.packedGroup 6 0x259e3048f1e8f6f00843db472186921c8204bc001012d21d60168874835f01a40d7450b8b8a142a2b6c3e30ad914b62968b288477005c11d470585e21c12104c5c3003e3c12103c20906ea081a3f9c5ff0fe50dfe00b837e80ab01542f1435d8af60d721b9c60506e516ce2e085b287b301c41ec44118b8210421cdc6030735258603a8e32909b174c506468987121a22325c5190c951f2603987c886b70d6c42646f786b61bda35ec4070d79102603a840885670c0415943618a260d82173c49f05cd257e03a80928d0f0d3c34342ed8ace0bb24adc6091dd925562e38d7092a70f741c9494f8ac61b12188c6070621252e1368c76928f1c941544945851e09e249fc28102a124c6013819c924f0dc42d386c6924b01b421349218d9a1ad2463c071118d247e27984b2923b11bc4084913832606540ad490986e20dec1f0824c920f3cec1ca47dd84ae1f72482c5bd0d1617d247ec5bd0d1617da47cce6902cd23c60df82e08f3b0b7c78043558d620ab415583550f3923be1bd8371032a06644df48e7861a0aaa471c30b0555064611681a0831b06340c8808491c3180c313464b85f6192c34b48df8532041a467c51b09b1231e3018271044d23061e685710791123e1e5848f079922ee78e83ba9173109c2468428913f0af4155489d802a0eaa449c55b0899012e05780a90ab6012a444c233086a1d0a441c3e91d05218e18c8a9090c312d4092485b863212f2426c58d0da9211e2a284b29087006c477484185560bbc156482f8c0a0c92285c349037a142c744482587ca3b1a1c0c48d050a12cc1c084b0902b14e4279816b164a12ba408c6010851202e0078e348ffb00ac06c47f787ce16fc2fc47f5847206823f9c6cd0c451b9625b86e51d2d1f862a28b348fbb11bc06e47c98332064c015846b01b11d8e0eb88c68eb3005c055474d8d1619423a1ce45082d1cfe11481a48e7b12d4090472d816e2942393c2f303a11c9617b82ef03a1037e161804281bb037400380de8e430c340b4471187e6009c1e4470d8552094e19582ac849f093c1b782528e1310c44e6470586ea0db4177825103690186030805b0a2212740b54501851a122c0a844fd8a02166427e440387060e142d085a308051bde2c681868deb074c0e882a9055a0d2c14882f7058205a2379c5170a1e0f2a378c4ef07991bbe123824902d11b9e14980ac8dcb398c1c94637879a189c31485ff0675124631b84911da11b8e01488608dc3180423784248daf127408246bd83d6004c01285c1117e06ec4da86a183a20d4417782048d3b182c1e6851109f51a6e2ae86c4835b00040d681ce85c7125475984508487090c111822505120b8a343c57f0d5a1b52341c60906a20d24776467f8b1219de1aa86d48cc3188c3158295852a3b422b8c57b0ae118be218839085c7006412182e30c5e19840de46658d721922330c32b0cc1198e30182228cc30a440b4465f8e061eea32ec3dd072118be121801905c60bdc0de460d896612c428784fe8c1700b41e445e5802607ac2ef45e3805209d40e945e18ac205aa2efc1b9066606ea2d9c1ed037200040e8444f805a0f32225c44f0b46112a2d7c013124916ae33a867b0a9f144c34b426b87ae0e4202ac07104d600a4301854f00a91696113832d0445167612f829f0536164e0e78007044515e613682228aef07dc52545718a220602296c02d0a590c4618882248a5b073c29682268adb10f41f2816a8a9f073c296c2230692142e17884588a13089c22c822289ef0d4c2c3818689cb0d4c2c5818689bf1c14061434d869a061a25ec6091e21038e22980e301b5116614b832d02d110460f685fa880f06640cb80250026101a204c193032a0c640ab440783d6016a1ecc19903260f621f0c01d032a065c74f43d984d6035a1e0c017023d0ee621580aa874b007c08f439b84da089c00381d28703143c1bec58302d50de6312862b119e073a1b9c543084d0dae217841486c319bc42e435f8a261a521aec50f10210d1619682aa8677161419d434380de036a19dc3550ce21b52176c33b0d890bae175807f01062132175c8bb010220ba173c2a1020d0b4e00b811c856b08cc1d3887304250ace2908696851301ac111834b04490a1e2b284b0850b156c2b084b084ab02c40558299020908ee2d081770457132410ec125023e0be474c421b8c0201b42208424806700cc5994205806627020eec033133106be01987f2830300cc0c041ab80663b120d3c0331dad063e0198686831700cc76f416b806616ca0b4c0330701028e30a8613045210ac78f403380660e1c05180d58c0216ea067ca53034903361ca80919cee1f42032c6491e121f4a01fc91f072500ce019803f01aa2b1a028c44d0097006c223403381aa00cc01f8051070a012c0678e4d047500ce01986e70dca16bc2d2837d06e6019422689e50e5a0334128406580a20e140258e4c806700cc0288e3704aa0192019c033007e035404841318a8e0562077c2331d39035612a8050814b02e405b81dc812b08e44ab40938c0e0c7c11240918cba2d92032c03f02122d62019c59d06d600cc04981870b5e1694032844d02d2111a019c5af0b4a0194223844d003601ec04880330c1a00fc02883850096028c370837d06f20dcc1b58ead07d225cc0868113012a0ca42ab816b05661fd435e863d1e42) (ReplayFast.packedGroup 6 0x2b4e215895895a3175461b4acd845e3172565c5d5189d2b1e1a88204848b31942ea8c88834f31a42ea8c8c80af091402b81a694f705dc05840578716172425a8017024a015c15482ab05aa062c0f889d5004a29ea562ca650d1a1a3c74c4a7b9d323a6c2908a7a957f0ed420a4abd937a08bc25b8c76957712dc6554ab7991a12dc6444aa984e6074a537c24d14dd29ae22382548bdf07442f78a6a92fb02c424c80a8887710ec4be46f188ce1bc2551c34906962ca245cc4e90de612ba1bec42911720df2357c6cd0d5d2a8601281d086af16d40c386f706ae18aa0e3c025038d29ee31985fc948701ac53d4875830e1bdc1ab86750bde07320f2c357030d069e521824503ca005c54f81a709d213bc279838b0b9200b443a4a9f832e065408e487587e221d411d816a834f00b4257844f091e12cc26486f30afa069c0b58197023929fe2b0855b095910b61de842c94bb13a41f78a1c942738bc64b41e5848a29fc1228a4303ca2972375c4eb08be05aa0f2c5b50556283c15482d506060d245398a9f000e29ec54d822f03ca2a5471786eb0ee507962da82ab05520b541a48a7314f62a6c11781e508560e543b9876b0c321ae454c854314252a7e00b85b7001a042c0368a951c5e1dcc7158591153731bc2e88c78953332b42e88c90952b321c2e88c98950f18c424a85fc9507157435f45a584da169253dc30b14f6097c0b44a7f991a17445078caa8d0f1a1c64785cb19151a1e2e885cd194d07962da81e4870316d431986270c4a1a1c1c0842694f70c2c1118a77847e05a253ac9d502d129ce55085d1151d297662785d1141e3162521c24514ba0e2c2e48017141e0aa416a8a4307e60fbc74d8057023a05dc26c4a43805a28741e4858309f6143c5214a5d848a297464485d1141e328252eca5d048929ae366867494bb1f042e88a5c94cb19e433a85150b0a13e252eca0f146528de13681ce943311a421488c10849283e16f82a893ff315c25b8c529397124c056498d87ae0e4a4bac7c11911249e4ed8c528f2b19f4323478592ea3192271c5590ac2109a122c9270489104e2178412848b091450c89ff146e297427187950ba6318c54285cb18ce10bc71787730f16272c27782ab13c61ec418a86d51319138e3c287950ba631942718c368f2b31ac64c8e2f0ee61de47158e6b141e278c63c478594c2174c6318c650f0a12a4292852b13d231b23c2c7850f2929865198ca094bb31842e98c8e93ff249c4ff4a4d8b6a2932307c4b50c1d296e27484ae949f279464f49ff946e09141c5879913fe136c2e985b508be01b45508c8f08d2086c21483c50b9229361f785e902d615fc31149ff8f3229342e985b508be01b45508cab191e11a410d84290a72150c0b589ff1959293603685b50ba6323c650846908521094292842b0f5612a23ccc5b508be01b41c58c6b150a3184234821b085210942e4842b072a1dd461b8799149a136c27183c518ca0fbc29c816a949b14946348a850952319429c854302d631b44ffc6bf09d22c9435c89fe946f091451b4a479cee390c4344a438a2a015a22fc06d08be10ec2124a378baa28a2519c109188928a62e88c6a9433091450bcc49142b174c62c43738a860dcc509c3810851283628c84ae92f715640b54245848a25ec1c585c913c628344938a13142a25cc50b879f885e38bc3b987791c561e2c7358a0f18de31cc279879e942f321c6388c93045e13cc5018b7503ae26bc0878737079e39dc1e583c5072a001c00084610856095425784b30986069a509c9f9142628566348c9718ee38bc3b987791c5639ac5074a1392e6274c71787730ef238ac7358a0f021230e2507c22f042607040d04a0d98a2313c4ed8c53140f13cc500ca8d1401280e01383f3079528062178e2f0ee61e2c3cf49f9896e27960848c4293c70c6415549e1879e0fcc01f81d716e9277e27984ae939712bc25985590a4a14f42098453078a2c941f5816a848b272c4bd89cd0baa0914493897398ba08bc631842f1c5e26343b986cd0ed631b435c8618848b318c1228927896a1e0a122c5b500d609842178e2f0ee61dac4b98c6d048a249a4b9c06b150a16d435c861904520894144897293bb39dc71749d3821230fa4c6c5b518ba318c1178e2f0ee638ac3c58213131a0daa4e6c5d5189125a60848c40924f1b342da831b12d2249c35849698db20c6c1378969054d272e2ea8c68939314ac71e49c7872a25643bc81d71cd638b45b949c1991a2a7440a8c9e8ccb16d44df8469084a1c44215839512b21dd40eb87770cca2df24dfc5b51922028e35c80a2937b08bc639482f845e033a307c197032a0482188c6cd105d028e32487d10f9a1f4c73b876b0fd639ac1ca80a30c1e0692122c2450621263622982570c5525f6220816a92f716dc4be898d0baa0aa416b897b1912005c726816d023a04940138ea093730a4c054482f80da20ba4d9c0fb015520be2a18373088220ba4d3cb2509b1268e74c8e9b133314541e2498d92fa17542e782a905ae04246208c3d08d2005c0b68711131304747508124930b1dac3b9497d92ea31944bd82a8902b01b42da846909e60f14212821b0852125440a497b80da16d42a28689117212cc23684f709d606ba4bac109186d25ce185816912df0b5c154496b8212311a4b4c2d702d1098611f82610445)) (q (ReplayFast.packedGroup 6 0x174c62c84f3095e12cc2ac86850d110dce0bb82af00da0dcc1aa806d09420e2c2e483b30b6a0efc2e98469085210942a1842b0bda199418845ed938232aa1dfc3b3150a20543cc437398922a042e9881518b10d562db88a882ef01a40bb4289879e0c441c987791cd60694566842f13c105de1c585c9055e27e4501801706e61bac0bb837505ee0bec177824d020a19e405687d108560c444934177802e1bac47785b7001a0e2c2e489f914060abc1aa892705120c5c25a8abd0fa2069439b8e770c6605dc1df83c50bfa1184238868d1d322b6c0b543bf86ce0f3c1df839112fa10ac3734177802e280c2f88753053a27741e280a9091a05dc223431786ce005c1578317062210ac37389e50bda17f433e8647034a068c11480b1023205dc3428acd038218444bf46478e6e1cd473b87770c8e284a2f6c3bf12f90a263758017071617244fc8a0306aa249c1b988ef049a05a4101857902ee1a1414485ed078a252c4e3c48d088d252e12689cb14dd0d5600b86eb11de0e2c2e489f90b6a117c2348429078a086c5264311872a271c3bc831118b90c5e15781d515a62772144ca03055e0414056842b06aa0ab433c831705110d5615785b5054a0b741aa82898fa2271c6348c5d051231b2375c2b90dd504160f0810507d617f23e8c7d10ba6252a375c38b0b9227e4501801706e61bac1c585c913f2280c00b837310ea102453b885a93f30e2c2db8017001a009c1e1824502da005c08f8b2509b2168c2b0825493cb0a6c15080ac93bb1d4c14e80ac92fb16d475146e7928a1b9a48ac001004e0dca375c6eb1229252e55d8ca0922b16d415c887504c205a2375c5a70dd521d62da8313055a0d4411347d386160ccc11247d198d212dc63245ef88ce10ea2bcc0a9122a02c20d3c3330499028e02b80a3034d0e6e17d8696871b1f6420b40a380d2028a122c2f90701028e00b82450b6e003401280a3096a12bc00b82b902da047c1c0c5151d3108ee1ee81df007d08660ca81990151028e15785b5014615e405182af0b6a086462b8c971c5e1de473581a5045208bc63b894b1ce908662e880a30716172411d800700d61c9415782bf071a0864757838105be17ba1c0ca7314e908661c08a9918f60b7c10c438d950231644ea82df155205a211dc0170ba2028c1c58245055e16dc006802504761a1434486eb004a0abc2da82b907361f443ce85d1152a2a6c1c68b7a8fa30e0464d8c7b16fa0e36217822f07ae0e32375c5b1032a29aa344c5b518a2316421783950eea1ddc32486b918b61b3477a43818d720a243248c7113ba1f421b9c335066625f44f242738eea1ae43bb86488147091415785b500da1bac0518c8d151e1f4a051c6eb00da0abc2db8017001a00940518a9d16f20f5c1c987791cd606941178a4318ed028e122806d002e0e2c2e480a311de01b400b85b7001a00942da845f13ca0ae41394289845e0192139c5b500da0dcc2db8017001a0a24156827302d21514344816d02b209942368875070109ce2da8273069e07342f58624851316d416d81cb05be05a431986270c4a11b436a40a38dd616dc0368017001a0a2405149e586de0cd4199810501511bae0368245055e16d462b8a81189e0dcc62d86b90c921f343f585b500da2a041b98c5b18ae174462c82df055a0c0c4b985250852109c25884b308da143c21d42458dd62adc4f289f9192610bc4ff85d11942327c54b82af0b6a0ae43ce82df19460ab435c8245157a2732521c2b900da16d412284bd055a089c16d820493cb1bac4f2838b0b922adc2e88ca1002e01b425a85b705be00340128ac50e8127964fc86ea937b07d40e646eb8dd60abc2da89bd0af3313c6438e2f0ef239ac0d28229045e15e463749bd8dd60abc49385b513ca324c71787791cd6069411489bd0af301a42bc49e593ca17440848c3f188a38bc16f879d0ee60ab462387eb060614ac4b9496b85be0732375ca4f0dd625d2144c31b05121b62375c6eb0ba21e7453046eb924e01b415785b7002e003401286eb12d6328c4de80658d7201924b5c96b0d7219243e88e77072604241eb8b708dd7249c051c2af0572028a1cdc245044e0a260e582ac814716d40518aa515320b7c1cd82458626290a0d3c057048a069c25a86eb15be313c6468c87085e14bc54782af0b6a324435c89cd045208bc1448c6e95bf175456f4ae18932111a56fc6eb096a31244b3cc6912ce318a56dc177023d259e217852f150a0abc2da8c6d0d722734114822f18ba0a26035828904c2259c11249cd834a26fe30c879f8ed61cca375c4b5095e12c42bd85b50a621e7c6308a8f0ba61bac647479f896a12bc258857b0a6217543cf49738d721a923cfc5b5150a17443758c6a834f015c12284a1055e069c6278c61191a25cc6438c4f191a16d471785d30ef21dd46478e6b0eee1e7c0d2864900d608a435c8225063632424b9ca8f055e16d403687d386e6324435c89bf0c9231bc3e98311845e3c220d3c0570622273415781a70baa16d46318e2f0ba21de43ba8c6b1cd61ddc4b981a50c9201ac11486b9044a0c6c6364311862209124b3c32b057205a2188c057055e27342ea8c690ba231ac1888c6d0d7219243e887cd0fa639dc3f58e6b072a06942158229045e259c62e4ad795a231842e78c8a95a317542e68c66848b09140848ad11879) (q (ReplayFast.packedGroup 6 0x152c0ac4b3380de0562598c1ed03991d0e2158742965b0c742a38912918b064c0ca88c5016e22d23fec199032611d43fe4b2b8b3e169c18e854a96231cdc3998e431c562c4420c431f8b3e064c0ca85a702b2055c18f854a964f06540cb8a9f023e0abc25a8f0c96470abc4ac4b1f8812242258dc109148928862d88a20962f0abc4e64ac983be076c5644b15821229b2589c109152d2c2e1c38b0a96230854292830312252c3e4a98843104a05aa4a9c4d109aa05aa491c9530122248a530c5c114c12c2e0118f52856f0adc1544b078b0613ea487c519121d2c1626b85c30ca928162188e3a84a70b7c1298a0e8d2b1b0436385331409153e1af8a0f0c960b142a784ae86bf1a541af8a0c83a3074414881d2960300b413281cf053e18da57fc6c10d360e64362475d85f20aa2289c5150a3612ba1cdc6750eba144c1cd4afd83da010a57dc29d020d267e2e0899e95ef0e1c7954163804601bc0b1456b8046058a0dcc5c70371027e24c809f0ad2113224fc56b0d8d0a8624f82a095c70b145714af3852e3382563c2a5096612c408c815b02ba01bc27b4a7b8956053c090838185e60e02471c2f31d311b66036821902d610ec53d409385de024c56386d88fa716d403587d311c52bbe16b82b905512bb615482ab05e2062a4e1c9c304252af62de84cf096212bc2f2857b157a13fa4b7c4af1542007406f82c3024607ec1c048658b7e0fd42fc460984ca07c40e642698c1201e41898269044d138e6b0843718050df6271837c84bf0adc4b741b7858a17140db41ad84be06b23aec2df0cf5164e432875c866b055c1a982ac835b079c0d6423d866a0aaa0d6c23d0b2616d40d642a18542040a574c31306361b522c9c23d04be164a572c001058a0aa4571c50b05552b7e25780010b862a9256dc1ed0b8206ec000861d117d2b4e0f6861d0399242e238890a819302ac24980c904a90df6287837c8d5f17fc3574acd8ab2143c2bd816a954b2a947634ac58b9a355a55ec90f0ca92aee2188416956f05b40554aa982da0562552c3b10ae212c22f0cec7075a143c2f0470b8e161ee2550c1fd01bd293e2e285c11b75284e0b68578851301a414443178b9a0c5a4f0c38713c107ae01281ea848701ac12149f98b82293a3a6c5bd0e9925f62de8a12927f00a44fc4241803a09022d2c6030b491e9e240893e84c301ac1304689802a1e9a2f7c07712f9117e03b868887b3180422f405580aa00a41ec4289851214fc2f749998a3e26621f7c3ef03012a760bc8156953305b40ab42898bde14dc1444a95870a3902547c06d13c92a1601689f90dc6124614f849094ef0cec1bc4a7588a2108a539c469079906b60db81ad03711f8e3f185bd06211a862e086a08fc71c4450183f303ee160c3f185fa94df07dc5504a67870a39fa530c1fd002606ea527c00500121a82521c525102124461c3891092fb18144be46898c0a1a2250cc52b085e1d0a50bc6810e69284e345864e893b1274206492b886208b43a143bf877e0682486c7790f2224aa348c3ef0d2217d2342c2af0d090906120890c83d7101c0f549b58bfe3602296c26d0c0614b22f2c68b0ca905d60ba825483d7179471181eb136a07440dd828f06a21c940b449ff88ea1c42350c8bf03da06ec35081b88487180c12149f988ea09d431b85e293cb180450c49e18c0a16ea4eecd310b8237ca391c3cf0e45272e2cd844693873a1430b49c18e5219923eac22f04251e8e3ea836a8e5310bc4bb44738e521e8a231c47308c605aa4dccdf50b7a37ca4bfc9770e6d25f62a4842692cf318c2e78c9492bf0dcc1ca494b81e202aa188c311140517be21485ef084d1c5e214841b0849182e0a987168837106c3058571089d24d617a8696924f175448ac5cd1b1523be2cc8186915322a42e085c519fd22a665c85bd19751f463e885c10b8a382a40ac7010e6d1f4669f85bd1a791f3e11982148f33270c045475384723c223a2c4370472022a375c29b1da11b9e11c8bfc8d13152421446858d6e2732332c22f0f9d191e3a286488be317542e68d648bdb03c405445438d7224d2216c5b50cc10f061ea8b9c841b073c0e982f104190efe3cf8616821f12dc08743b98baa173468943739e2a1dca1aaced10c4d0c5e2e585cf1a6e343416f85e282170b7c40b410585aa074a051c26d03a5015e0b48ed30b5a13e2019c057014604141c582bf0b9200b408585b7002e0034036835500660b6c18b435586f6169c2d881950332069c5334317805a1c9453a4033805a074415681f1154600ca085c5b702150c46016871103ee292c0e8836108590416051810500ad05de0bb85d30b9e329a0bbcc670b9631aa082c06902ee041425a84af09e60c4450b8355055e0c5c2e98b7b1932075c0d18a470e6d0c5e25a8966862312bc27484ef096216d4036853106aa0914144819507810a26036843b02d61174212410580d205dc1b983bf0716172415783550a86174c2f684f3020a0a2418883c5079610ac0008915062e252a082c177055e0dcc1df83550a8617b427984af071617242da80170232041411f89b904450416157857904521d4c0d287370c8e39dc33e8395020a0ee22f6cc9916f610bc0eb89588a8705dc1aa8373077e0abc6348c63085e38bc18887790eea39ac3bb81a50c9208a435c895f18d90efe1578c4918ae) (ReplayFast.packedGroup 6 0xe60948039081206640ca88c514bd04a601c840d08122c241758431032a065c2248525082e1e1c3b784dd15ba04a4152873d0729137601c840d08122c24175843100f62a2426e80110dd2039451c4449832606540cb891302b2000c38e8128881b00e401f8409128604245864407821200fa1c9c0730dc10d06446881b00fe21da175c03908122c0a01cc199032a083c01c82eb118a298a175c039041e242401f8199032e0f84567822d017a049c3ee881e81cf042459040bd8332064c0ca88e5116201fc41d40a5807e06640ca819701721ba409386ad103d00e610780bd0332064c073834112122cec01c80a5152601bc1758ef101ae095c10b87491caa004452083e115aa08b44d7827515e10bae2d685b10056008c59784050eda2902052c20f121210c41758393014a03ba1c9c1990326114c1c9885301ba149412b8e7315750e4e116875885d700fc0c981971136049c47240ef83320654435894d00fa2332052c45301dd00e61a0820f1212039c05e859f0b6202d401c825704b608dc23c80a5041e24242d685b115e200b40e781d507262b5420388bf14822d1420683dd05d50e4e1168a53032100e6107890900f606640ca8197042e03043a8874908a639dc72a80a507c22b54116844903220abc54f8121002212d4520839301ca00e440f40a58326065421880a4818300fc0ca8197042e1c1c3a581271ce203043ee80810e291f760ca819710f601fc44d434181ce01ec10780bd007e0dec1b48197070e0d043ee82170e9639c442484530fc21c1c060860f024e0394084894300ee232c522822d02fe09e444c48498c0201dc21247dd84ae0d04073884900f600fc084860f046e1f72424c38701ce01ec01f85ad0b6211a43f0825b0c1e21240848867128601dc0bf84050eda2912433c9431669212601f810912862bd23f0c341007e04243eec943152d1db61eb82ea8c1f083c1b8837b0c1d1ab604188188683039c05e819903261f741a0460f87c2092a1a0c3410f9200fc08487e110a50d0610b87491caa1d4473b803f032a065c0848943119608b40d282af153e048400884b5131a2912073c20f017a0ddc0cc819506e20dec1b480e70dda242405783e1042a08bc57340e78682039c282c03f0212250c53643418f22083c0cc8195121202bc53c8a69068210bc20b434194d21de43c8852b10d229b205ec34100d2141405e83e114b102f6181891302660d04034800300ea250c56e852509ba141430789090d5a10c405e875987c22a0205ec193032a029637480bd0dd200fc0ca8197024e029438ac07d10f91ba601f81990326065c41e812710411ab61f08ad48c1f0f8456745058606244c29281330682000c034807512862b7426e82ab0a0a298c58e822d0c1e10d420b460f855e149e37487868a0b250c0348003055e14940ca81970a0a29a408f84b51c7914164a18525045a069439b8e4315762a4c11681a50e6e39dc00180750b3e01a40ca85b1032e047c25a84ab07260f3c3b6844889bb06540cb8b0314be2c2421884170f0e1dbc483444986e20dec0cd822d0496069411b873304ae260a1a0c303032606540ab41339226167c0c981950b4e21242a54129807e064c0cb812911d2049c4504129807e064c0cb8133025222320bfc0110c9904ee25a8e3a81cf06640ca806d0eb1015e1368662807f102401f8a55002e01a4433403f95b200fc53e860f055e015a05ec8b300fa239202bc06f00ad00fe03d860f055e06640c9837106f600fc07383e1154e1024556824b045a069441d8733017a260a073c3e10c1e0abc553840900ae2ab403b822d156a2c440d24057832606542048157155a0c0c11680ce807f06540cb80e5145a004408f80570c1e12d40728a2d00220abc0cc81970d12009c557805b00ba07541e7803f15b1015e5588057070e0394516801100ee19342ea8aaa80af183c0728a2d01ce02d4157859f06ee06641b885b106f60da40cb8ab508921a242668ab108f2015c22b813b00fa01fc20a87871caa0f840d28aa682772ae455a8a250b3e064c0c481950b4e065c45a887f11a21374282813b0e2a3a4479a859502fe149c1a3834111a6235c46486ad0a95112655a860f096a03945168011016a01ec157859f0332064c0ca85b10b4e065c557844908622b64593895900fa0754459805b0172009c23c88cc95b30f8455349438326065456c460f95922abc3078943086e2952307cb3314fa183c5648aaf1286295454f8395002200743b98a2d154e1bfc46e822d08122ab2599c19903262a7c001800101ae2ccc3fe8ab09667175413a8aaa96371ae44e64add8326065456e4af98812242475f4add80de055a56cc54500ee0562564c01f153d250e00b8a9e926f0c6c15648f3963628b2465c3e115b1230e301899090db00047634853832606545994835906a2b2457c483583ae076c56e482b906a214c041886c846f06640c98195105608dc465893700fa230a465c0b7017623ca433c90904310bae0cc819505d6232c433807d1285231648480ae874b06540cb84cd074921461f38746909301dc0ab41b1886a096c0d8482b8332064c42888c51056020c41d80bd109120ae0cc8193032a20ac05e8826918b064c0ca8081017201fc4584851906601fc462483383320654428808310652cee2cf8193032a169c00583891673)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ba22cc245023d113e01683f114ba030427784710799112625f80c0887716d44ca442984661ecc34f8214884f0004003842501de109a11bc4cb046d106e2498afa881b161431144098956195a1e0cb9907822e5a203c5830b0a18aa1f7c3eb01810f8628b8a10878f118406043a59dc20692146c29b0c4d03b614680ec8743007c26682e8873f151c7808ac70f610df603a857313c60dee18c8961057208941a8812a86ef113c247857d01810dc6295892a83e716042c384b283df07bc0f980bc86d317fc4904355891a0d061fa83ac864f132c17441278b7e0eb4221812682ab00740aa42e985d212ba18fc2ad05522a8c19580bc807300e457142eb80722b92174c03915490a2601c85e0850700e44a9424b80722c3a121c03906f908de01c8ade812700e4049421980722b32105c03907dd081601c828883bb00e44fc41b980721a820d7c0390a5906ae01c8242833300e420d419780721c5a0cac03908c5064e01c843a831f00e4526418980722a3a0c0c03913c905f601c88c082f700e4377416b80721c82030c03900c105a601c857082ab00e4285413380721bd2098c0390a1104be01c8458825b00e42b6412b80720812093c03903b9045601c818081df00e40d540e78072063a060c03902d502f601c8168817312dc71d40af93560aaa052c039079a15f424784af117225ea04ec039010610942148397159a0f12040c039010626c474580070101020e1f18439084a001c1e44081959a10a203ec073123900fe05088de807306540cc8039007e006c57c403f807e01dc2d3807d0b62113203fc81511b900fe03f807d085600e401f8193032a065c0848efd0102232c5ab801f023a08e415782c7139a1ae45a8408180fa16c42d38943089901fe03f803e80fb102401c80ef00fa0e94370407f881a2c5203ec039074a0c7c03e80ef0b5a167c0cc8193032a02044a184f90106027410c88f5116e01fc41f409d8332064c0ca81970681020e0cc8197010604cc4118195032e220403f88a48107049c01f4081807e16b42cf8199031206542d8837b06d2242423c80bd010208dc0be817b017209e4052812d015e13fc32d8083109e20a4425847d0aaa19bc3388859013a1b7428687c50ae9020e32d80af017a00fc052812d033206240ca80831062217c19381c50cde19c4422886f10e20ba414186dd0ec1020e0cc819501060b7c41640af807e02f4052812f03320654415407d807e042401c807d074a29b203ec11500720e9403e40a58332065c17580e7015d01f61d9807d0a4a242405e8193032a056c1818197161a0294060825704b62bd4594815900061c7208ac0ef080e103454b40ef83260654037815907262b742068b2a810306540778833010201fc45e407d822a00e401f807d02120e9459a407d807e04ac26d81b9089e114c0d7807700ea242403780690332064c0ca8197026621dc448881b110e055403e888b14a2297c098821109bd06e60d78075121200e426d8007133a01bc0348003032e06643448377032a0dec1b48279041606e43568355043304ac01f41af807e04ac0cb803903321a2426d83830b5a1ff420481af121208641b8824b005a28741cf86211dce0e842dd439f805a065c01c81990d120e0c1bd8ee90419092e484837b06d209e41254371807206640ca85b10b4e16fc1f3899d00023afc22683ac8497065c01c81990d120ddc0ca837b0416092c75f81b90d5a0d5643c881d112a225c442807d0e59092e01c8193032a00041e5815902ae0e7c2578b2a843324240cb803903321a2426d837b06d2113c13c824b095e0864745835500020e7c1e3435580720ddc0cc8193032a0dec0cb820b03721ab443c881d112a1b6c224424b832606540ab8b2b02b106be20487fd09b600e42d8837b06d211a430083c5089e0f9c13c8354826704d401f4131883229a208ac03f026204540848866822b10240988077128600e40ca8199022a065c34487c90dc2141447981af01ca00e401f8199032606541b8837b032e3bf40998407161a232c00f811d07c208b4152824b109604b441d4505807206540cc81150a0906be4a187c90dc2039401f8109128606540cb819900720454586860f0466207a098c6e9026206ba374c1af03260654374806f1df91ba60d78b2d0dd2101c59a46e9807206640cb8689121200e401f8199032606540cb801f1d7e101c5868a9714da291407288cb045a207c093883a835f00e41d281ae843300e400d80690431112603e8a50835f065c01c81990b3e16b422484f90d12169c2a581930b62102442981af12121b842038a6d161a291446580e5045a2152370cb13007d11262cf85a70a96065c455803f032623fc09689a112260a9422446d9855e1eb2356c835149228c40ec8a348bdf14ac20b4449959200e2206c3a50073103401c8b1f0b5a167c2d885a70892114226ec013133d112600b86d8881b288401c4129899e0b1c32b40e78106207a057c199032a065c175887b0102206201cc039015e00fc59680e6815f00e42f78129007204c44848b2d03320654057831f962a00fa098c193032a04c2094c03903260654094813180ea04c418f4129807e242405e8437024e0baa05ec12901790bae0ca819710fa06640cb889b00fa2082094c1990326065409488b300fa20f2094c199032606540418081104d) (ReplayFast.packedGroup 6 0x18ec49c472785fa1c9a24fc44507550cf619e849e85830b0409248b38a6203023dec42f1c5e0e4425a83cf0f7922c6013871291570f143388622914b13b41e248a1805a1aaa44fc6330bed226e14881c504050dde2ac86f306ed037e00e85c105862a4406f82a90a1606f244cc1df0345209e23488268e970bc43a542e780560b9a2cfc0690b3d0e6e16f839a912f00ac7ad424b802e092a064c00701910cbe00e832e85130d54144413987d204e20a5c4d702950dde0168376866b0c5419a454f856e153a42ac8550ca11a4600b86908c9b16f432640c5802a0312247c55b091d0d562df835482ab0b3c0aa40d5870e035244ac5ff121522461638b04847b0c2c11e488d8616227a0f5c01303d517962de85e48a170bc4285486788ea219a0dcc331037119462ad86508997145c26542618c0609820c7c3eb031d19d634585bd0c9e0cdc2f245858cf2161433a485387063d3210cc8530431222e11c89ae9027008c49845a78faa39940d140618a1e169a02ec06100b910362c1840c8207036423b8812820313b40604061818214540818101053a0182443c46f08bd22160a7812490271194060434b869604aa400c81301da2002440c55b0af6030243fc1db177607645d147bd92fa1ef4482487d89e60f1243dc8330a7a030241ac7910dda1e1c72a898a8d57283c0e9c2df03a50dee301837a8bc301d418c89610aea089222cc16f061a055a160c459095d0aee15d82c10179164616382ab0a1220d401a41f980e600ac0c041b58226018a0bdc0bd02f607e40da4005870e331c1c18cc3085e17841c28cc500120014005869f0ea2278c19782ab198232bc18185908bc30e0c6618387198e10bc1c28cc5071233241638ccd0ba2333c35582af017238bc292852b0eea1784668487997c621de21880b890e30b3c72c486f8f4a10d4435c0e50f0e1bf41d344bd863212f2433c02b0791218601681ce8d2305b475f468d8a8a01dc211846708ba12c425986dd0a1e1594060450d87ce16fc2fa86910d1a1464286481f87ce207a193c5c3064d217e37e876f01160e540b0886090b308e447548558b32168472941db972e34ac0ed8d0a86a70d4c05e46ab91b233222b3c5670d8906e6355869a804300840dc48538b3616a427c41278036049a427c439018120a64148a90909717ec14f8202908f0aa40e9c1d30559211612183a08e4b01dc29c859b0b2e29d2041c45d0105074e0e881d30e4a0caa41fc5bf074120f615f89188aab170400e855485a705b4169483b886e08e43ef8394906b12ac0a78120906712cc258883189de20b626280c09057007c2e388298586155415448278c0229cc00383c509961092204c6ab0811208e26f865490433a0420b441d895e13bc25880071172107429883e30181191e2da87b1063a0abc323481f8b7e0f2c1e48355051316fc144481d87962c1c1e4481b8712058a40cc53d08f920562cf8424878f11c41e34139804e220c09c83c88ffb158406047e18aca13623eec2c705510cbe1618a91001a0aa42db8554848f1eb415b82c305560aa44c48349065e062c3a581ad036a073c1238eda8f930b1c50747c585aa2622159c2b314c91eb61618a0e8f4f17445eb476d82da26223b0c2df0cf11d6603389f08e970b840f380bc8e5b0adc1ac872d04ca02f4195832d0e96071400e81b48e970adc396826506560aa239ec10919a51cb61ac82b704ca1c8644f80bc856f0b5415b471d8b523ada047c1f7011d10760038003075610741e4471780021c5627980a48ca315f424680c08a3b147434942898b060a221d7c5bf002a280c08883af0e22143c2b0858306aa0302326c68b0bca158c32841dd8b8207742dd4555869206f40dd82f1025d03162e381ea811f292c012838307fa005409f805f09321934062808f0aa91c1e21b82330c3112f615584bd055904e62c181388deb12c4257853109d60302180c587108d052e2e186550706007c104812305560494180804902951bc621b826a8d070a44101836504f111e6116821285cf11d423c82e70c6d12f6177895b097a1a0c09540ff853a03fa377c0e5086a0ad2374c4310fd104e600f83ad1d8e1234141403b827200ea370c5d11a011b760ac834d02b91b6e034801702da1ea454a834d02b11b5e00b816d0f06071c22c46ad8c4e14b431146a18b9e37f209dc52502751a7e73b8e43157e0e42344c43704723ae2315c3dd03be265a2cfc0010b3d090e2a28243096518866ff85cb1c0103d607a80aa8c1f14d450545e18eee192435b86ae8b6313344ef40a5814a12ca2d6c26d14ee028a121c5b50a8a01dc12145a78a2a047a2cfc16d0191163e2598243848612c22bac2ab108204aa2b8c0750adb3c04049c09313c50a4e14986d689030a7c17880bc88b712043d38e8708b5155614981028a5b0d6436a452186ce1b521d8c421084616d400183b0813b11a43008083098a12fc04e80c1000e1bc2286c5bf10a2397c3fb800105fe264c4ce44298466069439b87331c8638ac3b58429082d142e1a4812e81db14042c780ec807300e441b4509899e12ba282c3f90e8d137e18085211d3101260248e9a8997158424a80c0807f126401f448b8cd6264a076c48b01d9124e249822f04723032249cbf704663472247c48d1d9511f627884b286570cac1a580bc88f311d41a1446380ea)) (q (ReplayFast.packedGroup 6 0x204429b8601084a14fc0438115097a334a0edc1db1276077c6b241f9821200ea08ac921022a11a43008205164a26643a0411588d2045436a412d821233aa08ac20f00761284234860103f201dc29f8537032e10940438115041611441e285a9092e13ec31386230da619ac13c8291150d045601d8087022a042466185cf19c9021e23486010106020409680c1078a13b4043411580761284234838b00ee204429b8491134e18042348077084a060401388110a7e14dc490838b023e053c08a85a908a1045601d84a108d2180408a80c1078a125c27d88ab0559047e0928939023d124623480771022248448382c706b2221201dc46900761b52206c5f30921046e21b8942807701dc01d409d97f2348404e8233023505a621b811a813b10dc5fc403b813a05a401d8469164a1804212855b07160d6426c4381847208bc60743598302009c2348601084a24841c38165120e0b1c57582a9078a0e040c7c14f023900ee2348601084a156c04e838b070e00ec25e83590562103424b84510a5a063c2dd452d8c0210342348425092e24841e2832b0e810ac62348601084a156c0c08027032e0e2c0fc853f0562082c22883c5092e189c31186830cd62a1a1b9cdb90d7236d21acc03b0c020e1c53842b188d2180429f82050416229208dc373072100ee2348601032e05a40fc803b1b06327408d8751056212f46d942b184b61f5473e8d4305270c0c548411b813a05a40c08027179e07e464e860108d2109421587011cee0e441e783c50af6021c27684bd03260ac46d9408790da11a4300840d092e066201dc60108d205a40cb8181004e00ec2e78ba880770274300846902d2065c0c08027084a10ac2ad838b124207e41ee865d0ee21bec2e7811b0a5a189c311840d06b20a4c602808701ca00ea149c1f90a7e180423481970302009c212819309da0f1414984bd128a1a42296c1e1092e1bac3488450810f19743b986ff01ca021c0b0811e881b21b423486010c4e188c206852c82fb1074258416982fa11a45928169000e204429c84ab104d05f643684690c0205f42cd8531079221f4003874f084914c62cd886d08d2180424d86270c4612bc279852c82fb05f4258441d8a7222ca0bec5390a62296c060416988d218041e48a7309de12ac2658420813b11a4300817d02d2020c04e80071022109429c8531025a030427483c4813b027420e818082d321b4234860102d21094210800700da14e429883c914e61444279894709361ab20b4c86d08d218040b48a73078a001c24a88110a72082c26586f503330664330416990da11a430084f309de13a40b483c9000e2044440874f892e1ab20b4c4ef02d2132c258417d88d205f436ac077102105f6424886d08d218042ad853f02fa020c040812d018219841e284ed033314b436a862706ce24a20bec469109205f401381990a4a21b430081f9070e32046ee8d63097a365c3a783031b2e27d415582af058624c23a7ce7d0e9e1a042e789731bae05946ec484988d221224a6c1df0ff1251e06084510af610823ccc7990721250e73c898e8f5712dc3d58e96927b042466d493b83ae076a49cc2f9134524c66b18d97177234a40eb85a69257084c119822f17e924860018001030121b6234845e881b11a4300840d0afe29cc0038810810311a41f385bf010221b44d8428d8c022642128cedb051a0942040c60108d202020f4c7510e921c043da808901da185a0f3c1e703d202f23ebc22d1cd61f5a48ec3e710cd1a162f2868512f924662178618922716f4016813313aa0b5416d80bd05760aac1988656921733cc25b8cee92130e547868773055e38ac51f4907858e0aaa395c1a51e1a1cdc25a8e430e55074e00381d2882710bc723841291eb0c2c47a48d391a6172c2e78c0891ff16d431288e10b121b5247ac333044123ce4798c090ba23002479c5d50ba6308a0cfc22f033d23ae11787f891d32f9c2178bea8b5f388c16185af028a0aaa123c01d048d23960848be086ef00b41bb41ef91b207ba471c10917cd1f8629c8531089212ba3efc0250d5519fe0848be28c7b307c0848be8898f048c08e86f30fc10f3626380c085eb12c42de82ab03720bd21b7c2bb0c7d0d8e717842f0fbd0c3e1b1836f061e17fc31e43378d2a0cdc48c431386d21abc187869482970b1c0a5413185be04c474a800901450bde19d83cc826309b42da82df12d6028c15482ad05ee001c1898130879b19fc1e648d9857e239a46bc24301a9234e60385d3186123461568ac7055523361eb870e8cdf26bc732821288f3095c23c4653845a1e820c8c43112fe06422f0c01714250d7e2da807510ea178217ac4af0552194c17a866f06bd21a63bc886886571454440421f85ee0caa050c0a1043d226e17c812a8d1f010447140e180de03822fdc2f1113516162da81f50d1e19e42c285fb09f3144427c47f5886e08e403f87f4807f01e403e839308de231c13881530cc600fc06e48cb88a6290a464c1ef14951d76179875c918b167c72648c180d22a6245ec3871e351d0e2da82df15d2088407382aa815302a405582290e8522de18988b595de02f2192ce4f01ba00040a380aa863f16d419241d1805a07444a3831e8c7f246415482d5017918f615686b305560cdc17780bc8c7718ec31e89630c8225e231ec63f0c7a259231dc93d1276) (ReplayFast.packedGroup 6 0x13a41f58222877b12bc25983c50a2e14f429a83ee846300b408a884705ee060427481c5879a08840e283bd0876187c118443b877a218421d85eb0ff910ee21d8624838b00b41e481c50bd217cc481861d039d071601686370c4607142da85f685ff060427482ff005a211c16d82d5160211d646c80bc850f10cc143439989d20bfe30783c6850f21ec29a8832845739345f74223818214d41158003044508ae0b8822a844705c436e4203818214d425685650db9026604c85bd040618c406085350731080e2fa85f905fe1a0c10185210c51026604c8631018214d414386dc813310ec35640718b3629aa027c385112e11d4433807104e200ac47080db0446126c027809911bd0b2e1658048924b20d420b489180de2242490c0b319e9244e1f48866921b10ac59148858ca6221473b89f2920b174c2e78e0c8e9f13bc3a748ff9182031c34848f182122e222a0c06f0a8206140ac48bf896a3c5a45ec10917c922ce0848ce29157042466b48a59bd222760848cec8ca71d4439b865290bf217c3a446df86361b7c4424891870639b2445c55b088d221e13380bc910b2aec3c387911caa21fe376865290eb19ac64f486d855e3c320d8c453036121a62a088ec909f213c6d546d1821233e2177c5ff063a1ec448389ab0da21b343d88f0105de23c242ece670fa9164e2c98308909f399c35048498b9a3102204c0350a120bd448382c70811210e2e785d31a0115761d783fd041237d21b4c6cd0bfe0da4358855d0d8d20b611f80bc875316fc1d446b58dda2432302c5cf185516262e78e0283b306fc0eb81d88a9317241ce407f847201fc445415f910e057a22fc10919a9057e22f80770a92181418e815f0b121ad20afcf01063a23b40af482b82ca310a414c4b509610a8602f82a10bf91a8612d87d48cc7005c45e459d8ba61a82077c01b087e3af449285bf01de0eb2198c07104e2198a18dc22d08622422094c129006a241c198869a85f7167447f42218d26217417d82a8812724dc04980070c0e0c6c49b82db04420aaa413c5251d191ff630d89028aef00a413189a4862307dc2bb831107e61c442de861f0bf110360168867127e103437147d3907a02f22d6c6ed03110fee01683fb0c0628dc051826d143a103417b862487f7180c2d6436f87f60dbc1e38b0085eb0b1c26782f48f57114c3d1422184da073c07382208ee300b44e04757886208b450482150f1e1caa187c30f01791a9e3538418879b06042778a5d005a0f323a7c0c107d6065237ac2150dd73aac4b940919c5e0244324457f8afe108a36ac5c30741159e50b89728437086c26b86750ace25f2354c4b713911a3621780b88cf72bbc33d4685847226fc0d0467b80d609843e98875017919ce117866a8cdf08bc12d866e866f0cdc4a0466b885e1a1425a83631e1a1adc157874c8cd308bc337465d8b7a0e242dd84cf006a1aa44be421b89ae1d5a0dbc20907fa06da0fcc3e5099a220c013821b117213bc44081f88a1b1fdc02c850d145d196621889768bcb1fac3e645b3885e2352260c00f09810f2e217822f106a242436f8416832b00ac0ca83ca8b4f0c0c4834539855e169a1b7ceaf06dd14c600b8a9485770aec155445d90562a420dbc01f11220b1c26b845c828b1794239874c803307b4162803905d606dc1558019028a22fa296c01d105113ee598834b0b6513d62e383a089db0b1c0088abc832b06541e443cd92260fc41e644c1870a196224fc4c1093d0fee299839887db009c06083c707da0f22105c3fb0415131624687fc83e302f40f882e088bb137c09140d9830a03620cec19d09d22152224cb8b02122f3a0cac4e90329108e33989350cf51086210848681070f8c22e8083084611220eccba9179e07645cd449f8dea14e425844738662253a058c01b016111262da83ac87cb007c266866907560fa400f83e5099a13bc1d583e3077a20cc060855f023d108e00083c8881701dc2a2840b08450f9625f83e50756000445c41078ac2112204dc29d0932026c0268106884300044ce43dd8d7237b21d8c50f105905f627484ef040a05f421085b5076105f6274845d106205f21d8c4ef09d208141d883e307ba26da1d8c4ef09d20814418841d07611086041841d084111ae119838117f111a61d78bb0881711ac346408d899a02321eec00107590a1670786b91c15023600a83e904360eac142808c86ef03041bb83dd0b7e102a1fbc44312a90f7600d84c5093d0dde2628842852b3b4414a829f10c10d6631a8626856308bc4a6421b87c6009c44e848d136d040627a810084170fdc0604205887a213a0fcc9fb0181065e239816683131e444344181895e0ddc2594115923e13cc1bb84ae810f0fa4104403b897a04540fc8469124200ec043818104360624013806d1022065c66d82c706b21e0a0cbc38b094218e44d3816d023d0606234860100ee109421588110a4a06040138087022a00ec0cb83cf078a136c10583dd021233643d58204841704245c1420588d201dc40885370a7e180421280870716045401d84a1070e082c22883c50b5213ec1588a4f0b75065e234860100ee109440885370a7e14940cb80870716045401d84a1040a12441058451078a16a424b84db09f62414372893c8923042466c42058212173c66040878076042404341db83b621fa043c46900ee))) (q (q (ReplayFast.packedGroup 6 0x5de0bb809507b505de01d8177010600ac0c080950b960f346bd41db82d60aea0c0c09513f905f61018ce482ef020c542813b8b96355a09bc03b1b29045641a87a4813308cc11c8d08812b2a14041408d8e4e3a62041c03b010613d404180df011a020c1688095120902360418095011a04ec6bf84f30e2e108c23582c8811b020c32d813b03b5020e04c808d010605f43f084b2811b0e7c04c801f0656023204cc03b0131041e2a280770b1d026604a8099020e04540bb8d40820f0e7c0838d0f0b9e34f208ac39f020e174c6874107805a1aac0c088471a8213bc33b81150b9634f204cc095013231fc08381f918c60c3c2e98c9909e6247c14384af140631c42ac8b75045e26bc39b8e77026d0c3e04a896703f3025401686ab0302211c64c833b022a172c64a4107812a0264083802d108e3abc16a830f012a02641b78106813302541cf813b06ba02641fb828703f20f942e78e0d0e2a009c5e581d7109e1e3c47541f99af635fc27987170e2a247c2578027096a2e9c11d82af05562bbc0fc43f79ac20fbe2e78dd286bb04ec1cf83ef01330a1c307835d09d213bc04c43ef827602542e585d31af50fae2e58cf8861f113c4ea8533061d0dbe2a4802d11720dbc42343e58b9e36aa0ccc51d0bed041e1778c62811b0c9c2d881070742023426683e51d1a16d425782c1091e04f40cc8497029e188c19d82ac85930b2412343e387c60ab2123c1db005a16bc12343e389ee056a1dec3e307ed0cae26683e51d1a12bc3a0844306550b862048128826b0dfc5708690812b025409a82d18e2e0b2612f8715123e009c1618a9103f3053c4c44135812a04d40df81db85862a4400e82a906920b843ae828705a61c120e1c1bb15e606f2021c2c9008502561cf81f9012a070c09a83bd0b62173c64141c383f202540e181350b620ef42e78d2a838702542798509012a07e42d88135140e1c5401381bf03b613cc257891f050e156438a80270e2e2bbc2618697078e19e443e82d115d60fbc1e1825b0b9e070c60c84e70e750f0e2e78d98877b281c04a435d877a12ba0fcc09502ef13cc24e40958252025409a81bf02ee025409a8a1506ba0f0c04a8c8507960a1c63c40958252025409a83eb06f6174c14385cf1b7a1a8411787491caa26bc0fc8bd687d7025409a837b026a02541ae83850b9216ec30185cf1b7a0f2c6f0435d8ba604d204ac135078602541e1835d0ba634b21aec5d30312280437681c506ba34945fd825b131d0f0e286810713220f9c000861b079102661e380c107d6026204ac135093a02542e9840f1bca379c35c81c511b20d746cd8aff1836093c225822f086a255a04ac40f038a236457f835d049e112c2e9842f079637046e18c130d7202521aec4ef002e286c36d816d004e0f0c1ae811e893b12cc2578559077b130c1e383bc86f7174c2e78d4a820f143442881070c620dea211ca7f0845041e2868631020d118635c89188847111c24a848d07890c9614b81ce835b06b444680bc844702f413288c88407172c6744135827604d20c7c2d505b624040b58720827700b442382d505b6060427784e911b202f4580826508c223241114135873e04d209bc4af0a2e130c1e34135864a04ec256891f0a7a13cc25785590e2a009c003871715de16c428484c31d32330c62f8ba308460f1c10186f710fa125424e83ef17fe039409a8a910586063a09ac20703b604dc09a8838895b281c09d446b8e2a009c38b8385118a0fbc43e413b827611ac29085251d1a12b2290c13b08d6148429685c70959148614385cb1ad2356c68b83e508562492256c5cb1ad104ee09d8287064a12b42908525096212cc25a84ef02ee172c6ad81891c5e1c0c37687730db61e2c21d88d28a4338f425a82c3152212c40a78e58895b04ec14385cb0959145e2578723078912b66ad83cb1a2d04ee1928d8f02762364296801d05862a442e282a90692362c52386b90e961ee4560891888d70c9409d845d1ac910ee3d28435131e02ec1d3417982f22302214c6b9086a184a01ec5db0bba00f2192c0df064910860598cb0864b175c1cf813a85e3019c19241d983360762094c2f5025107c617881f087e7083c235430b861622da16cc2d90b090fb603485e0873310d4214419d833a19421bdc4bf10610bfe757863e8193000406442918baa167210cc4ab0431020e21c8082843f0a4410f423189d21d3a027c603009d041e4ce8e8b08420004238810710a1024635c809082770bfc09d82311aae0a1e03a89e306f615ca118c02d030213a4143802d08c631d46918d99108e0b6c16a838903121c0c46c8e4d017a3044132885911922eca09dc83f05fe08c41cc813b038a342209dc1c518ba071421783ed095e04ec25943ed89d2062438183ed0a4a14d472583c7079e02621f6c4ef09d21b6c5058bfd07da21645d0439985fe08c46a781c58c060d7c4814115805a211c52e8115038a060217fc2ff0732344c1f9883507ca14ec74643f385fe0e6468983cb1ac90fbe03483e1093a2ada1e6c3890eae3934603439985fe0e6441f8d0b079a12bc1de84b50f550f36685820f09d20f3404c8453078e1e8c29a8828879b13bc27483eb07e6088a1ccc2ff079a114c1cc84b30a4a20d420c439985fe0e641e6c20f0e220ef41e6809989e613bc27487110792001c04c43cd89de) (ReplayFast.packedGroup 6 0xec2d086f300a20ea2082c0a3020a056c084817d047a0a54084802d1a021f2c5f78015007a2e3a14ac02d0212172c3e58bed045a10d41c6423d821233740e7c109035f172c66c415b821200ec67e803b07d5041608a81091a0e172c68140a3805a0454098826d0c0606bc51b80a3020a000c16d82f70c4a120447a823d07f60c444c4411582be0454049879d0b0e11e42478de8822b3abc01681d105aa04544ea87d2822b0e7408a88db0b9104562ff81d1005a1e744e88433052a2254476858f08a6073c08a859d005a199472184190a4a0c74359833d02b5167670185cb1c0d0456016810906f202cc08a87cb17dd0de61f58cfc839f1e740168433052a22542ff8eaf073a07441bc859d0212073c6db459d99b2172c66e458f805a1a721bcc26d146e1d0c1bc458788be367a2c2c9d71b8d0d761d9835c8b07174465e431f8d9a0c7c25845658b9a35322b1c5cd1a8515262e885cd1bc10ec61c383b08a77115c3d2429f80ea0a7a285c5330856142a299c22f0846197c46e45218d16193c33a8afe863f1abc2b1831e8a2f173463a41278b7e049a287c6f1130a1c1a285c427143d14262e180d489fb115c1eb87ec89e716d41d044ef8a263a62274c38902fd09f63e7887304f9139e29286dc89c3216421a86b90e021ee4211438d8a560e3226bc60101dd0b2e00b84d704121e0c1658740897f30342498435163507e621888590cbe07e2180c7a51566216214fc60304da28dc05180570a16089a106c06d102903fe0ac83010db9022611c8437011100f6072822d005a22b439887330df638ac01e821304ae218410680ff053e0a5c42b42038856080a256cdf30b9637da24ec43704f90f062b084d8817f1d4c0c44085817e0f04042440d8ba217346a5409782d6025a09dcd9d0ba236ba06dce130ba237c2046c08d1bde172c6f5408d8ba217347064055881a015409d808d0f3a036c2358d9e839f266c08bc5cb1b65036e06d813b093a0234256811704ea1b8c014808d01b607543ce85ff097e073c0598dda897f174470344ad8f3a127e2e88d46893b04ec0468de900521aac247c0b31bed04ee09d845f011a04ec24741178052045a247c0290d56036c23cc10907b72484676413b827600a4355816f8ba205ba17fc5d10b9a36f209dc08d07b6236c01486ab09fa17fc37185e304ea174423c813b0b9216ec17f84e104c50bfe40282ff052e08bc40142ff85fe069c15288030422202209dc0290d56036c7148275020a17fc371848f053e189c2e684531c1a04ec618448f9d5e1f4a23cc08d0dc6178c01486ab1d5e20f40f8444f8b9a36aa0cfc22f14a6067a211c22f0c310f6e04680db0f3a0f6a1fbc4310d3d073e11787e7085e1cbc1df416f8212337204dc10919f902362068121005205bc355809b07ee108c2278df70b9637cc13a808d030a073a227c02900aa1aac227846b8ba236da227c0290d5604840b7844f005217443eb8bd30ef21bc2227c5d11859108e04d816f024234c413a85cd039e350c0c2808c87ef026c014806f10a61aac6e381ef8ba2376a04dc029024205bc02a809b01b607bc1fb841d021233b466a8be90a5608b43ec8aba87ef0484014816f0d5609d40e78185011a0c9608482638b9a1b820f7c02900de214c4eb802900de214c0908275039e061404681090b9a339204dc121013605be2f186e305b607ba090c06f0052005c0b68335108e236416a80bd04c60c943ac409b80521aac13a81cf030a02341fb89d8811b178c16d82750052041437186ab00de15dc0f8816b057e05bc0ae802904ea04144c4809b0a9616842ac808d0241106e0c2854a84d733a41358b8e839f01bc01480e101ae106c0e7441d821233da205c55b0a951026078800f00b50fde18b85d11a9504ce09982db05aa076a0ccc1990bf1036e488809b80e611bc13a83930052036c04d81ce87b7042465b842119790f060b08a9c86ef0c642b989e3158e230429e88ec86bb0f5c1e043419cee1bc2174c8190181049e00d82e9097e049c259853d06ee110c1a0412789e20d7409343cd8a8a12c4259850f09fe160c39243b180ee05fa1bdc5990db90dbe05e842b01e602aa1aec3f507610cae78089e910d23bf210cc21909fe161c0ac431b80523bc2187c07710a50b8e19e86c1057e2622168c3b91a5e235c164c9d91a610aee0848cb6848f042465e42318c0201b41ec858f093e1072101c427075905d600d8069088a05d2003c003000e207a0fcc0e50fea08e40ea86170e1218b458c413b82761992052c431014906b60848cc6802b00541f48027009e220c1e48583103a16a402e4195845a08520c8c01102e204920bbc04f1a22118c690405d8a2a168402e413b9c861e92052c19112ee07543a8847910c1025609d8d5a810727dc70b85cf1b0d013e041802b0e2a020c0158117009e020c01580a4809f020c0278095010600ac1c281ac812b080c0418531012a183c20582e3032902560fc890503f20dec0bb809503f2020c29882030462091c116843106361cac25a82af095e12c41548a7b0555091e0df88d28463173c6de41f9812a05dc0418531150a07e2101c81b010507e668b8d5b18121b7c01d8d7e812b05dc6f080950b9e35a20bbc08300560e140bb81ad8d9e091a0c0c2b705b606b20bbc083009e174c041802b02ee0296052860f0461)) (q (ReplayFast.packedGroup 6 0x5f40848cd502fa0414084810b02b600b442382db05aa076c4ea81ae82b700b41c2803d19b612dc66f852b1c9a28145f2410b80ae05f4455410582fa196c02b8109020a0f6c66a4105821205f401e8057063a1ec415781050166074416a802d1d5e20f40858907017a2e2467d89d5096e248c67c41058f620abc18e81d105aa00b4757883d0216241c05e8b8319b6275425b892319b1023e01686ab19f9015e047803b00ae32240828ca105be0ab438685cd193a0c54097c6091169041601d85d11911015e1d88057059618041c3803d011e015c082812f02be083c0ad81651c3a2f4c70d83d7045e1ae42878c2d00ee05b41ec80170406095416a842b13120abc75c415b85960a7a097c5d1020b015c01d808f020a0b2c6fb4105876200ec047803d00ae057c6fc85cb1be60414047803b177e015c01e8601070e05946fa820f0d7204bc1018c1e820b00ec5df8601070e057c6fc85cb1be605946fa82d5045e1ae40828001025e307c0b6820d131210ac58b412f886e14ca082c6651c9a1c0424e8c1e80af00f4047810502fe067c02b8db705be1f7c1548bb1055e0f5c2e68db30c121a240d383ed181d015e03c826904da04c402b815b12b6073418781f5025d067e3ce80931b6d05fe04785d10209056e13680790b4a09a430082d5017a0bec06a4105807605f46cf408f870e00f4300808f020a04242e8815b0c72311416f87df055203545b882af00660f5c3448bd882b720ac4244115987204c46224105811e057c01e81050ba201dc084815b096e067c2e6838702fe04541eb88cd0ee61de43ba8e2b0ed61fac735877703de129c12c84db05be0aa43b082af0f2909662e68ac3047708bc4b987d50d7206840d28305060e096430a842305ca120c3b341ef896e1b9446588ba822b2e3c08a8b8a833f04241658d0682b7042430083870b9a056c0b287c904c5056e6828cff022b0b7c57782ad0e1a0ac2082c08f02be00f40848105096e17440be8cdf19ba0b7c3ef82a917060abc139898c820b18041c3817d19b605940cf408f80761f040af803d011e042408284b7022a00ec67a8aef141e0ec416f82af057e2e1c156823b062a056c67841158212041425b8115041e00ec1d88b870b9633c40f783010622080c5f44311845a039421b89c507290c0600083b10c0200ec16a822f0d7220ec5f4816d041a2624215886c83df01dc300803b0cc627545f4822d0fae205c3bc82db05aa0e5405e842b08b213942124115807633da082c03b19e604143e48cf4820b180401d838719e60594082408f807604240be8cd4807b023c01e811503de0b7c0988d9705b30b641544115822a0b7c01e808f02620aa4156870d055e0c0c577882f0b9a3664158c31502b7182405e4115811e00f408485d119d1023e01e815b022a1f7c047830e822b056c01e817d022a0ecc14a82b105970b7c17b42b18b9a36ca08ac03d02b604542e88ca0822b00f40ad8311022a0ac42e88bd31c0e115c18082cb18590ac60be846b0ba22f4c70e8e071c3617342708e17185a006c1584115807a056c0be83110c02142423585d117a6387470d85cd0d72385c2df84d7185a01dc08a43118f3a17fc4c8830f8ba20a7e2e68e1682b700f40ad87df011e0c920adc03d076605f40ad829f052b0b7c14a429f85be0a7c17bca0f05b30ab41578303105d056e01e815b02df1744519415b807a05f40b7815b05b2174404d845702122e3c1808bef05970b2c3e542d985b20c942e8809b0212115c6838b8f1a0a08bc180852b17de1bd4181820311821ea42c088ec85b317fc4c8832482b7056c30082df05520abc1568303105e264414fc109033f173466c415b851a0c9208ac50b10a5042e757883d108e0b54111403d807a25d401e810b1142014408a8ca10b96327208ac8a100a204244508c410b963112085cc8101df042461d403d822a00f40ad8df91b8e0a7c16f81311b3e08bc085802501de0aa41568bbf1be60abc18181df033d0a7e6fc84ad053e03be077814b1be903be4618d9f0002023c5df86b901de37a42708c1f056305b410182db05aa262415288c10f520a9e2c08186840718241f6824d065a0ccc15340ef800216fc30080ef0406307a14fc9d51bf20a7c6cf808f177e1f2c0998c1f1bea13841878de882fb09b4301896082b700f40ad89d705be05f414ac9910c120b64386823d855a0c5405e417d82620b7c3558025055a0c0c22f810919e20ac45c3415b807a04544eb815b0b7e05f414688c308be10740848ced047a33b42958001045e0b2c67986f506061ea446087550b02152a11ec08f170e10745f4852b11121384181890719e5080e101853282fb056c04789d5061e05f420e81330f9604245c38be919da1384679417d853e117a0adc109025b33d4082c5cb19e1028e6d285cb1b4100f601686ab022a041401e805106222ee4051803b1ba200b44ea838502661ebc6ec8d9709c2377201ec0a3020a045401e8dd70b96376a01ec15b02fa04b4016823d1c2e1f2c00a8c2d007a2f4a11ec02d0f9600542e58c2b179e052c2708e1482fb36cc2e58db682b700ec6d48e03005a1f2c00a8c25007a2f22096ce190b963872082c0a3020a014408a812d02b60424669802d13aa0c441c28b850266393467384e117cd056e01d88b2825b04b4028c02d07ce207440f83e707e2) (ReplayFast.packedGroup 6 0x32cc65f87df05522dfc15783d701b632dc06a85cd115212dc139870e81b7115c2958412812704244508cb480af042401e8c35007a091c01e80570212160a02bc0db007a024c0848cb302fa015c65a8b7f196e32c465f8385005a14ac7268be1086221ac55d4057894232d43f180568127036c01e80930212108465b40db8ba200f4052c03b13b1014601e80a51a8e014401e85d11a61029601e824700a204242e8803d1969026e181830d062a085c05e82571379014601e80510136351c2e58d42813700f4123803d00a2042402bc5cb197100f601e805701360b7c1568315059604c4129804f014a0b7c09740a58a2e31ba04dc03d00ae026c0be80a511ae036c08c83cb193104662e8804f0796321a06dcc85009e174463e40a5809e2a6a04dc03d00ae013c41f868680af015c16f82d90135015e052803d0136015c1cf81290ba2036c22b83cb05b220d416d82d50a76106446c82231836149400b816d158e262206dc5d111ae0e7c107804f01b638446ea88d9045e0b6435c8aff05b60b5404782231852046400b816d07ae0b044c484b5055e0e92052c03d0136029402b4119979a071c61440a591ae20fc027808d08ae20d4052410b85ea172205fc1190961026e02b803d0136094c09888d705be0ab418a80bf02161f7c2e6812f1b3213f45d9411982321b72085c13105be04bc22740bf807a026c09888d70f3a015c41f844f08ae02fa082c4af0c9619e205fc5cd0d5608dc16f82ad0606283c1cd8dbb1b7e1b2435c86a30fde390c052c8270831026e0be803d11ae015c02785d102760bfc22b883f1b3610bc27e87e9176a28041e78025038e07dc537801109da0d841504065804a211c16d82d511b2088a02bc03d00ae026c03282cb07960412032c09b00ae00f403280a5141e0b7c3ef8131055e00f40278baf085e02fc3158c0d0406368204dc03d0216015c165809a821700f402b809b0216103c0278dcd073e013c16c84f3099a20fc74684af0a7a13fc19d85a90e3a1982085c2cb020b013c46b8dee8137013c032809b014a04c46c9804f0d5600041938da30fbe2ebc16f82ad0606283c15786b9097e049c157839b1b421b2444c8a170d450296027817d1b49026e04d8da70262380204dc0930f3a3692032c8d7009e056c0988dee80af00f402b806507960e7c32d840f009e28040be8da711b204a457f8da30d72026c606806180d2005c0b686d700c2086204dc239011d019601e805701360e7c117804f106a04142e5810b014a0b6416a883f182a071c00b816d02520b044c48dcb096a0abc032411585b60b540e4889f017902960278dc9014a3082085c04f073210d43d282af082e114c15582a911ce1494181831505aa12cc13e8223017a0cec5e082650c6618a2082c65b009e373c41f86208137196c0be809a814b133436b84ae8137013c6c9883f0145015e01e839f0cb6015c46b817d007a23640278d9d1be20e2411781290d2a02346f686b9011e30740e380691c9a05b41018017066a0b0416a81f1096a130c05e8989121208841528ac70856227c460853d0b3e0d5a047c38b00f610dc127844b12ad015e01e865b009e235c6e2804f107e023201ec08f013600f42e88ca105be04c417b8c72807b026c0478c8900ae324c01e84630ee231ca04dc0a50136023c02b803d0216041416f8a0f0fbe0ab41578303105e04c427e8bb0820b015c04780a5007a026c085817d020a36da085ce0705be04c417b8da8820b115c27e87e7004a2f4a052c5d10137023c04d80a51bee0b7c09882f71b3d0296047809b00ae00f401686ab020a00b41c284631b6e02947268c2c820b00b43558e0681370414047803d0136042c0be8115000200945df85cb1be604cc2de81f9183e1f74163816d0f8904ce047810b007a041404d8df902fa367c08a8025177e37d4117842f0d7213841b189cd117e307a08ac115108e0b6c16a81db13aa295a08acd9f1bf237d4332822f085e172c721881708c237cc20b82d50f762754292816b0f521f5c60f410b8136041408a808f007a118c01683850e521ee42e58db313aa3934099838106e6246204dc105011e015c01e8de9005a042c0b7884705b60b5404d81da82df36a401683851c12381435c8e4d184a1f5c3dd87068217118c6f4410580ae023c08280b3021504563b8803c8217024c6cf81d105aa00b47578093107a02f44ea8116820b37a40e882d51d5e00b441e80bd013727542e58e02811f026c04781090ba20454165808f02de026e08582cb011e026c01e810b020a042422b85cd033e3404683852b08321e1c3c687911caa1dbc3da86810dda06bc3ee8a6f1a0a23345c741af9a0e0e2c16d82d5035e241c46c830304461a9410a861104d506be6838ac3047634120cfceaf1e020b5441e822309fa2e3a085c03d011e026c084810b0fbe04c427e8b8282170424082819e8137042c165810500ae026a047c1af059604140848cf5007a041404781af02120e1401680a5045506be0828109033e04c4355802d19a9067e0be8cdc811f041402b8109011e33b20adcdaf11423672082c5d1007a015c082810902b6067c6768cf7035e242c4e441af845e169c50c419f82b600f43b8815b007a015c084865b033e00b442382db05aa076c4ea8378833f33ec25b802d070a39345f587d70ef205fe21b839482b7)))) (q (q (q (ReplayFast.packedGroup 6 0x7c61e38e8a8137007c04d41ef8212210a0e4c45d0391078e2e785d503b733c40848df2808f1f2c02382d283a7173c2ea8df283a3174c2ea8c8e82fb174c0be41cd8b9e17546994057837e174c02b8d36839307242ea82c8839301841c1801f0365071e2e785d51bfd07162e7803b1b5506be0e18988833f174c2ea8da482fb175470041798c0e0cda0bbc04f134d028e17f80a282eb168c0ba416f809e18320b5c0671295056e02784ec824f0144341411f862e0182064c023081102be00b874080ff0154688404383f6010a01ec19b0079015602a805080e30184038807f092236ca03fc07f015e04242348d9e815f2e0c1d78cd480ff007c0648d9f07ce121c428842b0ac2134403f83c7015e303a064c01f021233541f3848710a210ac2b084d100fe0f1c5f280af878a110c08040a5855e0c0c2b381a280e32bbc12d822f0d4221743a88749055e390c72a87b505560aa44d781a10606075403880a5018610d40648df3015e30aa064c52b0212049c67f40c38846105c35c852b1c29029600f80a50856121c09f88af177d029621184170d7214ac2ae8bd080e301c470c81091a0501c600f80710c5a18cc4e1818b085604fc4c440718b7e1fdc2fc83fd178d01860308051189201c4629804f159501c64ed806180c202940288d1105de018405280c31a6205ac052806100a234440388907058e173c2e98d43028a351a038c28700c202940ad8d29018634c41c280511a22348412d80711736009c7268bf9086228241f9821280e302940308d2100e2018405280511a22348412d86ef17f101c603080c3014a34c40288d111a92056c6948d4502da01a400b8031081e032429286db0b2e01c2064c42f02da0e1472680170062103c71d8127096a0c0c08f87a908e2102c064415b80c2030c0528d3102b605ae01d8d3a82b70a1c0528061018634c40288d1102d6056c5cd416b875e05aa0adc061014a01446888d2104b61bbc5fc80610186029469880511a22056c0b5c5cf1a85056e00f848710a2158422184d1078e3a2c08085d31a8d029602880a50fe104d62a586da814b030c09a80a511b6241c16385cf0ba634cc0a28d36826b0a1c05288db014a04d401d8907058e173c2e98d3d028a350209ac0a5120e1f741638303015e042465f8be1196214ac44440af802e01a40b682d314ce0bcc4c440a5814a20f40288135063a210478085ff147a02ba09ac0a5063a0da2099c50d0c621132098c5ff0d9a0c74057412980d205b419540a5818602944ec41278dd639f2052c0a5024e04a2097c67b1d2904a60848cb3197e1aa465d4127838a174c2e781270212173c00f8be1196232e412d83af090e2dfc21580e50569049e084801b197232f42438851088a110c2688119878e04047454105931e3a1438340a58576030c05240db8c020592061c06100a2030c2ea87f08187175468840bf803e10e421e809b850614140604061809e026c03080511a1a173c41f8d3281370144030883f0771024e23e86dc80c3024c0278061050e3472049c06100a20a1c2ea8d0880c3018402780511a1a024c46b8d2e8127013c107840f0c1e024c4998229026a124a049c04f0b5a349a030c39f00a2175404980510baa342c68c83b908ae16cc3c487870f1a1e44738876f0f6a1a0437680511a1610bc03087bd1a2a1ae423087b30c262fc4316809b042e030c1818178813708a435c8257042225cc35185250d9212cc258847d0c5213ac262837e8127235c6874061809e015c68685d31a6d015e2ea85d11a2d01460308057007a024c02888a1189e0a5406d409380c2015c01e804f189e20fc06d4061807a015c030805111420b2402b806100a200f445082950126015c02888a1052a00f42e681091a85018602b803d00c2013c0be8d1d107e173469140938b9a32e2030c057007a0e7c46b804f00c234e4697809305be283c35587df055a000411b83031a6a20fc35c839b020a1b2412286a30fca1ed43d984cd0e822fda049c04f1a6e20fc0f1406180ae00f446b883f012600f402b8061141e0b7c156883f0d5608dc1cd86c906060e7c22b8565104e1a9a030c83f0819015e01e806100ae314c0278c4f0136174462c4061817e015c01e81bf00c234c40bb806100ae00f405f8d31005a211c16a82db007634ec1c288d91c9a088c05e8bf917362c04229886e80c302fc01e804f00c205f468e4061817e026c01e820f009e349c02788d71a5e0e7c69c8a0111b204a43608d350d7201845fb8493011d01860278060817f026c01e80bf0ba234b205fc03d013602fc03281190ba213f45cf411991ae17446a040bf807a026c02b849e8137015c01e80bf18a6313401e804f189e04c462588d718a2026c06dc5cd18a902fe02b803d01b602fc694804f1a4d02fe06d8057007a04c405f8d21009e347205fc0db05be015c01e8a0f0d561f7c15681d3000200b469888d71a5e026c08284f1017e12ac0a782c081b700f406d82df055a0c5412982df15de02f430485cd1a55036e01e813100ae036c69088d70fbe347c27e8b9481b700f402b80db08ae1f7c08c809b06ba1fb204dc2df055a18242d6809a82330b7c15683150e1a046206dc2df055a1c3418a80db11ae046657780bd0c12158a06dc2df055a0c543868aef017a1824049c5cd1a79015e01e805713b60424049879d05be) (ReplayFast.packedGroup 6 0x2edc577815b11b2004405e8dcb0d721ecc2118c15085601a40b689b28423175463e42018402011c2ea8584834f09340d38344820704245c740f78046030407b810284170e2426782c705ea16442b5882280e72bbc1c4892f00e615140e188d902da12cc3d4847d017a056427580f301a2034c0c982f08403235c1cf82008407151c18f420185c2080c02380170401080e105804705c20e244058203045e17546e58dcf176e1ae40eb89af11d61cd418182ab0eee05b41578a8b0581082e17080470403112c021820f049e0804105820d8d7e2a0c505420b841617546e7420b840608b42ea8dcb13763712101c0430baa349a100c5d5182906d62df863107ea11940da85f50bf619b431441fb8b9e175467841f989b62a341c740d980d203c4011847701b1019e03385ec83ef14ac43b41f5863215cc420835283df0c6403a815c8367174c2ea8dcc824f0e144584003800606ca050c5c7024e008c05041e38eaa152a0f0c3e302b207cc1a641d98442264c50641c7810211f20e1c2dd027d06d6318886482830b7436985aa827f0c5415640a183fa137453083fd027e044405081b4824f004c0fe84dd07fa177c0a0805e81c709dc44340038002000c4c784350f4a095c07183a68087218c16180430a5a170402785cf008e17546e48a910606007409381b702f630820d0c5f70bf214741ff84010c1e0ba201ac5c50386068412080348387071c01ac0350d36133c1678656837b0e242dd41a1803a0b3c0e181a08087218c02140818b3215ec2bf40438102010c2e785d50076037c6f94043810200ec2ea85cf00862a8445140438c02173c2ea82c3037a010c45141bd803a06fc0178af6814f04240ec4043803a2c2c2e08043037a262419c839308de029c12841db8076367a0ecc03b19a9020600e8039010205ee16182a905560d2400e816d11b20b4c3ae817b1311073621789730e32105a0e3c01d059a09240de40819476011c29685c1039a07640ed842f010218140e3852b0d1a173c61741c78b9e30ca040c5c1147600740cd81c70102173c2ea8e1513ba1ae4082825b027a32720e3c1c70a5617bc72480b90b9e17543c883cf1bf61bb44338233126632920e3ca3b003a173c0e38e1f096e08cc7178773027a38ac4998ca883b717040ed85cf184d076e2e085890b8228ec0cd85cf0fa20a1425b84370e161c1a0ecc047147614b40e685c103b2076c2e78dd683b7170402381db0b9e30620edc5c11476011c0ed85cf1bbe10d435c85ef111e1eca0edc5cf1bc507662e0804707dd07362e083c303c217041f2842f0b82073429580b90b9e293a0e6c5cf1b7d07262958a04836f10dc119885f0f9d053673b8e43029906862678870829b10c43c08aba827b0e140d941278baa173c06f8da0808f0bbc02340f5803e1344412405980ce110c07a4047808e13d402384cd003e0e0c09e8059101605b41604059808e0e84093814d0b7e1334258804f003e0684160814f05560abc2e785d5039a071c02c8c21073236820d0c13d1036011a09ec047074216fc02781bf03420a4426684af09d604f20d0c061029a011c26684af074216fc258857b0a4a049c027801f0a6a082c1d5842b0b9e175402c89251b4105364228046827b1334027801f005e0874429814d0961049e023835f0741029620384fe8137174c2ea8dee8103173c70c4047850e011a02cc5cf0baa37aa023c45d008e01642ea85cf051a076a038c5cf0baa3682023c04700b2078a023c059039206dc0238071010204fc088842b027a135404d84970baa21946d38c0d1b4607540d040818baa369c6068da31b3a07645d74071836e011c2eb80590706020440585d5033e36740388c6e810306dc02381c90b7e016400f81bf0baa067c6d38da31b3e36745d78aef0a56075c3e5816d005e26240528080808f16fc2eb8047024e0ff409f8111085604f425a84d109aa026c24b85d50bf217d40ea82010cfa1a4c4488059039207bc35080710e9237c46f687690bcd07be5ee8c8d03423242093c04700b207242ea8493024e307c5df8df91bd237d40ecc43503ae068635c8684824f22740938bc716d214ac1cc878f1111049e4d7873302121dac6798be919ee046635c87b2808f175c02c81c90706174c2ea8119101606841c1880b008e096c3e04047845e04fc21583fd0b7e270c31685f903aa14e402341198baa174c2df80590392049c08c81d9177d0466033801f045e04645de8def1be237b44d78aef0d721ccc3b5816d11b20cd41b78422823308bc2df81ef17862f1c29581190de907be2df81d983ae046447541a19bee37a40388c88824f01640df802f0f9504661818081803e1ea446087550835016601d80590392046404081e10296173c0e28dbf1b763044061c52b0d7210d411c8820810304640e48059029602041c080c307d2219c09340c383b2068439b87331c861dac2e78e031c3230ac21a80c28103007c1c181b3010107862e78db28233046400f8a95024f052c02c83b3037e173c0418e0300e2327208cc01f152a020602c81ef00b202042e786d08103173c02c814b076601c44b44059810206fc00f885109aa13441f38209090e0ebc48e805906ea0db4577824d0a1a125c0f086910899016624383af03ea04641aa84971d1601643fb848b024e18a20fac3af07ce16fc28686931095)) (q (ReplayFast.packedGroup 6 0x18642ec82290472191436c8cae803714ac3468cc30d72332c01886990c721284207801b152a0224657820703be05d42e586bf199e24b404081e2811314ac3468cc3077a06ac6608089060625cc37a87ef0fca390c3b487b70bdd022612588c10b021ea2003c0070076331a003c5bf000a001c3658cd0800f0f9c2df804f1992001c1d6808908561e5c3c585ee800f001c00088528113013c664852b07ce16fc76383ad096a158425484db01ea07c2036cd6f0b9a360a035c4cf0b7a19742904053871215aa019c26100d6180c577830b044a089c155826f0255000e02985d3000600cc03680890136027406d866f1465036e01d80db0cde274a06dc66f05de0424623822f031a19ac621409d80da173c3378968813700cc0018053011201b42e9804f013a026c01d804f01b619bc64940db809e19bc1778ca3045e063443a409d80da173c027866f193902260368089008e19bc077409b8cde3282044c04f037e011c4fa866880db01b42e983850112026c04e80db1162040a06dc385116200ec47882ef02122e44295822f0cd61a345c6409d80da173c1c288b1009e112204dc08900da174c0278385013602744588bd2813b013c01d838511620bbc5bb8bc917aa08bc350866b0e922f443da84608137173c0278127179d02260368089008e04240348a67170902260278127013501b6027803b00da043c04e406d81b60424036803b0766046c116808882370e2c5b38bd917d623a40138a090d41036e01d806d009e0ecc02183f301b6022632987011cee173c21b808907220e54244850707be1d7c3e38501077e07044e140db8086013c1f98b6d17be309401386b5126501b603680db021f04240eb803b05de08bc4d787f90e660c0c71582ab12660abc5ec8c3f0732311a06dc06d0076013c04ec1d705de010c1f989af0ff21ccc1818e2b055624cc1578c9319460e645ef406d80da042404e803b01b60ebc3888ce317ce06c461d409d8b9e011c672406d8b9e01b404e803b009e043c1d78711190206c46e8410f808e375a04ec04f0137011c5dc4053806600ec04d80330006014c015809d03ae219c1e7811b021208bc3fc8763021e0c0c217890719f5046e0eb8031009e010c1f989af0ff21ccc1818e2b055a084c12b82e680a7000c04d8033005602740eb80310b9e219c029811b02b60f9c471415b808e3062029c5cf00a6046e11682210ff2095c18182e70559026e019803b000600cc04d853102360e140b1411b823600ac1778867079e056c08481051711056e5b58b6f0a56392a08dc38502c6042406dc0471709026e019802b00060e14497802b0b9e036c08d809b13fe013c0828e028137013c04d411b809e2f245b681058cb2194a06dc0db009e219c4ff83e91bad036e0278bcf123a2ee2036c04f00da2db204ec385125d026e4ff8c2a80db013c60b83af1855014e0278c17123a30aa001c0330076010c030802b070a24bc03683b3009e010c0308867079e014c15d83b3070a013c021806110ce0f3c029802b11ca18bc218877314121bfc3c5800280a7010c0298d3a80db010c2e7806d00c2013c6a1891d1a5101b602389a880a7010c03080b5041e2fe42188e490fd215bc04e811b0b9e116a019c20b0baa056c029809b0212036c0be84a10066198c05a806d041e010c0df802f1216069c21583210d4100ce06d8043020a01b406a8033072610ac48587390401036e1c380db03f505f608484a117d2194c73b890b02fd04161c3880b1879026e029820b0baa056c2e7810502fa18e40e982310135074e1c380db052105f608285cf0ba60bbc46b8df51bf203546f98df70b6a1ae43318aef045e01b41078043037e23640b68335017a18cc0be8c8912661d2401787b5034e10ac211417d88de099c31341058b9e041431c82e10135041617788d71bea37e460f84370d7204140e08684813726e406a405382b6082c2ea809b114a0b84029409b82b61754105805305de026c0e98109058e1e0c25a8223139205f2111c67303f5074e02982ef0212241c1818be906e233da04dc15b0baa082c02985d30796074c3398df680a7026c45280530136088c084822b0d5233ca115c2ef19ed088e1778df91bea08bc21786b906c622fc4e6418d845e26bc3cf846080a7026c2e7863d0ca61c0473b8e43114a08b40c6862f157610c41ca8415011627cc283854d08fe15bc59b87650b2a3a3c3bf805307be075c3fc4221845a201a04dc22101360e24177820f008606fc1e58df1045e0b6416e82d700d2140c0b688d9017a088c643802f1266069c3a4842b0f6a0f742114223802e0e2440580f3177a0b044c480ab03ae12d4486422185de010c1e58c1d1be2083410b8dec81370f2c04d420b8baa010c1058d3100862762105c39f0baa056c0218d3900c201bc105860f11b21b0c46b804300c201bc1058d35071215ac697822117ee005c0b680918582130c25a8a010432024457782af131108860218217841e08cc047c6b9011d065e0cb84ba81ff01b40b6854501fd0846036854502da024a100c16d002e236419a820105723a9c1544201802e262405e82af0e7e1d620d3c16d002e0dfc05580fb034d056e0ad81b3808e175446b858482b70804023815b0baa37120adc5d50b0a010c03082ef042217546e785cf036637240e1822f0d421d2472a87b5135e) (ReplayFast.packedGroup 6 0x12c415782450a4a00340d381278016018421582290a4e105a090c17b0126000c093409380d205b419a83891c9a024c1bb40ff82f604840284073898605b4034804f0a8a03fc25980730431049e25a804f024e175468e4127885e0e240b680691c5e1de473581271c76280429281e0824f01a42b5820080a7133425a8069009e35446a7805300d603fc0078e2f1c7216ca07bc04f020503b603484c10db6005c0b685970b32119c0bb821c8193150c35c87db0f99002e03486910082002a056c22d05520ab41578303034a39940ca40078212001a049c8d913c60c6415c882d11fd014e00b805302da0b0425a817b009e35445d08d09131a3c1c100405f9aba194c68c403380be013c6b980331a2a024c2e08914812700cc2968d1480cf049c74c403380ce00cc06a87c304863612019c00f199a249c01982871ab20f2c41f8d6680cf35cc027805f8f863612019c1091b0900be11786e6801f003c0d6805f1af1003e0078d61035a35e40278d6d05c200bc11782391aa600cc601402f9afa066c66381091af20a1c6a988d9073e1a546c080ad042e00bc0498d7f1806005c033402f834a1ccc3b58d7d019212d425b802f0c321ae40bf40c9834a17446bf87350eee1ccc71587370f3635f41d28649076e1adc35c8d81136a1b3435786b10a4a0c0c2548d7902f208546a9405f80be343a049ccc7012603246b640938336331c2e885cd1afe35ec09a88d915de070c05e81ff0c6623f46be82871aa600440078d6110360e7c30781a10d8e36042da82171806286c03480fb02da069c3488093128a204c313400f835a003c6bc40338ba200cc6bf40e98466257c1ca87730dfe38ac1d388dd04261f3c0748501067e1c6a064c04f026902b602785d11ad9019e15782a905ae1db2017c38b09c6005c21584b5096e35e41c4804f1ada17446bf84af09d600bc006816d043900be00b8e4d02da01a4057802f008202aa02fc04f1ada173406f8d7a801f0e840278d6d0b7e17346bd400d800a202a005c00f000a0032004c15d054e055a002c00b000a0024197405b80162aa2002c0c9070e0e240cc805b000a35e202dc389033203241c1809b071206642dc806701920184056838500b635bc1be8d51085e08bc02f84530c4e18b430b895f0f72390c4c0405f8f4622fc02f405b871206640648005071206642dc837d00ce0324035845700c2016c1578d5500bf0dac117852680b70e240cc80c90b720df40048383070a002c00782a90556239c1a480ed01e20b5c05e80fb01ee07fc0be805f00b6147c3c183c1034d03de1c48199070a01b2078ca231b0d03b61c48199000903662ea8d9c8193000c2dc837d07120e142ea858680cf02b42dc837d071206640048383070a002c1c3800f006202d40788e5101ae114c2c5806701920c0c18e814702a605ac3ac842b091a08a414b829b05da017c22384f90996064416384030bae200407680d9094a128c40740d986e6000c74e8d78819302b4728816d01910016084800481930e0c0058387001e05740b5855b138d019e00480ad001603c406b8183001e03241558841017a05cc199806681930024056800b01e2035c2dc837d001e0c340a3824d00cd02b62dc837d03620dd41b6824d027e0e240cc85b906fa0dd413c80d901e22104005800f015a3afc2b4814701ee050c064821f15d906c609f85b906fa0e240cc800f036209e405e830d02e615d403341b181f60a3c34841ab9aa217446ad413f86a204fa0ccc5b703d601520bfcd790a5e360208ac2bd058a04541cd817f055906360b6878305a6146c26c85970a6e1b720bec74d0c9a239c3d886c480d701ac3c241458b7a241c16389e1028900660c6801902fa01ac001804f0baa0a1c637417d80a204560f6817c8033063402780190042074403540218d7a014200cc019035601aa00cc18d009e014415b801903da07742e0819903b210441f0849b080a2b6c5698021057a04520d5c04f03a106360c6806b009e060416f868683031be4028401980a200640c08836831b013c0df8ad680330e7c00c806b0006013c2ea8c6e8033014400c85c5058a153c1558f3708e619520bfc72d069e079c4b5406b809e3184514806b009e2b44630406b82fe317c1438c5d073e31b40c68bdb0466235c631814d0f7211840358c68831b063406f8060831b0a1c62e817f18be08441e58c6282ff013c630883f15a105f615b86ab05be283c4b582eb055a1cb427d839a82eb17fc10181bc82b733140848d6e826b04246bc409b8136358a095c09d1aa1021639887371ce21c04042412785f20bf40dd410f821e362208dc03f1b1103b640680ed0ffd033621580cc821f042466841038186355207ac0551a1100fe084803e81df04245c040db8212333a03bc46d00ee14fc40840c38212330205cc45d00fd02761778da6807f057c668402384e2231c01f846f00fa008c305409b8212330a044c5cd0076331200dccc5003614ac661809d10f1006e662801b17c602242e380c3195d006e662801b198a1a6420785c7195e1ae404d842b07460d7c3c18cc1055e08bc4e6409d8a561a642078cc3017210ac04dc00511621284034816d002e14c412a85a30b3604d2044c52b003621dc661401b800e04e400d8b8081031174657401b999614ac35c868d1986006c5f184350bde1e1c3da87690852))) (q (q (ReplayFast.packedGroup 6 0xe9c30b8257067e09fc244862d0bb605443df87c70bfe189c333875f08a6097443783de809301d42b68d76807b01fc0278d0c8037006c6684029805200f2022c02900a101061d9884d0b9a3632006c00f00063672005c2c300ce0472004c27111c1001607f80050012013c049800b001e000c06c400b8012151403984b0801305b4004831903de04d4460858112b6198c06881e48013002446c800c8013001407f816d00d20024007800311b20cd46ca8da905de05746d882af05720b1c05e8dad02d6150c25b80cc80130024001800a802f175401d8da28017002c2ea81da80171754053400982be014c07f817b02da01a400488c108b2056418183150a7e002c0308017031a00cc15782b9017a05ac2158045045e35546ae8d4f12e617942a140178cc605b40348017058e1e0c02d84d3032602aa005c06902da056429b815f002e2c2c02082d31312002c17987dc8083230418a806902da056422c8017057202f40b5875901e621541a580dc80171e0c46782d28013198c0b68069002e00243c182d30a36002c0c684d9018e1104055400b8cc605b400b890700b6054c0208ebe8013198c15c82bf058e0024057800b0d220dfc063844109b21664476823d0cc6002c34880c7001202bc163837f0882016426c400b801202bc25a80ff058e00cc15f82af02be00140bd801704520934020816b052e0a6c29b85810856136426585190bfa04a41688a9500c10026163817b057e0ae4331838702da01a400b804900160934020836702d60a5c14d8153083e002458584df0bfa17242dd400b82da01a400b86910016031c2bc8e9900b30d9c477405382da01a429287a902b20c3418a800d00a61a441bf80590cc61104063805b05720b1c05e80fb00c602bc1bd8e9880c714943d4806902da056426c85990699016e3c182d30552146c347405980a61a441bf84990a4a1ea4186800d062a01a40b68159088e165c2d0856102f1014e29287a9061a0034034816d02b227a400280ff02f608a4126816b0856014c0078003028636c46ca8da9055e0b1c0648dac80a714943d4830d02f609340b580530f060b4c28d80770325014e29287a9061a00340bd8041000609340b5842b04520abc163807d00c2069439b8e770baa076c07689f31b25010603e87a9061a05ec126816b085608a4006830300d205b40ac89e901fe018402082af058e00cc022c0cf1aaa35740648d4e80830aa403b88ec801b001407f817b02da01a4023800f087e02c2002c00d000a0b4c0b680690552236419a82f301790036002878305a6146c090840f01fe05b40348017001a286c04984cd05560aa40a183030d1e056429280a900a500362078135000a1e0c0b585610f6201a400688530a06050c0ab805a801b001415583030552103c09a816b08560dd43c182d30a36048407f816d00d2005c3478ebf131208a4147829b020602a474e852508a6056400686f70c5100160b6806905720afc19a80bd02d60d9c03180590226103c0b68069002e00142d085a90b32147c02081870eb2226c14d84470f963b1c06985b50c4d01062cc85a11dfa2ce2002c059022605b400b817305720164089840f008201a40b6815901fa01a40b681590f52005c10e86dd000a01144e540fd802e1f2c22284430092030476387470b1616342164041881e018c09a805902260b1c09080ff02da01a400b852501fa16044608303054a049c3e5813f14ce010408880a9056606aa09fc059022605b400b821c824f103c02c806301fa166c44540fd8ab603042a5844302ee3c02031c05902260afc15c82af02f605b4034801709620cd429280bd058205ac006812680b30afc15c806902da016419a80bd02d610ac00b80af099213341cf804f096a03fc09082c700660abc207817b088e03f424a8ebf04520a5c03181291a32024468541299e1a2c6c6b54059815e0afc15c840f02f605b40348017026a05fc02c8005001a1c4c094813f062a069c05e818301f60e5c75f829700c505fe09a82bf02f615840c8837e80b302bc207817f03060afc15c816d00d2005c3e584d100b203042a08185027e056418a857d017a03cc3ac828f01b9060e16382bf057205b403484d9066a16a405e844702d505fe05782c702fe13640c187ca816302c40c8c16b0499060e0bd8061024203fc2078135055e04a409f8303030620bc6aa4183905e030a0bfc0ff024202bc0b68069002e16a426882550856026c0578599096a05b403484e71c750486207816d00d2011c09088d9066a057415c82c7017a05ac0bf80af0ac213642d4844682ff103c090815d0226011c46c806902da0cd415c80bd02d605dc78081830b2e16842ad817e830701a40b68047066a111c2cd85a90a9605fe0ac8179802e05cc0c34177822605b400b82a50f5223042ad8581088e23b42d48173801a08720b5c16d00d2005c0b5415d80d205b419a88d9002e0aa416982f3017a05740b5c0ab05320dfa0aec06902da011c09a814302b21ec43c1855902af272c2a5414385520b4c17987830a360aac0bd80691d3200140068045034e272c476413f82da01a400b87a9118216042a585a10ab2156c05780ab0082087209ac16d0ae20c640f788c10b02152c2ac855b0f060dfc15f823f03e904860238003009e024c09085d51b250486049817b00d204840578783095e) (ReplayFast.packedGroup 6 0x3400280010daa00cc027839f00121ae40108c010b9a20fc60340218f661eec735887e801b00141438013049e000400c804d0466003407e88350042103c48d841708960b84292803309620e7c468800908e6261a010c00100410036026801300020a1c027800b007a235c006404d800a0064000801317fe2fc41e5802191ae003a00cc001050e013c0108d50802700640098ec0803313d40008019004b00940074019800a006401482e104be13bc0278a91058614b400e86f901be04742da80f3035203b40c5846504ce0d6200cc00105c200cc0c486ed009a014400580df0b9a0062028c001050e013c6a88c0105261f3a026c001050e013c0268d51180208cc0a680fb00910136000804f001623ca025cd0d0b9a20fc68940458b9a20fc6ab40298002013c5158d68804b151403e40018226017c16a8029031e000401281cb09de013c54882c30a5a047409185b5029e130c05284b280530e7c02f82d505b6044c1c48051008a1b8c13a831b009a0d6c014862911b21202014c05100de13a4089805f05aa014402286e304ea0e2418d804d03e605bc16d81150556039c232806f0292235c065804b08a60abc0ea8287009e01ec2bb88531cc212bc26d808b0926044c02f82d500a20114371827507120c6c02681f302de149446b8287009e028c08d808d00521062045c54901160eec1eb83d50f4d022e3bd8e550346103203dc05f05aa0b6c23a404d80de038406b8465009a0a7404b8afa80bf178c0c04021850e353c0058bfc80330a1c60880030226301a005c00b000608cc09084370b9a006425a84b9096212bc010898f0f9e0c0c19f82ad00be1bfc38087730f720e44383861707a21ae435d82810b26054202fc33f046618e41d3808b04fe0c8c0b3871f0cce1d6c12e8309016a02dc05d86990d7213dc54188fb033a23da010c233086e1d443a487010f6a0e9c04587070c2e140435d88f8803317340058233024210dc1ca895f0ee61bfc715876b074e022c4c787cf0e0e1404194833f0d72164a005c00b0a4a048414385450a8e17542e680191c7a2aec72484b50f0e0f5c3da80210012355c230896f013100862e882870712044c17f8bb502c6008200cc287009e04ec089800e801712c4090843700f60e2c143804f096a0e543b987750f161dac3bb85d1024e103c20a88d508961154259839f0032032403788d108e6002c6e182190d72118421485cd021a190c453823501d5002e0938113103210dc25a83950ee61e2c46a801900de2344186831507120484064839f082a114c73b8287009e13240b18aef018202f431a80f904ce0d0c31380dd000216d40a3800b0baa024402f41278ba201ec1c581270226235c2ea800e824f0a1c02783cd1b5d048609082e1050e17446e081130baa00ca090c437094208cc09381210f32022c1e983d107aa1c043a887b9131e1c1c30b8551050212140a84121824e10dc25081210e0e1ee43dd8e770dda0e443e783d3064604a2090c329046610dc09f83a7024204d40b4413f865210dc37f8773072204d61e981298aa6065a090c3290aa60482093c233086e0e544af87730dfe1dac1d3808b0e0e0ca42ab81218b9a23e4280411b823e34ca08ac1f302a605ba089c6ab05be283c08a804481570a4405540ff80c2058c5c940358b8a289c01a40fd9a16000c68d403d850e013c250803d1aa200146af86df180103ee3dc846080d301a426340f38992282c2af82c081db071c06084c30a2613ac487852281b300145ff40d3800a2f8a029c4b700a503460028c00819f08e458d40cd800a301a064c4c30961031e35c883a815721340208d74812700146024009818e003c087804f1aee00240548d6b015634640098005181610c42e68d8f09ba3b04114809300d502ae0558005181502ae087804f1aee066c0548d6b018e003c218869f050e017a054c10f009e02ac6bb4009821e031c007804f1aee2eb400480a91ad5031e46b811a81670a4c0db405d8a220172014c0290fb101a60348e988113173c04440b186ca0502038c1c500e101062ea804080af010c02b40af920e1f740aa82e100a901762cc805c801300146058431001235741eb8e490a4a173425884b501d100261eb800518161ba4229845700d60cc411481690c5a0022055c10f015313cc2e68d8f0b7e06f2049c0930ba23642049c457082a1e1c3da86170c5a13f45d685cd1b1e24643b78e550f121df40498d190b8207f42fc83cf03f20eea049c66b072a0694320803280eb00ec00740739a62010c6b740699d36145450e4067801e000c66b405b845e066c107805b001e330c0848d63000a23641cf82e1049e112c48d8aff1ad6261c019405b8c02330c08481071ac500de031805b1ad203542e08d0b097a353c11783870c02059401985d7016a01f423783930856156c0028bff049e114431884950c4e1fcc12b8d6b150624ac11082b50d7207a401b894880b7174402d40638be2016e01d8d5e80b310d41cc878f04f9014e0e480499aee10c40248417050e14946a8823300a61ee43dd87010dda10ec04587cf18c2058418189ce80a70a1c6a882330862105420b852508a61ecc30b86b70c5a17fc31386af04ae35d44c780b3109a1d442e08e77144e0e542528d6e809335dc21887870f221bf43b787b50dda18bc1ca85070092354411987cf131e)) (q (ReplayFast.packedGroup 6 0x173400d80df0f25006e00a85cd002e1e4c0008009002a006c00f85cd002e0a1c0a28033096e00bc07a8b93086e03a2017c0ef00020a1c4c68e770ca6040a00fc287000e353c031803701be016c030401b802e00540054017800200541438009000e35546b18ba9007a35bc06f807f01260d043294015800200242ea85cf0006057c0d980151bf201cc5df80d51372006c0eb86b9086e1a1200ac1b300061754021840f097a01c404e8d1d028a005c35c84b710760052004c0010012000c2ea801f097a076a00fc0090006175425e80a6803700041c381db025e307a00ac4bd000a3032004c001050e040c00480010023024c005c10901a500260088b0b000e00240308aa10586018c1558303036d002600585cd0012004e3c9803c8013000400585d10022001c0098d631b0e051432980330e0239dc21b874502be0e540b08009096a049415780ce8027002c003800d028a00fc0848033198612dc063400d8ba2036a005c00102b5001e0008031008e001c006800b075e056a005c14b0002001c00680470062002c6b7884d003635d2005c00b000e00340028047050e007c043888307d2009c01d8867005e10cc1e4800f0026017400a810108a611c405884d502e2061c1d5842b110227b474e400b8062001c00680470016343448980608017001c0068005050e171c0508139001500c6003800d000a0a1c1d98031033602840054031800e011c0188047050e0014003800d005e010408884d507fa08242df824f003e0e0c365803301521afc35c8949076a0edc4ae828912d901061d98007001a011c0208045007900c60068031070603fa006c001018a0152003c00d000d002e023845d023e344a003c0070016011c0848080800f002c00280470cfe012c2df8007008e0a1c1c580d5004a003a003c0470016012c003804d001e013c03580050706007c023800f0b7e1b2c054852b043600cc116819b050e2bbc05682e3036a093c21a86b912ae224c4b8404f808e16fc1c186cb043600cc054810909c22e02026c28d0095001e02585bf003e011c003800f009a1d1c50f84d100ee0812026c04b0c0216fc00f83f9009a2bdc03b80bf084d01361c9807d0a7e0812003c04b0016011c0268bab0ba2001c5d2404d800208b402585bf0016011c1c1804d009e01ac21a88dd0dfa1e1c2f78050809f247402740518d96043a027c5d1008e26b2026c00b008e036a025c00b008e012c02685cb01b5013602387930015012e0058047008b052c00d4013808e0a1c1c5802500ea004a00dc033050e042466581310b9a022400d8066801700040028047050e007c0058ba9180a0114041803d027a01ac01d800f08ba01fc0a581310066138405440458002011c02580450171012e002801f008e00e41f3848710a2082426a803b026501160028001008e3014143800b045a066c2df8ba9003e0e0c365821b015200cc0e18aef11b2035405e800f05c6093c319843500b20e6435c806b055e1a144ab80e31312075404f82a2807b00040364039800203c2009c287002500d6192830e804b00040028035008e007c012800b00aa1eb42e382c315fa00e2012c45d004900e61618095056e07ac0d740258002011c0124035881e1cf400c40298052008400c82c711b6173c2e980351b7e05f46e140358b9e174c0218005089614ac48382c7000a272421784b50922093c2de817d0cae349460981b904722542014c0210032001439e893d117a12dc218887703920e5429285d50eea02743bb810919be191c1ce402180321cf400c80010042009602a80c28043001416187b100422bf40614021803a00e406187ad039e370c60981f71b81006600080191aaa01543d682c31b6e2bf408b40198002365c6d48005181e10c40218d2105de174c2e78db71b662364127844b070219ac1b986c112ad004e5628d50801b000422e8054801700040238d548003002c2ea800b05de00640cd8001050e013c006812b0026364c46b800511b20b842498c0d15fe023c6d14013808e002a006c0030017003400c800b0002235c00783cb0025002e00082e10066235c007800d00320f2c00088d7001e002c00680190c7205d400486b900420362009c00b00510036009800b907e002c0068019009e00041438d51045e1b5401980250f760014600828b11ae002408c800e801b00041438ac5000200340358019106a173406688d70a76003a005c00b0002013c2f88d5e804b006473586ed0f41002e000804f050e002c6a880190716066c1c483cb001e180408585ba8017002c00085cd01990066006806108ba013c00c800105860aa45488555015500660218001006a00cc00c8a910a5a16d4083800f004a0c0c444831d01b2073400440258086000401a8033001a2a4406f86f9069214b42da8107001e071c0c3825f0cb6149425983131416032433883610012083406086b90a5211ec00288d91236112c05e88f713d627bc13d8635068e3a4c4f387fb0bb2245a00cc04308ba004e0028018801b0094009800d008600141438bf3009e347400580471a35009600685d505c2013c0098005050e30340128d93086e00340218493013a0bbc1278da30d72033c41d82af096a083415484af06c218ea012c0470019004e001800d850e0004009804f1aa201140064013801a004c0128001009e012a012c001004a) (q (ReplayFast.packedGroup 4 0xb0c57e8034800b000c0328007000600040168055003a0adc05782c300d1000e0048003000a00ec0068287000e006401488aa80130a1c00480f7000900260058009001e004c0068011086200544428060802b00340098009001e0044002802b020a1fc2005c00b0027001403a8001002201fc049822d001a0014218801300d6041432980270e0223745d440138002024c008807f001a001401581048023000400880930016004600e82c3016600360068007002500360038005050e00340018136801b0a1c0018024801300ec002c001000e002400a8287001e008400687dd120e055418180111abe35bc686800518020dc40244011800200344838303001200540078287000e0084008800f00260fdc3a887ce8027000404d400d80020054003809b0002004c00d8007001200540198017050e003c0108431003e003403f401f8036002400a800f0862001c0098033002e0a1c01081090d3e194c6574013800e002400a8033002e173406f80128037000400a8010802f00040078d5f1ade014c0684015800e00242ea8003050e364c0148d9c801b1a7c3294009802a1804004800d0baa174c0018057178a067c03c8023191e216c002831912c208a44798257135e0394042400d802a00e400689ad0071005600a801b135a005a00dc017002a) (ReplayFast.packedGroup 0 0x1c0008005000601543d682c315fa04b408484ac800f000400180550f5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32022 : (runProg 6 (evenMask 217) (s32022,get4 s32022 0) p32022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h74 h75 h77 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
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
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s32022 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4044,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1035,Z5845,Z1035,Z1035⟩,⟨Z1864,Z6962,Z1864,Z1864⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7796,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z263,Z4915,Z263,Z263⟩,⟨(R u32 Z1210 32),Z6114,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),Z7130,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3056⟩,⟨⟨Z401,Z5309,Z401,Z401⟩,⟨(R u96 Z1458 96),Z6448,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2241 u75 75),(R Z7386 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3378⟩,⟨⟨(R Z748 u13 13),Z5583,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1658 96),(R Z6766 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2431 112),Z7611,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4742,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1090 u81 81),Z5871,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1918,Z7003,Z1918,Z1918⟩,(R u119 Z2829 119)⟩,⟨⟨Z289,Z4993,Z289,Z289⟩,⟨(R u96 Z1247 96),Z6162,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2083,Z7156,Z2083,Z2083⟩,Z3121⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5391,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1520 32),Z6542,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),Z7505,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3452⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5693,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1754,Z6806,Z1754,Z1754⟩,⟨(R u112 Z2477 112),Z7654,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3713⟩⟩,⟨⟨⟨Z172,Z4783,Z172,Z172⟩,⟨Z1126,Z5998,Z1126,Z1126⟩,⟨Z1959,(R Z7062 u75 75),Z1959,Z1959⟩,Z2965⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5101,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1340 89),(R Z6284 u75 75),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2165,(R Z7320 u75 75),Z2165,Z2165⟩,(R Z3206 u118 118)⟩,⟨⟨(R Z591 u10 10),Z5453,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1575 32),Z6600,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u77 Z2337 77),Z7544,(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3509⟩,⟨⟨(R u51 Z943 51),Z5760,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1800,Z6850,Z1800,Z1800⟩,⟨(R u113 Z2552 113),Z7685,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3827⟩⟩,⟨⟨⟨Z191,Z4843,Z191,Z191⟩,⟨(R u119 Z1178 119),Z6056,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u119 Z2009 119),Z7098,(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3006⟩,⟨⟨Z352,Z5198,Z352,Z352⟩,⟨(R Z1411 u75 75),Z6392,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2204,(R Z7353 u75 75),Z2204,Z2204⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z671,Z5488,Z671,Z671⟩,⟨(R u32 Z1642 32),Z6704,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2385 112),Z7589,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3614⟩,⟨⟨Z1010,Z5808,Z1010,Z1010⟩,⟨Z1844,(R Z6918 u75 75),Z1844,Z1844⟩,⟨Z2645,Z7757,Z2645,Z2645⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4532,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1039,Z5852,Z1039,Z1039⟩,⟨Z1868,Z6969,Z1868,Z1868⟩,⟨(R u113 Z2726 113),Z7802,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z4923,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1218 32),Z6122,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2048 48),Z7138,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3078⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5322,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R (R Z1489 u13 13) u25 25),Z6462,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R u48 Z2254 48),Z7489,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3392⟩,⟨⟨Z777,Z5621,Z777,Z777⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6771 u75 75),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2435 112),Z7617,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4753,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z5956,Z1095,Z1095⟩,⟨Z1923,Z7014,Z1923,Z1923⟩,(R u119 (R Z2838 u115 115) 119)⟩,⟨⟨Z294,Z5028,Z294,Z294⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z6240 u75 75),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2104 u33 33) u57 57),Z7162,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3139⟩,⟨⟨(R u9 Z515 9),Z5404,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u32 Z1535 32),Z6558,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2309,Z7524,Z2309,Z2309⟩,Z3458⟩,⟨⟨Z921,Z5706,Z921,Z921⟩,⟨Z1759,Z6811,Z1759,Z1759⟩,⟨(R u112 Z2481 112),Z7660,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3756⟩⟩,⟨⟨⟨Z176,Z4799,Z176,Z176⟩,⟨Z1138,Z6006,Z1138,Z1138⟩,⟨Z1972,Z7082,Z1972,Z1972⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z333,Z5140,Z333,Z333⟩,⟨(R u74 Z1347 74),Z6350,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2169 74),(R Z7325 u75 75),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3211⟩,⟨⟨(R u77 Z648 77),Z5471,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1599 96),Z6620,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u77 Z2341 77),Z7551,(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3517⟩,⟨⟨Z970,Z5770,Z970,Z970⟩,⟨(R Z1814 u115 115),Z6856,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R Z2574 u118 118),Z7735,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3832⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4865,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1185,Z6070,Z1185,Z1185⟩,⟨(R u119 Z2015 119),Z7104,(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R Z3022 u57 57)⟩,⟨⟨Z365,Z5249,Z365,Z365⟩,⟨(R u32 Z1430 32),Z6402,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2217,(R Z7360 u75 75),Z2217,Z2217⟩,Z3318⟩,⟨⟨(R Z695 u13 13),Z5494,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1646 96),Z6722,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2389 112),Z7595,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3618⟩,⟨⟨Z1017,Z5813,Z1017,Z1017⟩,⟨Z1848,(R Z6923 u75 75),Z1848,Z1848⟩,⟨Z2666,Z7769,Z2666,Z2666⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4712,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1044,Z5862,Z1044,Z1044⟩,⟨Z1873,Z6976,Z1873,Z1873⟩,⟨(R u54 Z2754 54),Z7815,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z281,Z4932,Z281,Z281⟩,⟨(R u96 Z1232 96),Z6136,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),Z7144,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3092⟩,⟨⟨(R u74 Z500 74),Z5362,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1501,Z6472,Z1501,Z1501⟩,⟨(R u112 Z2273 112),Z7494,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3397⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5652,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6778 u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2462 48),Z7632,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3670⟩⟩,⟨⟨⟨Z141,Z4759,Z141,Z141⟩,⟨(R u54 Z1104 54),Z5974,(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨Z1931,Z7025,Z1931,Z1931⟩,(R u119 Z2872 119)⟩,⟨⟨Z298,Z5058,Z298,Z298⟩,⟨Z1325,(R Z6258 u75 75),Z1325,Z1325⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7308 u75 75),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,(R Z3153 u121 121)⟩,⟨⟨Z522,Z5414,Z522,Z522⟩,⟨(R u96 Z1549 96),Z6572,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2326,Z7532,Z2326,Z2326⟩,Z3489⟩,⟨⟨Z925,Z5743,Z925,Z925⟩,⟨Z1763,Z6822,Z1763,Z1763⟩,⟨(R u112 Z2485 112),Z7666,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3763⟩⟩,⟨⟨⟨Z183,Z4805,Z183,Z183⟩,⟨(R Z1145 u118 118),Z6030,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R Z1976 u118 118),Z7087,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R Z2994 u121 121)⟩,⟨⟨Z343,Z5166,Z343,Z343⟩,⟨Z1360,Z6364,Z1360,Z1360⟩,⟨(R u74 Z2177 74),(R Z7331 u75 75),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u119 Z3252 119)⟩,⟨⟨(R u77 Z658 77),Z5476,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1603 96),Z6642,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2360 48),Z7569,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3524⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5780,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1819,Z6866,Z1819,Z1819⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7741,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4875,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u119 Z1190 119),Z6078,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u119 Z2020 119),Z7110,(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3044⟩,⟨⟨Z380,Z5276,Z380,Z380⟩,⟨(R u96 Z1444 96),Z6418,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2227,(R Z7364 u75 75),Z2227,Z2227⟩,Z3333⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z5501,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨(R u96 Z1650 96),(R Z6732 u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),Z7599,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3633⟩,⟨⟨Z1022,Z5825,Z1022,Z1022⟩,⟨Z1853,Z6946,Z1853,Z1853⟩,⟨Z2670,Z7775,Z2670,Z2670⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4733,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1070,Z5866,Z1070,Z1070⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6995,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z7822,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨Z285,Z4952,Z285,Z285⟩,⟨(R u96 Z1241 96),Z6144,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),Z7150,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3105⟩,⟨⟨(R u74 Z504 74),Z5380,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u89 (R u77 Z1509 77) 89),Z6534,(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,⟨(R u112 Z2280 112),Z7500,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3434⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5679,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1750,Z6797,Z1750,Z1750⟩,⟨(R u112 Z2473 112),Z7646,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3703⟩⟩,⟨⟨⟨Z161,Z4768,Z161,Z161⟩,⟨(R u54 Z1114 54),Z5982,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1951,(R Z7056 u75 75),Z1951,Z1951⟩,Z2946⟩,⟨⟨Z309,Z5072,Z309,Z309⟩,⟨(R u89 (R u74 Z1336 74) 89),(R Z6266 u75 75),(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2153,(R Z7314 u75 75),Z2153,Z2153⟩,(R u54 Z3163 54)⟩,⟨⟨Z565,Z5436,Z565,Z565⟩,⟨(R u96 Z1559 96),Z6576,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2332,Z7538,Z2332,Z2332⟩,Z3496⟩,⟨⟨(R Z932 u81 81),Z5753,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u51 Z1782 51),Z6841,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u113 Z2516 113),Z7672,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3816⟩⟩,⟨⟨⟨Z187,Z4810,Z187,Z187⟩,⟨Z1151,Z6046,Z1151,Z1151⟩,⟨(R Z2001 u55 55),Z7093,(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z2998⟩,⟨⟨Z348,Z5185,Z348,Z348⟩,⟨Z1395,Z6374,Z1395,Z1395⟩,⟨Z2183,(R Z7337 u75 75),Z2183,Z2183⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5480,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1607 96),Z6652,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),Z7575,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3566⟩,⟨⟨Z993,Z5787,Z993,Z993⟩,⟨Z1828,(R Z6885 u75 75),Z1828,Z1828⟩,⟨(R u51 Z2633 51),Z7751,(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4905,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1195,Z6098,Z1195,Z1195⟩,⟨Z2025,Z7116,Z2025,Z2025⟩,(R (R Z3049 u115 115) u121 121)⟩,⟨⟨Z389,Z5284,Z389,Z389⟩,⟨(R u96 Z1451 96),Z6426,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2237 u75 75),(R Z7371 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3341⟩,⟨⟨Z724,Z5506,Z724,Z724⟩,⟨(R u96 Z1654 96),Z6745,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2411 48),Z7605,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3641⟩,⟨⟨Z1027,Z5835,Z1027,Z1027⟩,⟨Z1858,Z6952,Z1858,Z1858⟩,⟨(R Z2677 u115 115),Z7781,(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4348,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1036,Z5848,Z1036,Z1036⟩,⟨Z1865,Z6963,Z1865,Z1865⟩,⟨(R u119 (R u113 Z2720 113) 119),Z7797,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z267,Z4920,Z267,Z267⟩,⟨(R u32 Z1212 32),Z6116,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2044 48),Z7131,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3068⟩,⟨⟨Z403,Z5312,Z403,Z403⟩,⟨Z1466,Z6454,Z1466,Z1466⟩,⟨(R u48 Z2248 48),(R Z7387 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3380⟩,⟨⟨(R u77 Z764 77),Z5586,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6767 u75 75),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2432 112),Z7612,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4745,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1091 u81 81),Z5872,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1919,Z7007,Z1919,Z1919⟩,(R u119 (R Z2834 u115 115) 119)⟩,⟨⟨Z291,Z5001,Z291,Z291⟩,⟨Z1250,Z6164,Z1250,Z1250⟩,⟨(R u9 Z2087 9),Z7157,(R u9 Z2087 9),(R u9 Z2087 9)⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5393,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1522 32),Z6544,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2292,Z7506,Z2292,Z2292⟩,Z3454⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5697,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1755,Z6808,Z1755,Z1755⟩,⟨(R u112 Z2478 112),Z7657,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3715⟩⟩,⟨⟨⟨Z173,Z4784,Z173,Z173⟩,⟨Z1127,Z6000,Z1127,Z1127⟩,⟨Z1963,(R Z7065 u75 75),Z1963,Z1963⟩,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5106,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 (R u74 Z1341 74) 89),(R Z6285 u75 75),(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u74 Z2166 74),(R Z7322 u75 75),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3207⟩,⟨⟨Z611,Z5464,Z611,Z611⟩,⟨(R u32 Z1578 32),Z6604,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2338,Z7546,Z2338,Z2338⟩,Z3510⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5764,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1809,Z6853,Z1809,Z1809⟩,⟨(R u113 Z2556 113),Z7687,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3829⟩⟩,⟨⟨⟨Z192,Z4846,Z192,Z192⟩,⟨Z1180,Z6062,Z1180,Z1180⟩,⟨Z2010,Z7099,Z2010,Z2010⟩,Z3009⟩,⟨⟨Z353,Z5202,Z353,Z353⟩,⟨(R u32 Z1420 32),Z6396,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2205,(R Z7354 u75 75),Z2205,Z2205⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z5491,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R u96 Z1643 96),Z6708,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2386 112),Z7590,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3615⟩,⟨⟨Z1014,Z5809,Z1014,Z1014⟩,⟨Z1845,(R Z6919 u75 75),Z1845,Z1845⟩,⟨Z2646,Z7758,Z2646,Z2646⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1040,Z5857,Z1040,Z1040⟩,⟨Z1869,Z6970,Z1869,Z1869⟩,⟨(R u54 Z2748 54),Z7805,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z4926,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1219 32),Z6124,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2050 48),Z7139,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3080⟩,⟨⟨(R u74 Z497 74),Z5353,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u89 Z1497 89),Z6464,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2259 48),Z7491,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3393⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5624,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1712,(R Z6773 u75 75),Z1712,Z1712⟩,⟨(R u112 Z2436 112),Z7620,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4754,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u54 Z1099 54),Z5960,(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨Z1924,Z7016,Z1924,Z1924⟩,(R u119 (R Z2839 u115 115) 119)⟩,⟨⟨Z295,Z5042,Z295,Z295⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6242 u75 75),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2110,Z7170,Z2110,Z2110⟩,Z3141⟩,⟨⟨(R u9 Z516 9),Z5405,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u96 Z1546 96),Z6560,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2312,Z7525,Z2312,Z2312⟩,Z3460⟩,⟨⟨Z922,Z5707,Z922,Z922⟩,⟨Z1760,Z6816,Z1760,Z1760⟩,⟨(R u112 Z2482 112),Z7661,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3759⟩⟩,⟨⟨⟨Z177,Z4801,Z177,Z177⟩,⟨Z1142,Z6008,Z1142,Z1142⟩,⟨(R Z1973 u118 118),Z7083,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2988⟩,⟨⟨Z335,Z5148,Z335,Z335⟩,⟨(R u74 Z1349 74),Z6352,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2170,(R Z7326 u75 75),Z2170,Z2170⟩,(R Z3236 u55 55)⟩,⟨⟨(R u77 Z652 77),Z5472,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1600 96),Z6624,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2342,Z7555,Z2342,Z2342⟩,Z3519⟩,⟨⟨Z979,Z5772,Z979,Z979⟩,⟨(R Z1815 u115 115),Z6857,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u51 (R u49 Z2577 49) 51),Z7738,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1186,Z6072,Z1186,Z1186⟩,⟨Z2016,Z7105,Z2016,Z2016⟩,Z3031⟩,⟨⟨Z377,Z5252,Z377,Z377⟩,⟨(R u32 Z1431 32),Z6404,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2218,(R Z7361 u75 75),Z2218,Z2218⟩,Z3322⟩,⟨⟨(R Z697 u10 10),Z5495,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1647 96),Z6723,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2390 112),Z7596,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3619⟩,⟨⟨Z1018,Z5814,Z1018,Z1018⟩,⟨Z1850,(R Z6924 u75 75),Z1850,Z1850⟩,⟨Z2667,Z7770,Z2667,Z2667⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5863,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6980,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z7817,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨Z282,Z4936,Z282,Z282⟩,⟨(R u96 Z1235 96),Z6138,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),Z7145,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3101⟩,⟨⟨(R u74 Z501 74),Z5373,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u89 Z1503 89),Z6484,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2274 112),Z7495,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3399⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5668,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6793,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2465 48),Z7643,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3680⟩⟩,⟨⟨⟨Z158,Z4760,Z158,Z158⟩,⟨(R u54 Z1105 54),Z5976,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨(R u54 Z1932 54),Z7026,(R u54 Z1932 54),(R u54 Z1932 54)⟩,(R u119 Z2873 119)⟩,⟨⟨Z299,Z5064,Z299,Z299⟩,⟨(R (R Z1330 u10 10) u25 25),(R Z6260 u75 75),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7310 u75 75),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,(R Z3156 u121 121)⟩,⟨⟨(R u9 Z524 9),Z5416,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1556 96),Z6573,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2327,Z7533,Z2327,Z2327⟩,Z3491⟩,⟨⟨Z927,Z5744,Z927,Z927⟩,⟨Z1765,Z6823,Z1765,Z1765⟩,⟨(R u112 Z2487 112),Z7667,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3764⟩⟩,⟨⟨⟨Z184,Z4807,Z184,Z184⟩,⟨(R Z1146 u118 118),Z6032,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1977,Z7088,Z1977,Z1977⟩,(R Z2995 u121 121)⟩,⟨⟨Z344,Z5167,Z344,Z344⟩,⟨Z1380,Z6368,Z1380,Z1380⟩,⟨(R u74 Z2178 74),(R Z7333 u75 75),(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R u119 Z3255 119)⟩,⟨⟨(R u77 Z660 77),Z5477,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1604 96),Z6644,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2361 48),Z7570,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3525⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5784,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1820,Z6867,Z1820,Z1820⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7742,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4900,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u119 Z1192 119),Z6080,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2021,Z7111,Z2021,Z2021⟩,(R (R Z3046 u115 115) u121 121)⟩,⟨⟨Z382,Z5277,Z382,Z382⟩,⟨(R u96 Z1445 96),Z6420,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2229,(R Z7367 u75 75),Z2229,Z2229⟩,Z3335⟩,⟨⟨(R u77 Z705 77),Z5503,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1651 96),Z6736,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2408 48),Z7602,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3635⟩,⟨⟨Z1023,Z5827,Z1023,Z1023⟩,⟨Z1854,Z6947,Z1854,Z1854⟩,⟨Z2673,Z7776,Z2673,Z2673⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4734,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z5868,Z1077,Z1077⟩,⟨Z1899,Z6999,Z1899,Z1899⟩,⟨(R u119 Z2816 119),Z7830,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z286,Z4957,Z286,Z286⟩,⟨(R u96 Z1242 96),Z6148,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2073 112),Z7151,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3108⟩,⟨⟨(R u74 Z505 74),Z5381,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u89 Z1510 89),Z6536,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2281 112),Z7502,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3436⟩,⟨⟨Z883,Z5681,Z883,Z883⟩,⟨Z1751,Z6799,Z1751,Z1751⟩,⟨(R u112 Z2474 112),Z7650,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3704⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4769,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u54 Z1115 54),Z5990,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1954,(R Z7058 u75 75),Z1954,Z1954⟩,Z2958⟩,⟨⟨Z310,Z5092,Z310,Z310⟩,⟨(R u89 Z1337 89),(R Z6268 u75 75),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2159 u10 10),(R Z7317 u75 75),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u54 Z3176 54)⟩,⟨⟨(R Z587 u10 10),Z5440,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1560 96),Z6580,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2333,Z7539,Z2333,Z2333⟩,Z3498⟩,⟨⟨(R Z933 u81 81),Z5757,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6842,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),Z7675,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩,Z3817⟩⟩,⟨⟨⟨Z188,Z4812,Z188,Z188⟩,⟨Z1160,Z6048,Z1160,Z1160⟩,⟨(R Z2002 u55 55),Z7094,(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z2999⟩,⟨⟨Z349,Z5189,Z349,Z349⟩,⟨(R u89 Z1397 89),Z6376,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2189,(R Z7340 u75 75),Z2189,Z2189⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5484,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1608 96),Z6664,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),Z7576,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3589⟩,⟨⟨Z999,Z5788,Z999,Z999⟩,⟨Z1831,Z6888,Z1831,Z1831⟩,⟨(R u51 Z2634 51),Z7752,(R u51 Z2634 51),(R u51 Z2634 51)⟩,Z3859⟩⟩,⟨⟨⟨Z247,Z4906,Z247,Z247⟩,⟨Z1201,Z6100,Z1201,Z1201⟩,⟨Z2030,Z7117,Z2030,Z2030⟩,(R (R Z3051 u115 115) u121 121)⟩,⟨⟨Z391,Z5290,Z391,Z391⟩,⟨(R u96 Z1452 96),Z6428,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2238 u75 75),(R Z7374 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3352⟩,⟨⟨Z741,Z5507,Z741,Z741⟩,⟨(R u96 Z1655 96),Z6746,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),Z7606,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3642⟩,⟨⟨Z1030,Z5836,Z1030,Z1030⟩,⟨Z1859,Z6957,Z1859,Z1859⟩,⟨(R Z2678 u115 115),Z7784,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4400,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1037,Z5849,Z1037,Z1037⟩,⟨Z1866,Z6964,Z1866,Z1866⟩,⟨(R u113 Z2724 113),Z7800,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z4921,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1215 32),Z6118,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2045 48),Z7135,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3075⟩,⟨⟨Z404,Z5313,Z404,Z404⟩,⟨Z1475,Z6456,Z1475,Z1475⟩,⟨(R u48 Z2249 48),(R Z7395 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3384⟩,⟨⟨(R u77 Z765 77),Z5597,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6769 u75 75),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2433 112),Z7615,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4750,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1093 u81 81),(R Z5891 u75 75),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1920,Z7009,Z1920,Z1920⟩,(R u119 (R Z2835 u115 115) 119)⟩,⟨⟨Z292,Z5023,Z292,Z292⟩,⟨(R u89 Z1281 89),Z6166,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u9 Z2090 9),Z7160,(R u9 Z2090 9),(R u9 Z2090 9)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5394,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1532 32),Z6546,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,Z7510,Z2295,Z2295⟩,Z3455⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5702,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1757,Z6809,Z1757,Z1757⟩,⟨(R u112 Z2479 112),Z7658,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3716⟩⟩,⟨⟨⟨Z174,Z4790,Z174,Z174⟩,⟨Z1129,Z6002,Z1129,Z1129⟩,⟨Z1968,(R Z7066 u75 75),Z1968,Z1968⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨Z329,Z5107,Z329,Z329⟩,⟨(R u89 Z1342 89),(R Z6288 u75 75),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2167,(R Z7323 u75 75),Z2167,Z2167⟩,(R Z3208 u118 118)⟩,⟨⟨(R Z616 u75 75),Z5469,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1580 32),Z6606,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u77 Z2339 77),Z7549,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3512⟩,⟨⟨Z967,Z5765,Z967,Z967⟩,⟨(R Z1812 u115 115),Z6854,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2557 113),Z7733,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3830⟩⟩,⟨⟨⟨Z193,Z4848,Z193,Z193⟩,⟨(R u119 Z1181 119),Z6064,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2013 119),Z7100,(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u51 Z3016 51)⟩,⟨⟨Z354,Z5213,Z354,Z354⟩,⟨(R u32 Z1424 32),Z6398,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2209,(R Z7356 u75 75),Z2209,Z2209⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z5492,(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,⟨(R u96 Z1644 96),Z6712,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2387 112),Z7591,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3616⟩,⟨⟨Z1015,Z5811,Z1015,Z1015⟩,⟨Z1846,(R Z6920 u75 75),Z1846,Z1846⟩,⟨Z2647,Z7766,Z2647,Z2647⟩,Z3865⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4660,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1041,Z5859,Z1041,Z1041⟩,⟨Z1870,Z6973,Z1870,Z1870⟩,⟨(R u54 Z2749 54),Z7806,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z276,Z4928,Z276,Z276⟩,⟨(R u32 Z1221 32),Z6132,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2058 112),Z7142,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3086⟩,⟨⟨(R u74 Z498 74),Z5359,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u89 (R u77 Z1498 77) 89),Z6466,(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨(R u48 Z2261 48),Z7492,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3394⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5645,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6776 u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2437 112),Z7621,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1101,(R Z5966 u75 75),Z1101,Z1101⟩,⟨(R u54 Z1927 54),Z7020,(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z2840⟩,⟨⟨Z296,Z5053,Z296,Z296⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z6246 u75 75),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2130 u121 121),Z7172,(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3147⟩,⟨⟨Z518,Z5410,Z518,Z518⟩,⟨(R u96 Z1547 96),Z6564,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2317 u13 13),Z7529,(R Z2317 u13 13),(R Z2317 u13 13)⟩,Z3465⟩,⟨⟨Z923,Z5720,Z923,Z923⟩,⟨Z1761,Z6817,Z1761,Z1761⟩,⟨(R u112 Z2483 112),Z7664,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3760⟩⟩,⟨⟨⟨Z179,Z4803,Z179,Z179⟩,⟨(R Z1143 u118 118),Z6020,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R Z1974 u118 118),Z7085,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2992⟩,⟨⟨Z336,Z5157,Z336,Z336⟩,⟨(R u74 Z1350 74),Z6356,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2171 74),(R Z7329 u75 75),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u119 Z3248 119)⟩,⟨⟨(R u77 Z653 77),Z5473,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1601 96),Z6628,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2349 48),Z7556,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3521⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5775,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1817 u115 115),Z6861,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u51 (R u49 Z2578 49) 51),Z7739,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4870,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u119 Z1187 119),Z6074,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u119 Z2017 119),Z7106,(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3032⟩,⟨⟨Z378,Z5255,Z378,Z378⟩,⟨(R u32 Z1432 32),Z6412,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2223,(R Z7362 u75 75),Z2223,Z2223⟩,Z3328⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z5497,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,⟨(R u96 Z1648 96),Z6724,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2402 48),Z7597,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3620⟩,⟨⟨Z1019,Z5815,Z1019,Z1019⟩,⟨Z1851,(R Z6926 u75 75),Z1851,Z1851⟩,⟨Z2668,Z7773,Z2668,Z2668⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4720,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5864,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6992,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z7820,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨Z283,Z4937,Z283,Z283⟩,⟨(R u96 Z1236 96),Z6140,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),Z7146,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3103⟩,⟨⟨(R u74 Z502 74),Z5374,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u89 (R u77 Z1504 77) 89),Z6488,(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨(R u112 Z2275 112),Z7498,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3432⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5669,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6794,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z7644,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3697⟩⟩,⟨⟨⟨Z159,Z4762,Z159,Z159⟩,⟨(R u54 Z1111 54),Z5978,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u54 Z1934 54),(R Z7054 u75 75),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u119 Z2876 119)⟩,⟨⟨Z300,Z5065,Z300,Z300⟩,⟨(R Z1333 u10 10),(R Z6262 u75 75),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2136,(R Z7311 u75 75),Z2136,Z2136⟩,(R Z3157 u121 121)⟩,⟨⟨(R u9 Z525 9),Z5417,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1557 96),Z6574,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u77 Z2328 77),Z7536,(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3493⟩,⟨⟨(R Z930 u81 81),Z5747,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u51 Z1771 51),Z6827,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u113 Z2507 113),Z7670,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3810⟩⟩,⟨⟨⟨Z185,Z4808,Z185,Z185⟩,⟨(R Z1147 u118 118),(R Z6038 u75 75),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1978,Z7089,Z1978,Z1978⟩,(R Z2996 u121 121)⟩,⟨⟨Z345,Z5170,Z345,Z345⟩,⟨(R u89 Z1388 89),Z6370,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u74 Z2180 74),(R Z7334 u75 75),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3260⟩,⟨⟨(R u77 Z664 77),Z5478,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1605 96),Z6648,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2363 48),Z7571,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3536⟩,⟨⟨Z989,Z5785,Z989,Z989⟩,⟨Z1821,Z6868,Z1821,Z1821⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7746,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3853⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4903,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨(R u119 Z1193 119),Z6092,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2022 119),Z7112,(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R (R Z3047 u115 115) u121 121)⟩,⟨⟨Z383,Z5279,Z383,Z383⟩,⟨(R u96 Z1446 96),Z6422,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2232,(R Z7368 u75 75),Z2232,Z2232⟩,Z3337⟩,⟨⟨(R u77 Z706 77),Z5504,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1652 96),Z6740,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2409 48),Z7603,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3637⟩,⟨⟨Z1024,Z5832,Z1024,Z1024⟩,⟨Z1856,Z6949,Z1856,Z1856⟩,⟨(R Z2675 u115 115),Z7779,(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4735,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1082,Z5869,Z1082,Z1082⟩,⟨Z1901,Z7001,Z1901,Z1901⟩,⟨(R u119 Z2817 119),Z7832,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z287,Z4965,Z287,Z287⟩,⟨(R u96 Z1244 96),Z6158,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2074 112),Z7152,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3109⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5388,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u89 (R u77 Z1511 77) 89),Z6538,(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨(R u112 Z2285 112),Z7503,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3437⟩,⟨⟨Z894,Z5684,Z894,Z894⟩,⟨Z1752,Z6800,Z1752,Z1752⟩,⟨(R u112 Z2475 112),Z7652,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4775,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1122,Z5992,Z1122,Z1122⟩,⟨Z1955,(R Z7059 u75 75),Z1955,Z1955⟩,Z2959⟩,⟨⟨Z320,Z5094,Z320,Z320⟩,⟨(R u89 Z1338 89),(R Z6270 u75 75),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2162 u10 10),(R Z7318 u75 75),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3181⟩,⟨⟨(R Z588 u10 10),Z5441,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1561 96),Z6592,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u77 Z2334 77),Z7540,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3500⟩,⟨⟨(R Z934 u81 81),Z5758,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1796,Z6848,Z1796,Z1796⟩,⟨(R u113 Z2550 113),Z7676,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3823⟩⟩,⟨⟨⟨Z189,Z4817,Z189,Z189⟩,⟨(R Z1173 u55 55),Z6052,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2004,Z7095,Z2004,Z2004⟩,(R u51 Z3004 51)⟩,⟨⟨Z350,Z5192,Z350,Z350⟩,⟨(R u89 Z1399 89),Z6378,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2200,(R Z7341 u75 75),Z2200,Z2200⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5486,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u32 Z1627 32),Z6668,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2377 112),Z7577,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3594⟩,⟨⟨Z1001,Z5803,Z1001,Z1001⟩,⟨Z1834,Z6892,Z1834,Z1834⟩,⟨(R u51 Z2635 51),Z7753,(R u51 Z2635 51),(R u51 Z2635 51)⟩,Z3860⟩⟩,⟨⟨⟨Z261,Z4912,Z261,Z261⟩,⟨(R u32 Z1206 32),(R Z6106 u75 75),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2032 48),Z7128,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3052⟩,⟨⟨Z395,Z5297,Z395,Z395⟩,⟨(R u96 Z1456 96),Z6440,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2239 u75 75),(R Z7375 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3372⟩,⟨⟨Z742,Z5508,Z742,Z742⟩,⟨(R u96 Z1656 96),Z6747,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),Z7609,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3644⟩,⟨⟨Z1031,Z5837,Z1031,Z1031⟩,⟨Z1860,Z6959,Z1860,Z1860⟩,⟨(R Z2679 u115 115),Z7785,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4512,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1038,Z5850,Z1038,Z1038⟩,⟨Z1867,Z6965,Z1867,Z1867⟩,⟨(R u113 Z2725 113),Z7801,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z4922,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1216 32),Z6120,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2047 48),Z7137,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3077⟩,⟨⟨Z405,Z5318,Z405,Z405⟩,⟨Z1481,Z6460,Z1481,Z1481⟩,⟨(R u48 Z2253 48),(R Z7397 u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3388⟩,⟨⟨(R Z775 u75 75),Z5608,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6770 u75 75),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2434 112),Z7616,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4751,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1094 u81 81),Z5930,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1922,Z7010,Z1922,Z1922⟩,(R u119 (R Z2836 u115 115) 119)⟩,⟨⟨Z293,Z5027,Z293,Z293⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z6238 u75 75),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u9 Z2096 9),Z7161,(R u9 Z2096 9),(R u9 Z2096 9)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R u9 Z513 9),Z5401,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u32 Z1533 32),Z6548,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2300,Z7522,Z2300,Z2300⟩,Z3456⟩,⟨⟨Z920,Z5704,Z920,Z920⟩,⟨Z1758,Z6810,Z1758,Z1758⟩,⟨(R u112 Z2480 112),Z7659,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3733⟩⟩,⟨⟨⟨Z175,Z4793,Z175,Z175⟩,⟨Z1133,Z6004,Z1133,Z1133⟩,⟨(R Z1971 u118 118),(R Z7067 u75 75),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z331,Z5137,Z331,Z331⟩,⟨(R u89 (R u74 Z1343 74) 89),(R Z6292 u75 75),(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2168,(R Z7324 u75 75),Z2168,Z2168⟩,(R Z3210 u118 118)⟩,⟨⟨(R u77 Z647 77),Z5470,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1582 32),Z6608,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u77 Z2340 77),Z7550,(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3515⟩,⟨⟨Z968,Z5768,Z968,Z968⟩,⟨Z1813,Z6855,Z1813,Z1813⟩,⟨(R u113 Z2558 113),Z7734,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4859,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u119 Z1184 119),Z6068,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2014,Z7101,Z2014,Z2014⟩,Z3018⟩,⟨⟨Z357,Z5221,Z357,Z357⟩,⟨(R u32 Z1426 32),Z6400,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2214,(R Z7359 u75 75),Z2214,Z2214⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5493,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1645 96),(R Z6715 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2388 112),Z7594,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3617⟩,⟨⟨Z1016,Z5812,Z1016,Z1016⟩,⟨Z1847,(R Z6922 u75 75),Z1847,Z1847⟩,⟨Z2648,Z7768,Z2648,Z2648⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4676,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1042,Z5860,Z1042,Z1042⟩,⟨Z1871,Z6975,Z1871,Z1871⟩,⟨(R u54 Z2750 54),Z7807,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z277,Z4929,Z277,Z277⟩,⟨(R u96 Z1229 96),Z6134,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2061 112),Z7143,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3087⟩,⟨⟨(R u74 Z499 74),Z5360,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u89 Z1499 89),Z6468,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2269 112),Z7493,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5649,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6777 u75 75),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2457 48),Z7622,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3668⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4758,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u54 Z1102 54),(R Z5968 u75 75),(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨(R u54 Z1930 54),Z7024,(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R Z2865 u55 55)⟩,⟨⟨Z297,Z5056,Z297,Z297⟩,⟨Z1307,(R Z6254 u75 75),Z1307,Z1307⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7307 u75 75),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,(R Z3152 u121 121)⟩,⟨⟨Z519,Z5413,Z519,Z519⟩,⟨(R u96 Z1548 96),Z6570,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2318 u13 13),Z7531,(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3488⟩,⟨⟨Z924,Z5723,Z924,Z924⟩,⟨Z1762,Z6820,Z1762,Z1762⟩,⟨(R u112 Z2484 112),Z7665,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3762⟩⟩,⟨⟨⟨Z180,Z4804,Z180,Z180⟩,⟨(R Z1144 u118 118),Z6024,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z1975 u118 118),Z7086,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R Z2993 u121 121)⟩,⟨⟨Z342,Z5164,Z342,Z342⟩,⟨(R u74 Z1353 74),Z6362,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2172 74),(R Z7330 u75 75),(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R u119 Z3251 119)⟩,⟨⟨(R u77 Z654 77),Z5475,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1602 96),Z6632,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2352 48),Z7568,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3522⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5776,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1818,Z6863,Z1818,Z1818⟩,⟨(R u51 (R u49 Z2579 49) 51),Z7740,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3847⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4873,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u119 Z1189 119),Z6076,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u119 Z2019 119),Z7109,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3035⟩,⟨⟨Z379,Z5274,Z379,Z379⟩,⟨(R u96 Z1440 96),Z6416,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2226,(R Z7363 u75 75),Z2226,Z2226⟩,Z3331⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z5498,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨(R u96 Z1649 96),Z6730,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2403 48),Z7598,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3632⟩,⟨⟨Z1021,Z5816,Z1021,Z1021⟩,⟨Z1852,(R Z6930 u75 75),Z1852,Z1852⟩,⟨Z2669,Z7774,Z2669,Z2669⟩,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4732,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5865,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6994,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z7821,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨Z284,Z4938,Z284,Z284⟩,⟨(R u96 Z1238 96),Z6142,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),Z7149,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3104⟩,⟨⟨(R u74 Z503 74),Z5376,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u89 Z1505 89),Z6492,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2279 112),Z7499,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3433⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5671,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1749,Z6796,Z1749,Z1749⟩,⟨(R u112 Z2472 112),Z7645,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3701⟩⟩,⟨⟨⟨Z160,Z4767,Z160,Z160⟩,⟨(R u54 Z1113 54),Z5980,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u54 Z1943 54),(R Z7055 u75 75),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R Z2892 u118 118)⟩,⟨⟨Z308,Z5067,Z308,Z308⟩,⟨(R u89 Z1335 89),(R Z6264 u75 75),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2144,(R Z7312 u75 75),Z2144,Z2144⟩,Z3158⟩,⟨⟨Z531,Z5422,Z531,Z531⟩,⟨(R u96 Z1558 96),Z6575,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u77 Z2330 77),Z7537,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3495⟩,⟨⟨(R Z931 u81 81),Z5749,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u51 Z1773 51),Z6839,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u113 Z2509 113),Z7671,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3813⟩⟩,⟨⟨⟨Z186,Z4809,Z186,Z186⟩,⟨Z1148,(R Z6040 u75 75),Z1148,Z1148⟩,⟨Z1990,Z7092,Z1990,Z1990⟩,(R Z2997 u121 121)⟩,⟨⟨Z347,Z5171,Z347,Z347⟩,⟨(R u89 Z1390 89),Z6372,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u74 Z2182 74),(R Z7335 u75 75),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3264⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z5479,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1606 96),Z6650,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),Z7572,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3564⟩,⟨⟨Z992,Z5786,Z992,Z992⟩,⟨Z1822,Z6872,Z1822,Z1822⟩,⟨Z2628,Z7748,Z2628,Z2628⟩,Z3854⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4904,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u119 Z1194 119),Z6096,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2023 119),Z7115,(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R Z3048 u121 121)⟩,⟨⟨Z386,Z5283,Z386,Z386⟩,⟨(R u96 Z1450 96),Z6424,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2236,(R Z7369 u75 75),Z2236,Z2236⟩,Z3339⟩,⟨⟨(R u74 Z715 74),Z5505,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1653 96),Z6741,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),Z7604,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3639⟩,⟨⟨Z1025,Z5834,Z1025,Z1025⟩,⟨Z1857,Z6950,Z1857,Z1857⟩,⟨(R Z2676 u115 115),Z7780,(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4736,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1089 u81 81),Z5870,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1905,Z7002,Z1905,Z1905⟩,⟨(R u119 Z2823 119),Z7841,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z288,Z4971,Z288,Z288⟩,⟨(R u96 Z1245 96),Z6160,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2076 112),Z7155,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3115⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5389,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u77 Z1512 77),Z6540,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u112 Z2286 112),Z7504,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3451⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5692,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1753,Z6804,Z1753,Z1753⟩,⟨(R u112 Z2476 112),Z7653,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4778,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1124,Z5996,Z1124,Z1124⟩,⟨Z1957,(R Z7060 u75 75),Z1957,Z1957⟩,Z2962⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5100,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 (R u74 Z1339 74) 89),(R Z6272 u75 75),(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2164,(R Z7319 u75 75),Z2164,Z2164⟩,(R Z3205 u118 118)⟩,⟨⟨Z590,Z5442,Z590,Z590⟩,⟨(R u32 Z1574 32),Z6596,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u77 Z2336 77),Z7543,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3505⟩,⟨⟨Z936,Z5759,Z936,Z936⟩,⟨Z1798,Z6849,Z1798,Z1798⟩,⟨(R u113 Z2551 113),Z7677,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3826⟩⟩,⟨⟨⟨Z190,Z4840,Z190,Z190⟩,⟨Z1175,Z6054,Z1175,Z1175⟩,⟨(R u119 Z2006 119),Z7097,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3005⟩,⟨⟨Z351,Z5193,Z351,Z351⟩,⟨(R u89 Z1401 89),Z6380,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2203,(R Z7342 u75 75),Z2203,Z2203⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5487,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u32 Z1636 32),Z6672,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2378 112),Z7588,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3613⟩,⟨⟨Z1005,Z5807,Z1005,Z1005⟩,⟨Z1843,Z6894,Z1843,Z1843⟩,⟨(R u51 Z2636 51),Z7756,(R u51 Z2636 51),(R u51 Z2636 51)⟩,Z3861⟩⟩,⟨⟨⟨Z262,Z4913,Z262,Z262⟩,⟨(R u32 Z1209 32),(R Z6108 u75 75),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),Z7129,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3054⟩,⟨⟨Z400,Z5298,Z400,Z400⟩,⟨(R u96 Z1457 96),Z6444,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2240 u75 75),(R Z7385 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3375⟩,⟨⟨(R Z747 u13 13),Z5570,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1657 96),(R Z6765 u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2430 112),Z7610,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3654⟩,⟨⟨Z1034,Z5841,Z1034,Z1034⟩,⟨Z1863,Z6961,Z1863,Z1863⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7786,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z4024⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32022 ok32022)
