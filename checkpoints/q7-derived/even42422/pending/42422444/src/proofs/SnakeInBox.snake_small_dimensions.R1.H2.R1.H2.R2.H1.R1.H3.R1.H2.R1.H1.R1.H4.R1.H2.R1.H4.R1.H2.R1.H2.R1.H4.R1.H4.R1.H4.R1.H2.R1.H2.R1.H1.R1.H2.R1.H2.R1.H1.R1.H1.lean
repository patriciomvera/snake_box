import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s9806 : Store4 := (node (node (node (node (node (lf 4899282961) (lf 132506990543024) (lf 4899282961) (lf 4899282961)) (node (lf 3154436111) (lf 3473723) (lf 3154436111) (lf 3154436111)) (node (lf 127557846040777) (lf 1933420) (lf 127557846040777) (lf 127557846040777)) (lf 14832853205)) (node (node (lf 12483543196) (lf 1144050661371723990) (lf 12483543196) (lf 12483543196)) (node (lf 135802505322663) (lf 3228003) (lf 135802505322663) (lf 135802505322663)) (node (lf 5302214727) (lf 134156257230956) (lf 5302214727) (lf 5302214727)) (lf 23757471850)) (node (node (lf 100067236446375) (lf 68727732084845) (lf 100067236446375) (lf 100067236446375)) (node (lf 12685107357) (lf 3252619) (lf 12685107357) (lf 12685107357)) (lf 14027432137) (lf 1621361843598065704)) (node (node (lf 128654538801323) (lf 3178789) (lf 128654538801323) (lf 128654538801323)) (node (lf 1564861) (lf 111061815083046) (lf 1564861) (lf 1564861)) (lf 16577716439) (lf 7181262891))) (node (node (node (lf 95668115996815) (lf 66528306159669) (lf 95668115996815) (lf 95668115996815)) (node (lf 105015105872015) (lf 3227975) (lf 105015105872015) (lf 105015105872015)) (node (lf 129206509478091) (lf 111063962566726) (lf 129206509478091) (lf 129206509478091)) (lf 16980353237)) (node (node (lf 1548445) (lf 1121531563521933528) (lf 1548445) (lf 1548445)) (node (lf 16711622839) (lf 3178857) (lf 16711622839) (lf 16711622839)) (node (lf 114912858300615) (lf 137455463252086) (lf 114912858300615) (lf 114912858300615)) (lf 15705358564)) (node (node (lf 1384489) (lf 1139544861982818492) (lf 1384489) (lf 1384489)) (node (lf 16980091037) (lf 3416479) (lf 16980091037) (lf 16980091037)) (lf 1753300) (lf 9150634525732254580904)) (node (node (lf 3288703019) (lf 3162407) (lf 3288703019) (lf 3288703019)) (node (lf 104466222612656) (lf 1392682) (lf 104466222612656) (lf 104466222612656)) (lf 14564368585) (lf 16846250187))) (node (node (node (lf 13960085649) (lf 1117027413064843444) (lf 13960085649) (lf 13960085649)) (node (lf 11879702673) (lf 3162443) (lf 11879702673) (lf 11879702673)) (node (lf 128657491853515) (lf 135253218738246) (lf 128657491853515) (lf 128657491853515)) (lf 17114587355)) (node (node (lf 122058542669966) (lf 69827243696187) (lf 122058542669966) (lf 122058542669966)) (node (lf 12685107371) (lf 3211631) (lf 12685107371) (lf 12685107371)) (lf 113813078204559) (lf 16577798375)) (node (node (lf 128104984289447) (lf 140204243140798) (lf 128104984289447) (lf 128104984289447)) (node (lf 12819325103) (lf 111060204470286) (lf 12819325103) (lf 12819325103)) (lf 16443482325) (lf 893035)) (node (node (lf 892973) (lf 3309863) (lf 892973) (lf 892973)) (node (lf 179226167328839) (lf 129753781469226) (lf 179226167328839) (lf 179226167328839)) (lf 14832853195) (lf 13429734148749316948012))) (node (node (node (lf 450591) (lf 13798732086666477846614) (lf 450591) (lf 450591)) (node (lf 1482805) (lf 3342667) (lf 1482805) (lf 1482805)) (node (lf 130306960629963) (lf 135253487173706) (lf 130306960629963) (lf 130306960629963)) (lf 1827033)) (node (node (lf 1368103) (lf 1144052860663447770) (lf 1368103) (lf 1368103)) (node (lf 1126004373065261226) (lf 3342703) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 14027448525) (lf 16577781927)) (node (node (lf 10994736881380318609451) (lf 3482023) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 12819292319) (lf 135249460641806) (lf 12819292319) (lf 12819292319)) (lf 7986667591) (lf 1007723)) (node (node (lf 1433647) (lf 3244331) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 9224281857446180896810) (lf 1646665) (lf 1646665)) (lf 16846151899) (lf 1648379043382935598)))) (node (node (node (node (lf 1216014783430656015) (lf 7986913395) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 97318524477583) (lf 3350935) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663051) (lf 1998964) (lf 1663051) (lf 1663051)) (lf 14832853197)) (node (node (lf 14631026844) (lf 2039929) (lf 14631026844) (lf 14631026844)) (node (lf 135252682408119) (lf 3260771) (lf 135252682408119) (lf 135252682408119)) (node (lf 43435743043599) (lf 135255768875116) (lf 43435743043599) (lf 43435743043599)) (lf 1892581)) (node (node (lf 126455515512999) (lf 139105067245805) (lf 126455515512999) (lf 126455515512999)) (node (lf 16980091067) (lf 3277175) (lf 16980091067) (lf 16980091067)) (lf 16174948557) (lf 9150666052579048063176)) (node (node (lf 128655344107691) (lf 3195173) (lf 128655344107691) (lf 128655344107691)) (node (lf 1564849) (lf 134151559610406) (lf 1564849) (lf 1564849)) (lf 16577650887) (lf 16846266603))) (node (node (node (lf 113260302041231) (lf 13724918087124272185396) (lf 113260302041231) (lf 113260302041231)) (node (lf 855780697969049742) (lf 3260743) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1053962173398221003) (lf 127556637229126) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 14832803997)) (node (node (lf 1810589) (lf 1121531563521802424) (lf 1810589) (lf 1810589)) (node (lf 16711622809) (lf 3211625) (lf 16711622809) (lf 16711622809)) (node (lf 114912858300559) (lf 9224434997425697816650) (lf 114912858300559) (lf 114912858300559)) (lf 15906709733)) (node (node (lf 335911) (lf 2089087) (lf 335911) (lf 335911)) (node (lf 4228341815) (lf 93468018163726) (lf 4228341815) (lf 4228341815)) (lf 1786068) (lf 9150666052579047833768)) (node (node (lf 4094009387) (lf 3211559) (lf 4094009387) (lf 4094009387)) (node (lf 1630279) (lf 108863060230186) (lf 1630279) (lf 1630279)) (lf 16711885013) (lf 16846250155))) (node (node (node (lf 1745049) (lf 1135041811574325428) (lf 1745049) (lf 1745049)) (node (lf 16174686383) (lf 3195211) (lf 16174686383) (lf 16174686383)) (node (lf 128657491869899) (lf 137452242026566) (lf 128657491869899) (lf 128657491869899)) (lf 14967038159)) (node (node (lf 3557138473) (lf 69827243499579) (lf 3557138473) (lf 3557138473)) (node (lf 16845873339) (lf 3244399) (lf 16845873339) (lf 16845873339)) (lf 122609439694991) (lf 15638257863)) (node (node (lf 128105521160359) (lf 3219847) (lf 128105521160359) (lf 128105521160359)) (node (lf 12819325087) (lf 127552879132686) (lf 12819325087) (lf 12819325087)) (lf 1810645) (lf 8255283307)) (node (node (lf 129754184655018) (lf 3326247) (lf 129754184655018) (lf 129754184655018)) (node (lf 126457663258823) (lf 134151828045866) (lf 126457663258823) (lf 126457663258823)) (lf 16846135515) (lf 13429788191944845393964))) (node (node (node (lf 712759) (lf 13798732086666477846582) (lf 712759) (lf 712759)) (node (lf 1499191) (lf 3318163) (lf 1499191) (lf 1499191)) (node (lf 120960239378634) (lf 137452510462026) (lf 120960239378634) (lf 120960239378634)) (lf 1810649)) (node (node (lf 161631296618535) (lf 1144052860663447738) (lf 161631296618535) (lf 161631296618535)) (node (lf 4094124085) (lf 3457393) (lf 4094124085) (lf 4094124085)) (lf 14027448521) (lf 15503777959)) (node (node (lf 1342130966160048171) (lf 3244303) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 12819226783) (lf 137448483930126) (lf 12819226783) (lf 12819226783)) (lf 14564384967) (lf 876619)) (node (node (lf 25841409253391) (lf 3309867) (lf 25841409253391) (lf 25841409253391)) (node (lf 7047028807) (lf 1622086) (lf 7047028807) (lf 7047028807)) (lf 16846119115) (lf 1648386739964330030)))) (node (node (node (node (lf 1216014783430770703) (lf 8255348851) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 105015105904807) (lf 3408193) (lf 105015105904807) (lf 105015105904807)) (node (lf 1486246156383649867) (lf 2015350) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 16980353243)) (node (node (lf 14631256220) (lf 66528440393833) (lf 14631256220) (lf 14631256220)) (node (lf 3825655861) (lf 3309923) (lf 3825655861) (lf 3825655861)) (node (lf 5302214671) (lf 135256305746036) (lf 5302214671) (lf 5302214671)) (lf 1925349)) (node (node (lf 126456052383911) (lf 1139548161054703804) (lf 126456052383911) (lf 126456052383911)) (node (lf 16980091061) (lf 3187075) (lf 16980091061) (lf 16980091061)) (lf 14027432081) (lf 9150666052579048063144)) (node (node (lf 128655344124075) (lf 3309861) (lf 128655344124075) (lf 128655344124075)) (node (lf 1548465) (lf 135251071254566) (lf 1548465) (lf 1548465)) (lf 1108007568621101254) (lf 15906726091))) (node (node (node (lf 113261375783055) (lf 139104664461525) (lf 113261375783055) (lf 113261375783055)) (node (lf 7583703057) (lf 3293511) (lf 7583703057) (lf 7583703057)) (node (lf 119860593524939) (lf 129755660517446) (lf 119860593524939) (lf 119860593524939)) (lf 16980353181)) (node (node (lf 12819095695) (lf 2056315) (lf 12819095695) (lf 12819095695)) (node (lf 1531963) (lf 3309929) (lf 1531963) (lf 1531963)) (lf 114912858267791) (lf 16443580645)) (node (node (lf 7046766631) (lf 8523833463) (lf 7046766631) (lf 7046766631)) (node (lf 8523341883) (lf 1163278) (lf 8523341883) (lf 8523341883)) (lf 1786070) (lf 9150666052578913616040)) (node (node (lf 368683) (lf 3227943) (lf 368683) (lf 368683)) (node (lf 179225630408775) (lf 111062083518506) (lf 179225630408775) (lf 179225630408775)) (lf 16711884953) (lf 15772246187))) (node (node (node (lf 1745053) (lf 69827109511223) (lf 1745053) (lf 1745053)) (node (lf 11879686313) (lf 3244363) (lf 11879686313) (lf 11879686313)) (node (lf 7315497035) (lf 127556905664586) (lf 7315497035) (lf 7315497035)) (lf 17114587351)) (node (node (lf 19596148776) (lf 67627683373115) (lf 19596148776) (lf 19596148776)) (node (lf 16845889723) (lf 3285391) (lf 16845889723) (lf 16845889723)) (lf 122609439662223) (lf 15638257831)) (node (node (lf 127555698294953) (lf 3318163) (lf 127555698294953) (lf 127555698294953)) (node (lf 17114325179) (lf 129751902421006) (lf 17114325179) (lf 17114325179)) (lf 2007253) (lf 7315742795)) (node (node (lf 129754989961386) (lf 3162411) (lf 129754989961386) (lf 129754989961386)) (node (lf 126458200129735) (lf 135251339690026) (lf 126458200129735) (lf 126458200129735)) (lf 1810651) (lf 7583948847))) (node (node (node (lf 14497022105) (lf 13798705064518622036022) (lf 14497022105) (lf 14497022105)) (node (lf 7986405415) (lf 3162467) (lf 7986405415) (lf 7986405415)) (node (lf 129757137731789) (lf 134155988795496) (lf 129757137731789) (lf 129757137731789)) (lf 1777873)) (node (node (lf 161631833489447) (lf 1135045110511911098) (lf 161631833489447) (lf 161631833489447)) (node (lf 12685107381) (lf 3178869) (lf 12685107381) (lf 12685107381)) (lf 16174948559) (lf 1908841)) (node (node (lf 1342130966965370923) (lf 3293455) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 17114325167) (lf 1359910) (lf 17114325167) (lf 17114325167)) (lf 16577667287) (lf 876587)) (node (node (lf 3154468903) (lf 3326251) (lf 3154468903) (lf 3154468903)) (node (lf 128107132035271) (lf 1654858) (lf 128107132035271) (lf 128107132035271)) (lf 1794251) (lf 7584194665)))) (node (node (node (node (lf 113811198828687) (lf 8255365235) (lf 113811198828687) (lf 113811198828687)) (node (lf 96218744414351) (lf 3211591) (lf 96218744414351) (lf 96218744414351)) (node (lf 1486246157188972619) (lf 2048122) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 14832804045)) (node (node (lf 14631256222) (lf 136905775554793) (lf 14631256222) (lf 14631256222)) (node (lf 12416639145) (lf 3342691) (lf 12416639145) (lf 12416639145)) (node (lf 5302181903) (lf 137455329034356) (lf 5302181903) (lf 5302181903)) (lf 1925351)) (node (node (lf 126456052433063) (lf 1139548160517701820) (lf 126456052433063) (lf 126456052433063)) (node (lf 12684992669) (lf 3219847) (lf 12684992669) (lf 12684992669)) (lf 14698602709) (lf 8855486620552901755048)) (node (node (lf 1417261) (lf 3326245) (lf 1417261) (lf 1417261)) (node (lf 1515697) (lf 137450094542886) (lf 1515697) (lf 1515697)) (lf 14564384981) (lf 15906726059))) (node (node (node (lf 113261375897743) (lf 1135043461982748884) (lf 113261375897743) (lf 113261375897743)) (node (lf 11879702701) (lf 3342663) (lf 11879702701) (lf 11879702701)) (node (lf 128656686547147) (lf 134153707094086) (lf 128656686547147) (lf 128656686547147)) (lf 14967070927)) (node (node (lf 14966579343) (lf 69827243696219) (lf 14966579343) (lf 14966579343)) (node (lf 1414197357364871227) (lf 3244397) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 122609439695047) (lf 16443613413)) (node (node (lf 860201) (lf 140204511576254) (lf 860201) (lf 860201)) (node (lf 12819325111) (lf 108861181181966) (lf 12819325111) (lf 12819325111)) (lf 1744981) (lf 1925227)) (node (node (lf 7315234859) (lf 3260711) (lf 7315234859) (lf 7315234859)) (node (lf 179226167279687) (lf 127554758180906) (lf 179226167279687) (lf 179226167279687)) (lf 1794139) (lf 1941613))) (node (node (node (lf 116560313417880) (lf 69826975031351) (lf 116560313417880) (lf 116560313417880)) (node (lf 11879653521) (lf 3293515) (lf 11879653521) (lf 11879653521)) (node (lf 130306155323595) (lf 129755928952906) (lf 130306155323595) (lf 130306155323595)) (lf 14967038111)) (node (node (lf 19596214312) (lf 139105067163867) (lf 19596214312) (lf 19596214312)) (node (lf 16845856939) (lf 3309935) (lf 16845856939) (lf 16845856939)) (lf 7583965201) (lf 16577781959)) (node (node (lf 1400875) (lf 3350935) (lf 1400875) (lf 1400875)) (node (lf 12819292335) (lf 134149948997646) (lf 12819292335) (lf 12819292335)) (lf 1761367) (lf 7315742763)) (node (node (lf 129754989985965) (lf 3195179) (lf 129754989985965) (lf 129754989985965)) (node (lf 126458200178887) (lf 137450362978346) (lf 126458200178887) (lf 126458200178887)) (lf 14967070923) (lf 1648386740367212590))) (node (node (node (lf 14698373279) (lf 13798732086116386258998) (lf 14698373279) (lf 14698373279)) (node (lf 135802102669479) (lf 3195235) (lf 135802102669479) (lf 135802102669479)) (node (lf 1695823) (lf 135255500439656) (lf 1695823) (lf 1695823)) (lf 122060556402896)) (node (node (lf 161631833538599) (lf 1144052309766652090) (lf 161631833538599) (lf 161631833538599)) (node (lf 12685107373) (lf 3211639) (lf 12685107373) (lf 12685107373)) (lf 14027448465) (lf 66528037642281)) (node (node (lf 102266259734699) (lf 3326223) (lf 102266259734699) (lf 102266259734699)) (node (lf 1441185969646010416) (lf 108862791794726) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 14967038151) (lf 8255266891)) (node (node (lf 3154468879) (lf 3391803) (lf 3154468879) (lf 3154468879)) (node (lf 128107668906183) (lf 1900648) (lf 128107668906183) (lf 128107668906183)) (lf 2056411) (lf 13577312604388730732592)))))
set_option maxRecDepth 524288 in
private def p9806 : Prog := (q (q (ReplayFast.packedGroup 6 0xf6a1efc02701b6022a121c1e3035e0d42069c2430471027e0dc8087013e09a404380a101a50f7609880f681430284044804687b7089c10743bb84e60eea1e9c3d3047d0ad60ee82b48547076415142f983b20be2195c1db03b20caa1b8c06700f20f5a15ac353065a01f41be422384460dc2151c2a303a70ad40e94211844e0842032c1eb00c9080607e820084a30bd410382f681ab035412841f980de016a09ac1d103f104b609a812d033d0f660ed812506750eee02683ba81cb013403e80e483fb01e408f800483f307f40fc43d7809a039607283a4818f031c03143d5809a06941328271077700d41dd83a4814f011c053804287a7092c0fd409f813e011a1e3c1a503460256043828304d2025415d40558086011c053805483f307e41e383a4873b055c1e440e783ba0a9a028c0e301ce01441ce40b5808e02d402141938346056c1e281488227044c09c8192831b056c07f818c87a303e40c643cf85a20784165436380fa0e9219ac157066904460c08187022100f6026803c84df0784083403d813a00f413783628323064408843bb80ce0eea06fc17b01be06460c88112879b06040cf421d8406087210cc1d904310f2e06780a2814b02ec0524197832e0eda1bac20306e907c60ea81f0874f06c41d340df83d2037a1e4c1bb01ed06360dd80f4819306340644355824e02041aa41d3840e074a1e3c35f04d90876112821c870707741c1439783b20e5a1d5c1e700c90b260b1814c843f0b240fd41d3849a087a03ac1d300e90abe047807684d3021c021424180fe07740fc413b81ea04ec07b4139822204e4089423b83c6090c11e41918272060c0a683ab029503760f58243047a08ec06e819083e701c401a40e584d200d203ac241040a0abc0f9407380e6039403a410583b604121e2c16902ce03d21e1c1b5038d0f060dc81a88127050c04943bd877a0efe0928127061106160c2824682030504080811c877b0b3c09082d0877701e40304165829a052c0b381648773092c11f43b78376011a1d7c3af03810ed60bd814c87670494083419783760194021809580c2033c053809481a7019404a80608063065c01840bf81a600c204ac095017e03a21d8c08700110ebe13e82ac875b06ec07943ab82ce064e0c9819e81bf05ec08840a58196029406f43a982f6052a0c1c183030e052a1a6c1e306990e9e029809f0089085e10b81fa850b0a14076437783da06a2159c2b303f50aae0f580b700c5087615581cd03820ddc10e439583d60e521cbc331040e0aca10cc207072e093410c42a985520a721d2c04d00750e8e10181a08743079c0d4439f83ba016a1cec0a300890d8e10183628737020401d439980fa00ea1cbc2b505450e5605b806486d301b41b4409381260802157c2af054102460488010820b04840824393805a0224007439182fe05321c7c225038109be15a826e871b04f407942c984ae0ae214ac1b301e507c6150829500de0abc13c805b022a07c2124c06f0591030e11f823901860922054c0a9045505460a8814a82f303f407f8179029a052c0af8151033d0e2e0bf814a82a7054c0a5417982e605e40cf4389847a09240708250870f038c07380a2870b0144021425d84ba09ea164c2a105920a721c1c2a104f20d0a1c0c04b006907d609080f083e304140fa81f086ff01ec1bec09d007d0dee03d803e86f301ec02d40ef81f603ba1bbc09b009201121bac225041502d605380a2816702cc05a80e886e701bc1b74371813208421b7c04f00690db6021804900690b2613c833d006a016c024807900850b1e1128353039a0872162c0ad00b90b0608a8104857b048c078427f859209fa157c2c1055d0aae16382aa85530b1415e42a5858a0aa20d0c2a503410cc612681d903f5046e0a0811a8567068419882b286d703b4131c28704c50da61308034853b0a740d0429b810e003a12ac255020e05bc14d814c86cf076c19d433584aa041c0b7814c8537055c19a4283810e011a12fc28304bd097614d825c86cb05640784363844a0872161c17d02250ad615a82c286c303c4142c28704ed09860d0828504c10d661ac828886bf0b04159435d858a098401a435b83b20cd21acc2c1056607ea19bc1dd06650a7e14f833685470a8c0d04357868200f2158c2c705610d561a4803e854f0a9c0d04353853e068215bc07f00b5086e03f805c841b08340d441f7852e0ada0c8c19104a106fe0fb81bf043503260648246857f05540a542bb810e019212cc1b1035107fe08981e50239073616382be8397096415d4137839a068c0e5408d811a04dc0ff4351837606a2142c2c50539046e0c3811a81bf0a1406f4101833604021a7c1eb03510d360d581a8869705a40a0810084d70684135803a851b0014144825b8582096a13ec29b051909a619e826884af095c13e433983c2041c19c805c84e7095c139434984e603c412b828e868f0a3414d827086770cec0d0429585820a52133c25704cd0d1619e8274868701f402d4341834209ae13582c7053d0cfe040803e867b0b14130433b854a0a5c083433984f60a5e14d829684ab0a5c0d0825505490a4e08380f1050e0a4a129c27704a609ac01d43378406068219ac1a101e20a7c143c2c7050d0cce0d0833300b909e6160827885430a840d0433384f20cc616082a0865f09dc196c2c704d5) (ReplayFast.packedGroup 6 0xf3c0ab804d01ca01f4034803902c60b3c1de803a8073055c11682d9015e0b5c101821b0402029408b401b8036000c01c8371007201340f181db01020e94136827906be00fc032805d015a018a032c3e101160baa01fc08103b601341358247007d018e0bf812507a500fe17a817f0722080c05782f280730f24177807b0722055c0bf812500720f84185835503ea00641464039863e02bc18e82030569006e00180df05a20c541b8824705d9000e032806b0072023403182cd037a0204174800303ae01bc13b803f050e006c15e4003845a0e440ab8003057902360328039011a018e0f580b700c502361668065011a0f8417d408d85d2087c19182b5040605b4190406580d601940ed8119059e060c16c817f0722055c05781f5018e0b5a032c1ab03c6023412c8064818f09f41d1406583c600e40ed808102fe031c032839102ae07fc1518252818f02dc1ca83df0555019617a817f072202bc03282f2811b06ac0f18183011a072c040812503b60c440bf83910716053c057830f04060b1c1c1828f043a0854019820a815f08ec06a80d2811b02340d581e3024a02040e582eb06220c3c0bf80b70406044c125821c811b06ac0f181cb05d602dc06e839480d7037c0bf839102ae01ac1e482ec80d70b44116807b00d60c24046831703ae09dc14383bf01e1023618482d1037a07bc1de800301e101ae08c82c9062e0c64070837e80070a2412d827906be049c0ee8169056e090400181fb019a01ac04680c7015d038619781d680cb076c032829e811f0a5c0c7408b873608241388157052e05340b7818e80e7080c18140658102048c143832d05620af410b833e80c70194031808f0116038403941d780f607e209dc04d03ae04ea147c07d06c1045e03e833681870ed4061815f02b6033a061c3a9076a05ec0f482c902be030c0c4823d022e08e2123c06d048d0a2e090836684df055c137428183c208c20e4c2bf039202aa13fc1db046109be14781f484c701b41c1405b80b601e41b6425584c60dba041c083070908de1028123066a0aa20b9c3c7069d04b60278265055a04b413f415382e6054a11ac19f01fa03ca118c12104a908be0ed806f06c60cbc1a1421f80de01ec0fc8345070107de0d6825902aa0afc11b83da839305bc0ab81c881eb077c03e812101ea087c118823503f607dc137421f824201f40ef828100ba08bc10f40f580fa077c199833b04660872079c0f301e90986025835683a7074c14542238526011403c809b072e084408f839c837f0124149804500f2026c0df4209824e020401d419584c206520e0c34104460d6a096c209038103ce09680f284a707d40908358830706c41a6418182e605420a4c16f07b103ee090807d01f502c60588026825b056c096414582c203ca07dc0fb074a0d1c076413387c605dc0a5412b825604ca097c17d025e043204bc097028a004206bc0fd01ae067c0c1810c825f04c4097413b80de094a061c0c301aa0e22039c073055e019208cc1b30699045e0b180d4817306ec0a480b9029901de0d9813b00ee03d207fc1b90592058c05c814881c705f41c640d782ee0602067c119022e067a03bc0ff033d017e06b80cf01c6038403b805e843b076c15941fd83a20caa07cc1e104360a9c1a9809b0032097c10e83b701f207f21bac20703be0a9a1b0c1dd04d50d6e13f826384c603ba1a0c04f01f60ebc07741ff824e0d840b4418780f20f3208dc18703fe046a163c34106f504ce099819e84bb09740014055808e029c02a80e3014507f60fe80f284cf099c1dd42a3815a0ee20c0c171033d02e60c083c5017109fe02780368437080c16341c983b607220fcc1d703f105a60ee821a82c305a40b04211840e0a8a062c227035a083c062821081230514048419580e20e02065c04d00da09fa052c0cb014903560ca80d48553049c1ad425380f6094c1bc42938376010a097c17d021a04bc094814b029a008c0b3818b033d09fe1cc832f073d036e11781fa80b701bc02d403181b600c2069c1e301a5080610182a906e907260908292836f05f40c8418f83b60eca07bc1b702c602ee0a6814901ee04ec0c78181078a067a052c0bb014a09fc05741c58366072410081c483e3080c0f843e3829605240b8815d033d0a1615b812705090f36036805a873f01f41cf4045837601121b5c0fb06d60dba1b8c2ab06e20e5205fc1e70129008e01180bf00490f261c5817f016e0d2600a8024822305f4088814c867305d40a9420b8552082a0c9c163032605320b6c155071504460d2817d0222052a03ac11500e902ae0aa8148803b02ac0b6801c82c3061c0a0819e81a305840a640bd817a03440744281824201f419c403f807e0cbc02d41a3827e0a02060c2ff01f60bea05cc1bb079204ec0c7819e8163008c06080b8804302c4010403b869200ea0c9c1a301ee063c09d814903260f321e0c1e307810f860b1839087430a5c08242c183560e820eac1d505810f5e10182a0875701fc1cb405b83c2016a15bc1dd056d091e03d83d6848b049c0784185848a06140a882468503025c008423f82ce06240cf41cb836606a2089c1eb047d04460888112818f072c1404021818e008203bc3ab00ed0e360d381908227059c08941c381fa0e340e143df811e0f7a028c1b500a1037e0f480de814306e405043db835a)) (q (ReplayFast.packedGroup 6 0x1bc15b400d8782022a004c007037200240b982e9000e0034004817f002e0042006c007001201b406f839102fe005c0ab8255062900260078009000e06e400682e9017e0c02006c115001a0ba2007c009000e06e417483c706ee0bf2006c269009207cc1d082648013002418381c906060814140400985fa001c05081b90012015c015817d022203440a6814b02ba0ce4009801500da04ac0cf8025021a003c0a180ad001a01e402c8275067a00d40188049078500260f2819102e205dc00d824f033a05740168132800f00241e480070017001417d400785d2001c004800b060200fc0084019818203b2008c06d0021002e0058006802304841b582fe801704540f78121020a006414881b5067a00c2004c009010e002c02a81a705760044002802f003e0592005c1b500450026047800702060204002800900160bac185804f06d1002e0038103010208c2004c0070016001417580e704ae001417581b5030e0022005c00b000e040c04082a106be06d4090828b02de008403c833103f60bd4119833280170014003810301020ca409081a104fa002a003c03905fa037c003400b86ca0c4a003c02703ca05f407182c30016001c00440398072037c17e403985fa038c01c802705d100e6182808d03ba0924180403186020dcc17f402984fa04b200bc0a100620e9c07480b300520092007c393021a0174080800d012600c41d3800f002e02f4012402b83b2077417b4011810e0a6c1d8813f0021002602380b501b20022010c047014e0082007c02b00520474074814100a60f0a005c00b016204e404480108013003c00481a3008500c60da8082801b003404b8042802300240d18011070e0102005c00f00160244086401d82b20072016c16b0441009e0f680e3012900760e981f48037079409580cf021d006602d829703a9001607b8305004e000c00d800503ce00740168019063500b60ed8003013a02341304005804e006c0168005062e0744001808503290016002813103da0b0a016c0270206000c0fe800306020c1c1038194804f001400d82dd0376008e0438283014e017c051401d800a04c4161401b805a008c17a802700360b940d9801d00d6098a011c023004d00b6018802d004e06cc011801d007100b60138031013a008c01682ed00f6094413040238366001405d8153004500b60028077036604c41ee829502be035a013c03105d2077403e8027007a0c7c1b1826d065a09e41a9802d00d500f603e81dd06fa09b413c802d007301ac15a402d858a00b2013c07d004e0bf4182837d04e605b41ba83068063006c16e402d82fe0d241c54027807a0014071817d025e03cc1a5814a80430f2c051802d004d006e00d802101020ba41838305040e088c0248368803b00c4002401b80360ba400e83048037001408c818d00a2006a00ec38b02fe07740dd801d0486005402a802500f202b40398332803b007417e80690601006e1c8817f071600e4011804503160624012801b0166069402981c48103076c040408b872205fc0574085840e0c6a040c1dd05f10016002817d025e038c088814d0352052c0af81090289019608880e306ed001600282fc80430444097817d01720d440a5815f021205841d6401983b2006200ec17b03d206ec1a88193076a0ea40af801b041a08fc06181290215001600e8003010a00140b180aa800b001416c82db03be007400cc20701150016042801d03b60064092808100ca0ca4010825f04e60012032c08106fa09c403282be810b03dc035801d03b6021416c808b813a0982042c01d00330a9c12f8273024a0204002c33f0032001203bc19b0332056c03b4021824a0a6415c80db031d007600e82dd004203fc0b6808b02da0f240dd80ff05fe02e40ab82cd060a0c0c07c82e880430b7401080ff010a023e182808d840e0c1a042c1db01fe0b341828307053a0d4c15281cd010a0c0c0a482be811701cc182408587ae0d7c1128207049a08640df815707a20e3a03dc1e103be0bda035c06b040a080c194406b864a081c193406582de023a00ec01d05ba019407f806980c60c140f8816d0605019608c830080c70f24174405b80de099413d805a80bb050408d4045808a08a201fc1b5069900ee0d882c0806300f405d802382b600fa010c2ff003b00ec16e805d01fe01440c681b3020602e4160815f03fa008c07e8021075a011400e811f027a06b40e38049057e05bc0a3810705220cf401b80990426032400b4021836603f40e183ad034a04f40cb8137010a00c4029802101d1017616581b305ee02e407f812500ba011c03c839705e901760ab809b04220bd2011c19f02ea008a022c22b0152014c02240238056008a01ec17502a100ee07b82cd060a0c1c09283aa800700f406f8003007603ec17e400380060dc4174400380060f24177403d807a032c01d403d80ba00ec1e4839107c205b40ab82f5007a0bca02ec3c905d500ee17f80038792037c00183910716059c17e8153007e055c17d803b05d100fe0d9815f046900ee025807d024200ea01cc1b3030205e4079401b8472035411e4003800600e4169801b06e20b2a00dc0df0006006c01c82d105aa08bc16940398036037c01c8371007e091c1b882f10102049409a403f862e04ec176403980060bfa00dc00301be006c16983c90716053c1c8817f0596) (q (ReplayFast.packedGroup 4 0xcf400c8017000600141898013006a0134185803b00220c3403a830e8027001400c8001003600340338033002601e403081e700e20c3200dc00d000e0cf4000804b006d0066006827f0029004601d8010802f000400a8003000a0c1417d8307013a0072006c00d0002000c00a8005011e0bec00b830103ce00ec17f826704de02aa00bc00505f6003400081ef002e0bfc055815502ae03bc0e0827d07a9005e0008003011e0044006c0010006003200ac06505f9000600b800505be0004170801503920b8a00ac00105c20f2400a82e680030b740f68000802f00240054007800e0a72009c26b000f00140038013001207741754013839e0004003c2dd0006005a000c001013e001a008c155035a07dc009400f800a0044007817d057d004600780df001a098a007c00305fa0bec07a8306801b0c1c1028302801300240004007800e0006166800b001e0004091800d03920c1c0ed823706050036075800d007e0c0c13f82ff018200a400c400f8002004417e40018016003c0e48301060600040318015060d003e00582fd0222038c0be8377029a055c122800f0511005e0ec8306801f09e400782e8802b081413f400d835e0032009c227041e03140c2401183ca06da000c06f056e0a14008827500020d72008c12700fe097415b400f8602) (ReplayFast.packedGroup 0 0x160004001800f05d1000e00482dc8003000400a800d000e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9806 : (runProg 5 (evenMask 217) (s9806,get4 s9806 0) p9806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  intro h9 h25 h34 h50 h51 h55 h66 h75 h89 h98 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6493 u25 25) u34 34) u89 89) u98 98)
  have u80 := (R (R (R (R Z6494 u25 25) u34 34) u89 89) u98 98)
  have u64 := (R (R (R (R Z6495 u25 25) u34 34) u89 89) u98 98)
  have u128 := (R (R (R (R Z6496 u25 25) u34 34) u89 89) u98 98)
  have u11 := (R (R (R (R (R Z7343 u25 25) u34 34) u75 75) u89 89) u98 98)
  have u10 := (R u11 (R u9 (R u1 Z408 1) 9) 11)
  have u13 := (R u11 (R u9 (R u1 Z417 1) 9) 11)
  have u41 := (R u11 (R u9 (R u1 Z421 1) 9) 11)
  have u74 := (R (R (R (R (R Z7238 u10 10) u25 25) u34 34) u89 89) u98 98)
  have u77 := (R (R (R (R (R Z7434 u13 13) u25 25) u34 34) u89 89) u98 98)
  have u105 := (R (R (R (R (R Z7690 u25 25) u34 34) u41 41) u89 89) u98 98)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u4 := (R (R (R (R (R Z6829 u25 25) u34 34) u68 68) u89 89) u98 98)
  have u6 := (R (R (R (R (R Z6982 u25 25) u34 34) u70 70) u89 89) u98 98)
  have u18 := (R (R (R (R (R Z7512 u25 25) u34 34) u82 82) u89 89) u98 98)
  have good : Claims4 f s9806 := ⟨⟨⟨⟨⟨(R u4 Z160 4),(R (R Z2890 u119 119) u128 128),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u55 Z1167 55),Z3594,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R (R (R Z7692 u25 25) u34 34) u89 89) u98 98),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,(R u112 Z2375 112)⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R Z3046 u121 121),(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨Z1404,Z3769,Z1404,Z1404⟩,⟨(R u55 Z1989 55),(R (R Z7724 u25 25) u89 89),(R u55 Z1989 55),(R u55 Z1989 55)⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z3163,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1548 96),Z3854,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2067 112),(R (R Z2652 u50 50) u51 51)⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z3488,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u96 Z1643 96),(R (R Z7580 u25 25) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u105 Z2227 105),(R u49 Z2700 49)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z2950,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1191,Z3645,Z1191,Z1191⟩,⟨Z1900,(R (R Z7697 u25 25) u89 89),Z1900,Z1900⟩,(R u112 Z2386 112)⟩,⟨⟨(R u77 (R u74 Z703 74) 77),(R Z3099 u128 128),(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨(R u96 Z1446 96),Z3793,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2004,(R (R Z7732 u25 25) u89 89),Z2004,Z2004⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z989,(R Z3210 u128 128),Z989,Z989⟩,⟨(R u96 Z1561 96),Z3875,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z2678⟩,⟨⟨(R u18 Z1096 18),Z3498,(R u18 Z1096 18),(R u18 Z1096 18)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R (R (R Z7633 u25 25) u34 34) u89 89) u98 98),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u112 Z2279 112),(R u113 Z2724 113)⟩⟩,⟨⟨⟨(R (R (R Z405 u68 68) u70 70) u80 80),(R Z2996 u121 121),(R (R (R Z405 u68 68) u70 70) u80 80),(R (R (R Z405 u68 68) u70 70) u80 80)⟩,⟨(R u96 Z1235 96),Z3661,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7703 u25 25) u89 89),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u112 Z2430 112)⟩,⟨⟨(R (R Z775 u75 75) u80 80),Z3118,(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,⟨(R u77 Z1500 77),Z3820,(R u77 Z1500 77),(R u77 Z1500 77)⟩,Z2016,(R u113 Z2603 113)⟩,⟨⟨Z1022,(R (R Z3262 u119 119) u128 128),Z1022,Z1022⟩,⟨(R u96 Z1600 96),(R (R Z7120 u25 25) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u105 Z2168 105),(R u55 (R u49 Z2682 49) 55)⟩,⟨⟨(R u18 (R u6 Z1114 6) 18),Z3505,(R u18 (R u6 Z1114 6) 18),(R u18 (R u6 Z1114 6) 18)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7638 u25 25) u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u105 Z2326 105),(R Z2757 u50 50)⟩⟩,⟨⟨⟨(R u11 (R u9 Z524 9) 11),(R Z3020 u51 51),(R u11 (R u9 Z524 9) 11),(R u11 (R u9 Z524 9) 11)⟩,⟨Z1307,Z3670,Z1307,Z1307⟩,⟨Z1958,(R (R Z7710 u25 25) u89 89),Z1958,Z1958⟩,(R u112 Z2473 112)⟩,⟨⟨Z936,(R Z3152 u121 121),Z936,Z936⟩,⟨(R Z1514 u89 89),Z3825,(R Z1514 u89 89),(R Z1514 u89 89)⟩,(R u112 Z2058 112),(R u113 Z2616 113)⟩,⟨⟨(R Z1064 u17 17),Z3335,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R u96 Z1604 96),(R (R Z7126 u25 25) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u11 Z2209 11),(R u55 (R u49 Z2692 49) 55)⟩,⟨⟨Z1148,Z3521,Z1148,Z1148⟩,⟨Z1818,Z7666,Z1818,Z1818⟩,(R u105 Z2333 105),(R u55 (R Z2810 u51 51) 55)⟩⟩⟩,⟨⟨⟨⟨(R (R Z323 u3 3) u5 5),(R u49 Z2895 49),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1180,Z3613,Z1180,Z1180⟩,⟨Z1871,(R (R (R (R Z7694 u25 25) u34 34) u89 89) u98 98),Z1871,Z1871⟩,(R u112 Z2376 112)⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z3052,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R (R Z1409 u75 75) u89 89),Z3771,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z1990,(R (R Z7725 u25 25) u89 89),Z1990,Z1990⟩,(R u113 Z2506 113)⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z3189,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u96 Z1549 96),Z3855,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2070 112),Z2675⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z3489,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u96 Z1645 96),(R (R Z7585 u25 25) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u105 Z2229 105),(R u113 Z2712 113)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z2970 u50 50),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1199 u119 119),Z3647,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z1918 u97 97),(R (R Z7699 u25 25) u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u112 Z2387 112)⟩,⟨⟨(R u77 (R u74 Z704 74) 77),(R Z3101 u128 128),(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨(R u96 Z1458 96),Z3794,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2007,Z7811,Z2007,Z2007⟩,(R u113 Z2549 113)⟩,⟨⟨(R u18 (R u4 Z992 4) 18),Z3211,(R u18 (R u4 Z992 4) 18),(R u18 (R u4 Z992 4) 18)⟩,⟨(R u32 Z1573 32),(R (R Z7107 u25 25) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z2679⟩,⟨⟨(R u18 Z1100 18),Z3500,(R u18 Z1100 18),(R u18 Z1100 18)⟩,⟨Z1765,(R (R Z7634 u25 25) u89 89),Z1765,Z1765⟩,(R u112 Z2280 112),(R u113 Z2725 113)⟩⟩,⟨⟨⟨(R u74 (R u66 Z500 66) 74),(R Z2997 u121 121),(R u74 (R u66 Z500 66) 74),(R u74 (R u66 Z500 66) 74)⟩,⟨(R u96 Z1236 96),Z3663,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7704 u25 25) u89 89),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u112 Z2432 112)⟩,⟨⟨(R u18 Z894 18),Z3121,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u77 Z1502 77),Z3821,(R u77 Z1502 77),(R u77 Z1502 77)⟩,Z2018,(R u113 Z2604 113)⟩,⟨⟨Z1024,Z3320,Z1024,Z1024⟩,⟨(R u96 Z1601 96),(R (R Z7122 u25 25) u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u105 (R u74 Z2169 74) 105),(R u49 Z2686 49)⟩,⟨⟨(R (R Z1144 u70 70) u82 82),Z3506,(R (R Z1144 u70 70) u82 82),(R (R Z1144 u70 70) u82 82)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z7640 u25 25) u89 89),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R u105 Z2327 105),(R Z2759 u50 50)⟩⟩,⟨⟨⟨(R u11 (R u9 Z528 9) 11),(R Z3021 u51 51),(R u11 (R u9 Z528 9) 11),(R u11 (R u9 Z528 9) 11)⟩,⟨Z1360,Z3756,Z1360,Z1360⟩,⟨(R (R Z1972 u70 70) u98 98),(R (R Z7711 u25 25) u89 89),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,(R u112 Z2477 112)⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z3153 u121 121),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1520 32),Z3829,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2061 112),(R u113 Z2617 113)⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z3385,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u96 Z1606 96),(R (R Z7127 u25 25) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u105 Z2217 105),(R u55 (R u49 Z2693 49) 55)⟩,⟨⟨Z1160,Z3524,Z1160,Z1160⟩,⟨(R u4 Z1828 4),(R (R (R (R Z7688 u25 25) u34 34) u89 89) u98 98),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u105 Z2338 105),(R u55 (R Z2813 u51 51) 55)⟩⟩⟩,⟨⟨⟨⟨(R (R Z326 u3 3) u5 5),(R u49 Z2898 49),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1185,Z3615,Z1185,Z1185⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R (R Z7695 u25 25) u34 34) u89 89) u98 98),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u112 Z2377 112)⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z3054,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u32 Z1414 32),Z3773,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u55 Z1993 55),(R (R Z7730 u25 25) u89 89),(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R u113 Z2507 113)⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z3206 u128 128),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u96 Z1558 96),Z3866,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2071 112),Z2676⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z3495,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u96 Z1649 96),(R (R Z7586 u25 25) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2240 u75 75),(R u113 Z2713 113)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z2989,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1221 32),Z3649,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7700 u25 25) u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u112 Z2390 112)⟩,⟨⟨(R u77 Z764 77),Z3105,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1466,Z3799,Z1466,Z1466⟩,Z2010,(R u113 Z2550 113)⟩,⟨⟨(R u18 Z993 18),(R u55 Z3222 55),(R u18 Z993 18),(R u18 Z993 18)⟩,⟨(R u32 Z1576 32),(R (R (R (R Z7118 u25 25) u34 34) u89 89) u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z2680⟩,⟨⟨(R u18 (R u6 Z1101 6) 18),Z3501,(R u18 (R u6 Z1101 6) 18),(R u18 (R u6 Z1101 6) 18)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7635 u25 25) u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u112 Z2287 112),(R u113 Z2726 113)⟩⟩,⟨⟨⟨(R u74 (R u66 Z503 66) 74),Z3006,(R u74 (R u66 Z503 66) 74),(R u74 (R u66 Z503 66) 74)⟩,⟨(R u96 Z1238 96),Z3665,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u6 Z1934 6),(R (R Z7706 u25 25) u89 89),(R u6 Z1934 6),(R u6 Z1934 6)⟩,(R u112 Z2433 112)⟩,⟨⟨(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50),Z3124,(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50)⟩,⟨(R u77 Z1508 77),Z3823,(R u77 Z1508 77),(R u77 Z1508 77)⟩,Z2021,(R u113 Z2605 113)⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z3326,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R u96 Z1602 96),(R (R Z7123 u25 25) u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u105 (R u74 Z2172 74) 105),(R u49 Z2687 49)⟩,⟨⟨(R (R Z1146 u70 70) u82 82),Z3517,(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z7641 u25 25) u89 89),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,(R u105 (R u77 Z2328 77) 105),(R u55 Z2797 55)⟩⟩,⟨⟨⟨(R (R (R Z616 u68 68) u75 75) u80 80),(R Z3023 u51 51),(R (R (R Z616 u68 68) u75 75) u80 80),(R (R (R Z616 u68 68) u75 75) u80 80)⟩,⟨(R u11 Z1380 11),Z3765,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R (R Z1976 u70 70) u98 98),(R (R Z7720 u25 25) u89 89),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,(R u112 Z2481 112)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z3156 u121 121),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1546 96),Z3842,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2064 112),Z2628⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z3388,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u96 Z1607 96),(R (R (R (R Z7578 u25 25) u34 34) u89 89) u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u105 Z2218 105),(R u55 (R u49 Z2694 49) 55)⟩,⟨⟨(R u55 Z1161 55),Z3525,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨Z1850,(R (R (R (R Z7689 u25 25) u34 34) u89 89) u98 98),Z1850,Z1850⟩,(R u105 (R u77 Z2339 77) 105),(R u55 Z2841 55)⟩⟩⟩,⟨⟨⟨⟨Z346,(R u49 Z2904 49),Z346,Z346⟩,⟨Z1186,Z3644,Z1186,Z1186⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R (R (R Z7696 u25 25) u34 34) u89 89) u98 98),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u112 Z2385 112)⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z3080,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u96 Z1444 96),Z3774,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u55 Z1996 55),(R (R Z7731 u25 25) u89 89),(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R u113 Z2511 113)⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R Z3208 u128 128),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u96 Z1559 96),Z3868,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u105 Z2110 105),Z2677⟩,⟨⟨Z1095,Z3496,Z1095,Z1095⟩,⟨(R u96 Z1652 96),(R (R Z7587 u25 25) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2269 112),(R u113 Z2714 113)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z2993 u121 121),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1229 96),Z3651,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7702 u25 25) u89 89),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u112 Z2429 112)⟩,⟨⟨(R u77 Z765 77),Z3117,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R (R Z1489 u13 13) u25 25),Z3813,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,Z2014,(R u113 Z2553 113)⟩,⟨⟨(R u18 (R u4 Z1005 4) 18),(R (R Z3261 u119 119) u128 128),(R u18 (R u4 Z1005 4) 18),(R u18 (R u4 Z1005 4) 18)⟩,⟨(R u96 Z1599 96),(R (R Z7119 u25 25) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2136,Z2681⟩,⟨⟨(R u18 Z1102 18),Z3503,(R u18 Z1102 18),(R u18 Z1102 18)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7637 u25 25) u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2295,Z2734⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z3018,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1244 96),Z3668,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1953,(R (R Z7707 u25 25) u89 89),Z1953,Z1953⟩,(R u112 Z2434 112)⟩,⟨⟨(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50),Z3139,(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50)⟩,⟨(R u77 Z1512 77),Z3824,(R u77 Z1512 77),(R u77 Z1512 77)⟩,(R u48 Z2050 48),(R u113 Z2615 113)⟩,⟨⟨Z1042,Z3328,Z1042,Z1042⟩,⟨(R u96 Z1603 96),(R (R Z7125 u25 25) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2189,(R u49 Z2688 49)⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z3519,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z7642 u25 25) u89 89),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R u105 Z2332 105),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨⟨(R u77 Z660 77),(R Z3025 u51 51),(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1395,Z3767,Z1395,Z1395⟩,⟨Z1977,(R (R Z7721 u25 25) u89 89),Z1977,Z1977⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128)⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z3157 u121 121),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1547 96),Z3852,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2065 112),Z2646⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z3390,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R Z7579 u25 25) u89 89),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,(R u105 Z2226 105),(R u49 Z2698 49)⟩,⟨⟨(R u55 Z1164 55),Z3591,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z1852,(R (R (R (R Z7691 u25 25) u34 34) u89 89) u98 98),Z1852,Z1852⟩,(R u105 (R u77 Z2340 77) 105),(R Z2866 u64 64)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9806 ok9806)
