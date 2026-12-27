import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s23250 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 765700456734605324) (lf 1171593) (lf 1171593)) (node (lf 11879702671) (lf 909805195021041678) (lf 11879702671) (lf 11879702671)) (lf 14027399313) (lf 1056895)) (node (node (lf 7674638256168252850316) (lf 1157532867514368038) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 855785096552530070) (lf 7453223278585886048278) (lf 855785096552530070) (lf 855785096552530070)) (lf 14564384921) (lf 3449251)) (node (node (lf 119859250970779) (lf 6567680476157833232392) (lf 119859250970779) (lf 119859250970779)) (node (lf 8389107741) (lf 6567806592340562624548) (lf 8389107741) (lf 8389107741)) (lf 8523604047) (lf 7822320290746845429784)) (node (node (lf 100617059377319) (lf 7748371178268217606156) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 909820591136653354) (lf 1646665) (lf 1646665)) (lf 68177774944308) (lf 7896044219945569435678))) (node (node (node (lf 10268844169) (lf 882794047180668942) (lf 10268844169) (lf 10268844169)) (node (lf 11879702697) (lf 7748308132271480815636) (lf 11879702697) (lf 11879702697)) (lf 64327135043605) (lf 3408153)) (node (node (lf 116560313417877) (lf 1098971778372239402) (lf 116560313417877) (lf 116560313417877)) (node (lf 12416622745) (lf 7453286328980669349910) (lf 12416622745) (lf 12416622745)) (lf 67626072629275) (lf 7526956208386795044880)) (node (node (lf 8117288054694580748428) (lf 738665110377365512) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4228309023) (lf 1125990074983956516) (lf 4228309023) (lf 4228309023)) (lf 106390194915959185433296928) (lf 9371657643955939688476)) (node (node (lf 11342749833) (lf 882782497476739084) (lf 11342749833) (lf 11342749833)) (node (lf 14631403723) (lf 1098976173398474802) (lf 14631403723) (lf 14631403723)) (lf 8523800663) (lf 7822320299542938452008))) (node (node (node (lf 94568470151309) (lf 1098966829697499156) (lf 94568470151309) (lf 94568470151309)) (node (lf 31339638579237) (lf 7453250299084138692628) (lf 31339638579237) (lf 31339638579237)) (lf 134704470204565) (lf 3424565)) (node (node (lf 31337759301653) (lf 107762945015876) (lf 31337759301653) (lf 31337759301653)) (node (lf 32439015923739) (lf 1125982378402955286) (lf 32439015923739) (lf 32439015923739)) (lf 9224371956933029675210) (lf 7895918111459421437968)) (node (node (lf 105014032031887) (lf 7748434226463977652232) (lf 105014032031887) (lf 105014032031887)) (node (lf 499761) (lf 7748434242956652068902) (lf 499761) (lf 499761)) (lf 581671) (lf 7527109337371195686940)) (node (node (lf 26941055131661) (lf 7231790287708884205582) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 1126007667170000964) (lf 121509793849485) (lf 121509793849485)) (lf 68177976049722) (lf 981886980865081402))) (node (node (node (lf 13892722831) (lf 1157540563290570778) (lf 13892722831) (lf 13892722831)) (node (lf 134702322458773) (lf 1125981278890934292) (lf 134702322458773) (lf 134702322458773)) (lf 122060287959250) (lf 3375457)) (node (node (lf 7969822190145161560200) (lf 137447611514950) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138001260109979) (lf 882790194058133530) (lf 138001260109979) (lf 138001260109979)) (lf 14832853205) (lf 6862891440528599253016)) (node (node (lf 28590255439909) (lf 1098953083788886024) (lf 28590255439909) (lf 28590255439909)) (node (lf 2105521) (lf 7748434245155675324458) (lf 2105521) (lf 2105521)) (lf 2080942) (lf 9371927859933582409756)) (node (node (lf 97318390243469) (lf 765690006676520974) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300559) (lf 1126034055449444422) (lf 114912858300559) (lf 114912858300559)) (lf 14020102025499227422780) (lf 765686712101060616)))) (node (node (node (node (lf 1368207) (lf 909815644810723340) (lf 1368207) (lf 1368207)) (node (lf 11745452175) (lf 1125977980356050958) (lf 11745452175) (lf 11745452175)) (lf 5772050515) (lf 2105599)) (node (node (lf 29139004497941) (lf 141298384814118) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655833) (lf 747680006213517334) (lf 3825655833) (lf 3825655833)) (lf 16711885001) (lf 3391869)) (node (node (lf 33537051025421) (lf 9224011622776840503304) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091067) (lf 7748398213060121411620) (lf 16980091067) (lf 16980091067)) (lf 14967070927) (lf 8043744270026546003992)) (node (node (lf 31338833158153) (lf 7231889365801174908940) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564270277) (lf 9224317886243199926314) (lf 14564270277) (lf 14564270277)) (lf 16712114357) (lf 9297996769550045495326))) (node (node (node (lf 900812294652559497) (lf 1098966829294845966) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879653521) (lf 693635711173345300) (lf 11879653521) (lf 11879653521)) (lf 119311307530389) (lf 3522841)) (node (node (lf 47830836387863) (lf 882803394304573490) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622809) (lf 882787995034877974) (lf 16711622809) (lf 16711622809)) (lf 138003542139083) (lf 8043465042451602014224)) (node (node (lf 1302559) (lf 9224110701968642834440) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 945846089620799524) (lf 8523341855) (lf 8523341855)) (lf 1826977) (lf 7527046286976412385308)) (node (node (lf 32438747504683) (lf 909804095509413900) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132458688581) (lf 9002920932959310135346) (lf 51132458688581) (lf 51132458688581)) (lf 113643749955258445950812216) (lf 8043618180232095678508))) (node (node (node (lf 918828892453732493) (lf 88520752939030) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 64324987412501) (lf 7231925398996240449556) (lf 64324987412501) (lf 64324987412501)) (lf 9003002017000365523092) (lf 3408193)) (node (node (lf 84628054252200188107210760) (lf 111061479538758) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916399648939) (lf 7748371185964799000602) (lf 103916399648939) (lf 103916399648939)) (lf 9224362949183415074970) (lf 6862963493724590800912)) (node (node (lf 8191210140627843072142) (lf 882780298453483528) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564857) (lf 909818389160575014) (lf 1564857) (lf 1564857)) (lf 2031784) (lf 9150422815860589019164)) (node (node (lf 26941055082509) (lf 9002677718788222386190) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432077) (lf 945863681806843972) (lf 14027432077) (lf 14027432077)) (lf 16980598971) (lf 88520082333708))) (node (node (node (lf 113811198828687) (lf 747687708901818404) (lf 113811198828687) (lf 113811198828687)) (node (lf 1499191) (lf 945837293527777300) (lf 1499191) (lf 1499191)) (lf 122060287959190) (lf 3490145)) (node (node (lf 50031738724379) (lf 1126010968322555978) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029082) (lf 909811792090808346) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14832804045) (lf 6641539518842936737816)) (node (node (lf 99517413531813) (lf 639588117598289932) (lf 99517413531813) (lf 99517413531813)) (node (lf 5100863557) (lf 7453367404769078444074) (lf 5100863557) (lf 5100863557)) (lf 1657395039200477232) (lf 7600833264370896437278)) (node (node (lf 12684992677) (lf 7231925395697705566222) (lf 12684992677) (lf 12684992677)) (node (lf 14966972559) (lf 1098989367672602698) (lf 14966972559) (lf 14966972559)) (lf 16980598973) (lf 909815644542287880)))) (node (node (node (node (lf 22541666230281) (lf 88520082243596) (lf 22541666230281) (lf 22541666230281)) (node (lf 7010555477762724118670) (lf 9224281842053018107918) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1744981) (lf 3482023)) (node (node (lf 28589181566997) (lf 801734202965245994) (lf 28589181566997) (lf 28589181566997)) (node (lf 8120639541) (lf 765694404723032086) (lf 8120639541) (lf 8120639541)) (lf 1794139) (lf 3506557)) (node (node (lf 85837127663781805736230924) (lf 6272568599774962565128) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12684992669) (lf 801730901544681508) (lf 12684992669) (lf 12684992669)) (lf 17114587351) (lf 7526983236581629083676)) (node (node (lf 11342766245) (lf 765688910386118668) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 882803388197666866) (lf 1663051) (lf 1663051)) (lf 139104933028053) (lf 8043699237328807100446))) (node (node (node (lf 42334217707533) (lf 738678859507204116) (lf 42334217707533) (lf 42334217707533)) (node (lf 3892740147) (lf 7748371182666264117268) (lf 3892740147) (lf 3892740147)) (lf 117112149942421) (lf 3490077)) (node (node (lf 47281013456919) (lf 909824992068845618) (lf 47281013456919) (lf 47281013456919)) (node (lf 67624059232307) (lf 9224254824853300346902) (lf 67624059232307) (lf 67624059232307)) (lf 122610245066907) (lf 7600761199080276983824)) (node (node (lf 34636696870927) (lf 765686708141637640) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325179) (lf 1125990074984349732) (lf 17114325179) (lf 17114325179)) (lf 1777873) (lf 7527055294175667142684)) (node (node (lf 3892690987) (lf 1125976880844423180) (lf 3892690987) (lf 3892690987)) (node (lf 12249052440094493458444) (lf 9224317890641246437426) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16712114361) (lf 8043618184630142189620))) (node (node (node (lf 43433863553039) (lf 738678859909857306) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716973740181) (lf 801722105451659284) (lf 101716973740181) (lf 101716973740181)) (lf 48934106587159) (lf 3522881)) (node (node (lf 119307280507029) (lf 134151224066118) (lf 119307280507029) (lf 119307280507029)) (node (lf 138001394393243) (lf 7748380193164053757978) (lf 138001394393243) (lf 138001394393243)) (lf 8389369947) (lf 7527055287578597376016)) (node (node (lf 270361) (lf 945830694041993224) (lf 270361) (lf 270361)) (node (lf 1548473) (lf 1125991174495584294) (lf 1548473) (lf 1548473)) (lf 16980222125) (lf 7600977378459460927516)) (node (node (lf 97318390292621) (lf 693632412638461966) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832738445) (lf 945866977925742662) (lf 14832738445) (lf 14832738445)) (lf 140204578660539) (lf 137449759055994))) (node (node (node (lf 82209907429036952849072140) (lf 90170758578212) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424633258023) (lf 6051225692985136201750) (lf 65424633258023) (lf 65424633258023)) (lf 5973401625) (lf 3424615)) (node (node (lf 49481915793435) (lf 115459526410322) (lf 49481915793435) (lf 49481915793435)) (node (lf 4094124085) (lf 1125984577425817626) (lf 4094124085) (lf 4094124085)) (lf 14832738461) (lf 8043492068447412797464)) (node (node (lf 12080971941) (lf 666609715362562060) (lf 12080971941) (lf 12080971941)) (node (lf 116561924391109) (lf 9224254835848416624682) (lf 116561924391109) (lf 116561924391109)) (lf 2007219) (lf 6715425577628246376478)) (node (node (lf 1433647) (lf 9002812826777043746830) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 9224471030620763357266) (lf 5436448841) (lf 5436448841)) (lf 2089087) (lf 88519813808136)))) (node (node (node (node (lf 21991843299337) (lf 738678859104550926) (lf 21991843299337) (lf 21991843299337)) (node (lf 3288702993) (lf 1098956382323769358) (lf 3288702993) (lf 3288702993)) (lf 51132995624981) (lf 3457297)) (node (node (lf 117110136316053) (lf 93467145977898) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639145) (lf 765694407944257558) (lf 12416639145) (lf 12416639145)) (lf 67626341195803) (lf 3473791)) (node (node (lf 103914386186381) (lf 9002686722688942260232) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228341815) (lf 909817289648947236) (lf 4228341815) (lf 4228341815)) (lf 778333) (lf 8043492070646436053020)) (node (node (lf 97318121808009) (lf 7748434228663000907788) (lf 97318121808009) (lf 97318121808009)) (node (lf 6040420427) (lf 882803391418892338) (lf 6040420427) (lf 6040420427)) (lf 1135043461982617780) (lf 9150566932148176764958))) (node (node (node (lf 41784394776589) (lf 882794047583322132) (lf 41784394776589) (lf 41784394776589)) (node (lf 12550840499) (lf 7748380189865518874644) (lf 12550840499) (lf 12550840499)) (lf 134704738771093) (lf 3391789)) (node (node (lf 12282224791) (lf 141300398080068) (lf 12282224791) (lf 12282224791)) (node (lf 34638576115755) (lf 82471291502614) (lf 34638576115755) (lf 34638576115755)) (lf 138003407855819) (lf 6346391609265000529936)) (node (node (lf 86441664369572614550765582) (lf 9224137723566407106568) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819226783) (lf 765703204037279782) (lf 12819226783) (lf 12819226783)) (lf 1712289) (lf 8043591149838238384156)) (node (node (lf 12483657899) (lf 945832895481266188) (lf 12483657899) (lf 12483657899)) (node (lf 121509793849541) (lf 909834881834991684) (lf 121509793849541) (lf 121509793849541)) (lf 69827377979451) (lf 8043681238323460374586))) (node (node (node (lf 42884040622095) (lf 882794047985975322) (lf 42884040622095) (lf 42884040622095)) (node (lf 134702322573461) (lf 882786898744475668) (lf 134702322573461) (lf 134702322573461)) (lf 65426781003799) (lf 3424597)) (node (node (lf 6789122479188201341064) (lf 8658010182) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001528610987) (lf 765696606967513114) (lf 138001528610987) (lf 138001528610987)) (lf 6241820701) (lf 7600977371862391160848)) (node (node (lf 1319065) (lf 9002920909869565952008) (lf 1319065) (lf 1319065)) (node (lf 1515697) (lf 1125991174495977510) (lf 1515697) (lf 1515697)) (lf 16913105068) (lf 8043744272225569259548)) (node (node (lf 11611234469) (lf 738668412133474318) (lf 11611234469) (lf 11611234469)) (node (lf 44535523106831) (lf 1098993765584617542) (lf 44535523106831) (lf 44535523106831)) (lf 68727732084797) (lf 738678858701897736))) (node (node (node (lf 114908697059469) (lf 765703206922960934) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107957911) (lf 6125057705276382412822) (lf 101717107957911) (lf 101717107957911)) (lf 8120901657) (lf 3482023)) (node (node (lf 102265185861787) (lf 630578719320277000) (lf 102265185861787) (lf 102265185861787)) (node (lf 4094074925) (lf 1125984577426210842) (lf 4094074925) (lf 4094074925)) (lf 6376087583) (lf 6715425574329711493144)) (node (node (lf 3154452519) (lf 675616917838544908) (lf 3154452519) (lf 3154452519)) (node (lf 47834058006599) (lf 93466407780394) (lf 47834058006599) (lf 47834058006599)) (lf 137455329755314) (lf 6863008537417445982238)) (node (node (lf 11142112670088899641358) (lf 7748515294555805351950) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 14027448521) (lf 17114816735) (lf 725162012774154252))))) (node (node (node (node (node (lf 1237129) (lf 801729253753634828) (lf 1237129) (lf 1237129)) (node (lf 96218744414351) (lf 945833992576876558) (lf 96218744414351) (lf 96218744414351)) (lf 1728595) (lf 1056893)) (node (node (lf 7674638256168252850312) (lf 91264163037217) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 855785096552431766) (lf 7748371183765775745046) (lf 855785096552431766) (lf 855785096552431766)) (lf 14564368585) (lf 3506553)) (node (node (lf 1286173) (lf 7748272096877392019464) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 7231889378995314442276) (lf 12685107381) (lf 12685107381)) (lf 6375989279) (lf 7896125281440327368728)) (node (node (lf 100067236446375) (lf 747674508655378444) (lf 100067236446375) (lf 100067236446375)) (node (lf 40136939708425) (lf 9224281857446180896810) (lf 40136939708425) (lf 40136939708425)) (lf 65978550091828) (lf 8043618172535514284062))) (node (node (node (lf 11342585993) (lf 88520216068110) (lf 11342585993) (lf 11342585993)) (node (lf 11879702673) (lf 9002686729286012026900) (lf 11879702673) (lf 11879702673)) (lf 102762974726248130400632852) (lf 3424537)) (node (node (lf 954862087519273109) (lf 93466407551009) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16711622837) (lf 7748434234160559046678) (lf 16711622837) (lf 16711622837)) (lf 104576584825608357357895706) (lf 7600743184681767469072)) (node (node (lf 8117414157133615939732) (lf 7453223270889304653832) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8523341879) (lf 7748542328248197529636) (lf 8523341879) (lf 8523341879)) (lf 1827037) (lf 8043537106642709839900)) (node (node (lf 12416524425) (lf 9002893890470824935436) (lf 12416524425) (lf 12416524425)) (node (lf 14631420107) (lf 97864454291506) (lf 14631420107) (lf 14631420107)) (lf 69826975031351) (lf 7527055302971760164908))) (node (node (node (lf 112160656195725) (lf 88520619114516) (lf 112160656195725) (lf 112160656195725)) (node (lf 33538661834789) (lf 7748398204264028389396) (lf 33538661834789) (lf 33538661834789)) (lf 9003002018649834406084) (lf 3359031)) (node (node (lf 48929945346069) (lf 1126007669787672644) (lf 48929945346069) (lf 48929945346069)) (node (lf 67623924949035) (lf 6272631660065350516762) (lf 67623924949035) (lf 67623924949035)) (lf 8191345281055680184474) (lf 8043492064049366286352)) (node (node (lf 122606218076303) (lf 9002812823478508863496) (lf 122606218076303) (lf 122606218076303)) (node (lf 1056825) (lf 801732001056309286) (lf 1056825) (lf 1056825)) (lf 196820500791334) (lf 7822257242551085383708)) (node (node (lf 33538124898341) (lf 666610814874189838) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980237) (lf 9002920942854914785348) (lf 13758980237) (lf 13758980237)) (lf 69277487677498) (lf 9150566947541339553850))) (node (node (node (lf 96217938927759) (lf 1098966830100152346) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424759972) (lf 9002920916466635718676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 999917878962176150) (lf 3408225)) (node (node (lf 1269787) (lf 945866983227408458) (lf 1269787) (lf 1269787)) (node (lf 138001260044443) (lf 9002893898167406329882) (lf 138001260044443) (lf 138001260044443)) (lf 14832853197) (lf 7526974227183351070744)) (node (node (lf 2953117733) (lf 9224470989938833129480) (lf 2953117733) (lf 2953117733)) (node (lf 9445588753034933305504) (lf 801734200079564842) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1687726) (lf 6862945487022662680606)) (node (node (lf 11879686309) (lf 7748398200965493506062) (lf 11879686309) (lf 11879686309)) (node (lf 14966972619) (lf 137447141720134) (lf 14966972619) (lf 14966972619)) (lf 14020102025498824769596) (lf 801729253485199368)))) (node (node (node (node (lf 1368215) (lf 945844441829752844) (lf 1368215) (lf 1368215)) (node (lf 12819226791) (lf 7748542316153569624078) (lf 12819226791) (lf 12819226791)) (lf 6040485971) (lf 2105597)) (node (node (lf 46731190542357) (lf 909818394999078950) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639543) (lf 7748380190965030502422) (lf 8120639543) (lf 8120639543)) (lf 14564270233) (lf 3416479)) (node (node (lf 51129237069837) (lf 5534689829625983565832) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685058221) (lf 765702104525652004) (lf 12685058221) (lf 12685058221)) (lf 17114587355) (lf 6346391615862070296604)) (node (node (lf 10920724719606218145800) (lf 765688907164893196) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 119310502109321) (lf 1098971775486558250) (lf 119310502109321) (lf 119310502109321)) (lf 16980549845) (lf 9371783745845017919518))) (node (node (node (lf 1155085) (lf 88520216461326) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 693635714394570772) (lf 1466419) (lf 1466419)) (lf 121510330785989) (lf 3391773)) (node (node (lf 47832447000599) (lf 97861232902177) (lf 47832447000599) (lf 47832447000599)) (node (lf 1531963) (lf 7748515298953851863062) (lf 1531963) (lf 1531963)) (lf 121510733373595) (lf 5829873768000938803216)) (node (node (lf 17044242358287) (lf 747672309632122888) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325111) (lf 9224317882944665042980) (lf 12819325111) (lf 12819325111)) (lf 1810649) (lf 7600833263271384809500)) (node (node (lf 31888924573739) (lf 945832893065248780) (lf 31888924573739) (lf 31888924573739)) (node (lf 42336231399437) (lf 909824989183164466) (lf 42336231399437) (lf 42336231399437)) (lf 13872528070710259286072) (lf 7600977387255553949740))) (node (node (node (lf 1171471) (lf 909809593067249686) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 801722102230433812) (lf 64324987297813) (lf 64324987297813)) (lf 9003002018649834291348) (lf 3440961)) (node (node (lf 84628054252200188107194376) (lf 111059332055110) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 103916399648923) (lf 738675009203240986) (lf 103916399648923) (lf 103916399648923)) (lf 9224371956382669815962) (lf 7600833256674315042832)) (node (node (lf 1318945) (lf 9002893888271801679880) (lf 1318945) (lf 1318945)) (node (lf 1564849) (lf 945847186716409894) (lf 1564849) (lf 1564849)) (lf 1638568) (lf 9297996768450533867548)) (node (node (lf 33538124849165) (lf 666610818095415310) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832738501) (lf 1098986069137719364) (lf 14832738501) (lf 14832738501)) (lf 139105067032763) (lf 10805583942))) (node (node (node (lf 927837191354318991) (lf 765702107411333156) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 31339772796967) (lf 1098959680858652692) (lf 31339772796967) (lf 31339772796967)) (lf 122060220809366) (lf 3514795)) (node (node (lf 50031738740763) (lf 1098993765584617505) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150619963546) (lf 945840589646643226) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16980353237) (lf 6862900447727854010392)) (node (node (lf 98967590600869) (lf 7748272099076415275020) (lf 98967590600869) (lf 98967590600869)) (node (lf 5637734469) (lf 7748515309948968140842) (lf 5637734469) (lf 5637734469)) (lf 1657395039200477232) (lf 8043555122140730982430)) (node (node (lf 11611185293) (lf 801718803695550478) (lf 11611185293) (lf 11611185293)) (node (lf 999913480378728590) (lf 9224471026222716846154) (lf 999913480378728590) (lf 999913480378728590)) (lf 16980549853) (lf 909801900177178632)))) (node (node (node (node (lf 40133852274697) (lf 1125988426924900364) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719405) (lf 9002956941965119864846) (lf 3288719405) (lf 3288719405)) (lf 48933972369477) (lf 3514795)) (node (node (lf 46181367611413) (lf 882798996258062378) (lf 46181367611413) (lf 46181367611413)) (node (lf 3825541145) (lf 7453250300183650320406) (lf 3825541145) (lf 3825541145)) (lf 51133398278171) (lf 3539325)) (node (node (lf 86322065875085) (lf 7231799291609604079624) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091053) (lf 882795691616272420) (lf 16980091053) (lf 16980091053)) (lf 17114587343) (lf 7600770212876601507868)) (node (node (lf 11879653543) (lf 9224137725765430362124) (lf 11879653543) (lf 11879653543)) (node (lf 50033081294923) (lf 7453367409167124955186) (lf 50033081294923) (lf 50033081294923)) (lf 139104933028021) (lf 8043708244528061857822))) (node (node (node (lf 42334217805837) (lf 765700457271476244) (lf 42334217805837) (lf 42334217805837)) (node (lf 3892756531) (lf 9224110708565712601108) (lf 3892756531) (lf 3892756531)) (lf 134704470319253) (lf 3359007)) (node (node (lf 47282624069655) (lf 945853789087875122) (lf 47282624069655) (lf 47282624069655)) (node (lf 33539064422427) (lf 909809593067552790) (lf 33539064422427) (lf 33539064422427)) (lf 138003676356811) (lf 7822122127965194256400)) (node (node (lf 52228882915343) (lf 7748398197666958622728) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819292335) (lf 6567806593440074252326) (lf 12819292335) (lf 12819292335)) (lf 2105561) (lf 7600842270470639566876)) (node (node (lf 102816082665643) (lf 9002920912068589207564) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082885) (lf 1098976173533069362) (lf 114912724082885) (lf 114912724082885)) (lf 1153058410180837560) (lf 8043744285419708792884))) (node (node (node (lf 43433863667727) (lf 747686059164614682) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915996995749) (lf 9224173758960495902740) (lf 103915996995749) (lf 103915996995749)) (lf 52232641470487) (lf 3547567)) (node (node (lf 101715094446217) (lf 134149076582470) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911276715) (lf 747682208457998362) (lf 105015911276715) (lf 105015911276715)) (lf 6241869853) (lf 810727105280507920)) (node (node (lf 270353) (lf 1098953083654291464) (lf 270353) (lf 270353)) (node (lf 1548465) (lf 909818392113397798) (lf 1548465) (lf 1548465)) (lf 2064588) (lf 8043699236229295472668)) (node (node (lf 11879686315) (lf 7748326143371455447054) (lf 11879686315) (lf 11879686315)) (node (lf 8117504253868195217548) (lf 1098989367538040902) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16846119099) (lf 725157614459142152))) (node (node (node (lf 82209907429036952849072136) (lf 909817295487451172) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633258007) (lf 6125012669280108625942) (lf 65424633258007) (lf 65424633258007)) (lf 5973385289) (lf 3457383)) (node (node (lf 49481915809819) (lf 1126015366369067090) (lf 49481915809819) (lf 49481915809819)) (node (lf 4094124077) (lf 909811795043631130) (lf 4094124077) (lf 4094124077)) (lf 16980353181) (lf 7822176175558769311768)) (node (node (lf 12081004709) (lf 666609718583787532) (lf 12081004709) (lf 12081004709)) (node (lf 13691846853) (lf 909820588183830570) (lf 13691846853) (lf 13691846853)) (lf 2056403) (lf 6862999530218191224862)) (node (node (lf 26941189349391) (lf 801718806916775950) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436416017) (lf 1126015363751788626) (lf 5436416017) (lf 5436416017)) (lf 115457138711704186634616894) (lf 1125988426656464904)))) (node (node (node (node (lf 39584029343753) (lf 747686058359308302) (lf 39584029343753) (lf 39584029343753)) (node (lf 3288670225) (lf 9224470993237368012814) (lf 3288670225) (lf 3288670225)) (lf 64327135158341) (lf 3490065)) (node (node (lf 98966516727957) (lf 141298653249578) (lf 98966516727957) (lf 98966516727957)) (node (lf 12416639129) (lf 9224137731262988501014) (lf 12416639129) (lf 12416639129)) (lf 67626072694859) (lf 3539327)) (node (node (lf 121506572230797) (lf 693629114103578632) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341807) (lf 945846087204782116) (lf 4228341807) (lf 4228341807)) (lf 778321) (lf 711654510547943452)) (node (node (lf 11879653541) (lf 9002812825677532119052) (lf 11879653541) (lf 11879653541)) (node (lf 6040436811) (lf 9224254840246463135794) (lf 6040436811) (lf 6040436811)) (lf 8523817079) (lf 9298140884738121613342))) (node (node (node (lf 41784394874893) (lf 88520618721300) (lf 41784394874893) (lf 41784394874893)) (node (lf 12550856883) (lf 747678909923115028) (lf 12550856883) (lf 12550856883)) (lf 134705007206597) (lf 3457327)) (node (node (lf 963870386419859607) (lf 909834887673495620) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 67624193450035) (lf 1125982378402562070) (lf 67624193450035) (lf 67624193450035)) (lf 120410684874907) (lf 6862900443329807499280)) (node (node (lf 87421577519247) (lf 7231925392399170682888) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 9224137740059081523238) (lf 17114325167) (lf 17114325167)) (lf 9445732885817342951584) (lf 6863008536317934354460)) (node (node (lf 12483674283) (lf 1098955282812141580) (lf 12483674283) (lf 12483674283)) (node (lf 13758980293) (lf 945863679390826564) (lf 13758980293) (lf 13758980293)) (lf 69827243499579) (lf 8043699252721969889338))) (node (node (node (lf 42884040736783) (lf 88521021374490) (lf 42884040736783) (lf 42884040736783)) (node (lf 101716973625493) (lf 945837291111759892) (lf 101716973625493) (lf 101716973625493)) (lf 65426780905495) (lf 3539285)) (node (node (lf 7969714099905612644488) (lf 17247944774) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138001528610971) (lf 7231925402294775332890) (lf 138001528610971) (lf 138001528610971)) (lf 8389369933) (lf 7896125277042280857616)) (node (node (lf 1319057) (lf 909801899438981128) (lf 1319057) (lf 1319057)) (node (lf 1515681) (lf 7231925411090868355114) (lf 1515681) (lf 1515681)) (lf 16913105068) (lf 981870488190664732)) (node (node (lf 103915460059277) (lf 747675608167006222) (lf 103915460059277) (lf 103915460059277)) (node (lf 43435743043599) (lf 115456640434246) (lf 43435743043599) (lf 43435743043599)) (lf 14020102025499227619420) (lf 747672307484598280))) (node (node (node (lf 97316510998665) (lf 1157518573862993958) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015642841255) (lf 6272631657866327261206) (lf 105015642841255) (lf 105015642841255)) (lf 14564384981) (lf 3506545)) (node (node (lf 119857371906203) (lf 9002641686692668473352) (lf 119857371906203) (lf 119857371906203)) (node (lf 4094074909) (lf 747687702794911780) (lf 4094074909) (lf 4094074909)) (lf 6376054863) (lf 7822230218754297856024)) (node (node (lf 3691323431) (lf 693631313126834188) (lf 3691323431) (lf 3691323431)) (node (lf 5839069255) (lf 1125993373518839850) (lf 5839069255) (lf 5839069255)) (lf 2007157) (lf 8043600158137004769310)) (node (node (lf 97318524510375) (lf 9002893891570336563214) (lf 97318524510375) (lf 97318524510375)) (lf 14027448465) (lf 17114816703) (lf 725164211797442572))))) (node (node (node (node (node (lf 1368201) (lf 882794047046451212) (lf 1368201) (lf 1368201)) (node (lf 11745452199) (lf 1098956382189174798) (lf 11745452199) (lf 11745452199)) (lf 50033618231379) (lf 1056889)) (node (node (lf 7674638256168252833928) (lf 91270270205990) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825655861) (lf 738672810179985430) (lf 3825655861) (lf 3825655861)) (lf 16711885013) (lf 3539321)) (node (node (lf 15944730714125) (lf 9002650693891923230728) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 765702101304426532) (lf 12685107373) (lf 12685107373)) (lf 8523603999) (lf 8043699234030272217112)) (node (node (lf 1384489) (lf 7748380185467472363532) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 9002956957358282653738) (lf 14027399365) (lf 14027399365)) (lf 68177573347380) (lf 837756399626174494))) (node (node (node (lf 13490069641) (lf 909815644944941070) (lf 13490069641) (lf 13490069641)) (node (lf 11879686313) (lf 675621315885056020) (lf 11879686313) (lf 11879686313)) (lf 102762974726248130400518164) (lf 3473689)) (node (node (lf 1237015) (lf 93469293854762) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 9002812831175090257942) (lf 12416524441) (lf 12416524441)) (lf 121510733439179) (lf 7822104113566684741648)) (node (node (lf 8117414157133615939724) (lf 7748371176069194350600) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228243487) (lf 909817292601770020) (lf 4228243487) (lf 4228243487)) (lf 1827033) (lf 6641602571436743295004)) (node (node (lf 6789194545579406164104) (lf 882782500697964556) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679437) (lf 1125997771565350962) (lf 1679437) (lf 1679437)) (lf 7986667575) (lf 7822230229749414133804))) (node (node (node (lf 112161729937549) (lf 1125988427461771284) (lf 112161729937549) (lf 112161729937549)) (node (lf 29140480991253) (lf 9002776801278559600660) (lf 29140480991253) (lf 29140480991253)) (lf 9003002018649834406036) (lf 3522871)) (node (node (lf 84626873552489231146975240) (lf 1126007667640188996) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67623924949019) (lf 738675005982015514) (lf 67623924949019) (lf 67623924949019)) (lf 9224371956933029675162) (lf 7822176171160722800656)) (node (node (lf 122608365592731) (lf 801715508381892616) (lf 122608365592731) (lf 122608365592731)) (node (lf 96718788214909369626001440) (lf 882796791127900198) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16711753897) (lf 8043618171436002656284)) (node (node (lf 24741897609229) (lf 7453151216593801478158) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432133) (lf 909834884787814468) (lf 14027432133) (lf 14027432133)) (lf 17114833147) (lf 9298140900131284402234))) (node (node (node (lf 11745353871) (lf 88521021767706) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424759956) (lf 909808496508747796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 999917878962176150) (lf 3440993)) (node (node (lf 32437673631771) (lf 1098989370558283850) (lf 32437673631771) (lf 32437673631771)) (node (lf 7010609527555859234970) (lf 882790197279359002) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16980353243) (lf 7895909108658213191704)) (node (node (lf 3489988645) (lf 1125974681821560840) (lf 3489988645) (lf 3489988645)) (node (lf 1613893) (lf 9224173771055123808298) (lf 1613893) (lf 1613893)) (lf 17047339182) (lf 6862963501421172195358)) (node (node (lf 11879686285) (lf 9002776797980024717326) (lf 11879686285) (lf 11879686285)) (node (lf 122609439694991) (lf 9002956974950468698186) (lf 122609439694991) (lf 122609439694991)) (lf 16980599029) (lf 88519813414920)))) (node (node (node (node (lf 91269532598408) (lf 1157540562351046668) (lf 91269532598408) (lf 91269532598408)) (node (lf 11745419407) (lf 9002920913168100835342) (lf 11745419407) (lf 11745419407)) (lf 6040502355) (lf 2105593)) (node (node (lf 46732801155093) (lf 91270270599206) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639465) (lf 747680009434742806) (lf 3825639465) (lf 3825639465)) (lf 16711884953) (lf 3441021)) (node (node (lf 85837127663781805736280084) (lf 6567707497755597504520) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685058205) (lf 9224137738959569895460) (lf 12685058205) (lf 12685058205)) (lf 14967070879) (lf 6641539521041959993372)) (node (node (lf 97318121824421) (lf 7748398199865981878284) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490495625) (lf 9224471008630530801706) (lf 13490495625) (lf 13490495625)) (lf 16980549813) (lf 7600977379558972555294))) (node (node (node (lf 24740957921293) (lf 1125988427059118094) (lf 24740957921293) (lf 24740957921293)) (node (lf 32439284441139) (lf 6125057704176870785044) (lf 32439284441139) (lf 32439284441139)) (lf 121510330785941) (lf 3440925)) (node (node (lf 47832447049751) (lf 97867339972658) (lf 47832447049751) (lf 47832447049751)) (node (lf 33539064487979) (lf 9002893895968383074326) (lf 33539064487979) (lf 33539064487979)) (lf 138003542139035) (lf 6420169578360718196752)) (node (node (lf 34636696870935) (lf 747672312853348360) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819325103) (lf 1098968476951674916) (lf 12819325103) (lf 12819325103)) (lf 1810641) (lf 7822194192156302082076)) (node (node (lf 3087368235) (lf 1098955282677547020) (lf 3087368235) (lf 3087368235)) (node (lf 44535388872717) (lf 9002956961756329164850) (lf 44535388872717) (lf 44535388872717)) (lf 13872528070710125068344) (lf 7896026217641687826484))) (node (node (node (lf 25840603766799) (lf 945844442500841494) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337364) (lf 7748434233061047418900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1761367) (lf 3473729)) (node (node (lf 84122774184073) (lf 115459526115398) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916399583387) (lf 9224110711864247484442) (lf 103916399583387) (lf 103916399583387)) (lf 6241869909) (lf 7895981161854204739600)) (node (node (lf 270367) (lf 882780301674709000) (lf 270367) (lf 270367)) (node (lf 1564833) (lf 1098969576328708134) (lf 1564833) (lf 1564833)) (lf 16644636840) (lf 9371783744745506291740)) (node (node (lf 11068316686594672508940) (lf 675618014128947214) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 121509793800333) (lf 9224471022924181962820) (lf 121509793800333) (lf 121509793800333)) (lf 17114816731) (lf 111061479989322))) (node (node (node (lf 9346855575561) (lf 801730904430362660) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796951) (lf 9224470996535902896148) (lf 31339772796951) (lf 31339772796951)) (lf 5973401685) (lf 3539297)) (node (node (lf 31887850700827) (lf 1098993768604794962) (lf 31887850700827) (lf 31887850700827)) (node (lf 9224218816401005428890) (lf 1098962979258941466) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 14832803997) (lf 7600770210677578252312)) (node (node (lf 98967590600869) (lf 9002650696090946486284) (lf 98967590600869) (lf 98967590600869)) (node (lf 5637767237) (lf 9002893906963499352106) (lf 5637767237) (lf 5637767237)) (lf 2056437) (lf 7527055295275178770462)) (node (node (lf 12684992653) (lf 7453286324582622838798) (lf 12684992653) (lf 12684992653)) (node (lf 5436465229) (lf 1126010965705277514) (lf 5436465229) (lf 5436465229)) (lf 16980549821) (lf 945844441561317384)))) (node (node (node (node (lf 40134926016521) (lf 725160913396727822) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719401) (lf 945833994992893966) (lf 3288719401) (lf 3288719401)) (lf 48933972369429) (lf 3547567)) (node (node (lf 46182978224149) (lf 93463186325537) (lf 46182978224149) (lf 46182978224149)) (node (lf 8120639513) (lf 7748398205363540017174) (lf 8120639513) (lf 8120639513)) (lf 67626206978075) (lf 3359103)) (node (node (lf 103914386186389) (lf 675614715594063880) (lf 103914386186389) (lf 103914386186389)) (node (lf 16980091037) (lf 882795694837497892) (lf 16980091037) (lf 16980091037)) (lf 14966972575) (lf 7822131141761518780444)) (node (node (lf 12416524455) (lf 7231925394598193938444) (lf 12416524455) (lf 12416524455)) (node (lf 49483258363979) (lf 7748515314347014651954) (lf 49483258363979) (lf 49483258363979)) (lf 136905641074869) (lf 8043744273325080887326))) (node (node (node (lf 24191134990349) (lf 1157518572655034388) (lf 24191134990349) (lf 24191134990349)) (node (lf 102816619602099) (lf 7231871355800711905300) (lf 102816619602099) (lf 102816619602099)) (lf 134704738771141) (lf 3490079)) (node (node (lf 47282624118807) (lf 1125997774183022642) (lf 47282624118807) (lf 47282624118807)) (node (lf 67624059232299) (lf 945838390623387670) (lf 67624059232299) (lf 67624059232299)) (lf 122610245001371) (lf 7895909104260166680592)) (node (node (lf 52231030431771) (lf 9002776794681489833992) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819292319) (lf 765703200816054310) (lf 12819292319) (lf 12819292319)) (lf 1777825) (lf 8043564128240474112028)) (node (node (lf 102266259734699) (lf 909804098462236684) (lf 102266259734699) (lf 102266259734699)) (node (lf 14027432139) (lf 9224471013028577312818) (lf 14027432139) (lf 14027432139)) (lf 2056315) (lf 8043618185729653817398))) (node (node (node (lf 25290780835855) (lf 765700457674129434) (lf 25290780835855) (lf 25290780835855)) (node (lf 103915996995733) (lf 882786895523250196) (lf 103915996995733) (lf 103915996995733)) (lf 65426781003847) (lf 3490125)) (node (node (lf 119307280490633) (lf 7919419425) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015911276699) (lf 7231889373497756303386) (lf 105015911276699) (lf 105015911276699)) (lf 6241820749) (lf 8043618164838932889616)) (node (node (lf 1319071) (lf 74774710108168) (lf 1319071) (lf 1319071)) (node (lf 1548449) (lf 945847189132427302) (lf 1548449) (lf 1548449)) (lf 2064556) (lf 8043708243428550230044)) (node (node (lf 103915460059301) (lf 693632415859687438) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 111058593857606) (lf 1695823) (lf 1695823)) (lf 1144052860663316666) (lf 725160912994074632))) (node (node (node (lf 82209907429036952849055752) (lf 1098968479837356068) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 93696104730989123407757334) (lf 693636810684973078) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 5973385241) (lf 3408241)) (node (node (lf 120409073885339) (lf 137449758998646) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124061) (lf 945840592062660634) (lf 4094124061) (lf 4094124061)) (lf 6376087639) (lf 6641602569237720039448)) (node (node (lf 1368103) (lf 675616914617319436) (lf 1368103) (lf 1368103)) (node (lf 14228717765) (lf 945849385739665450) (lf 14228717765) (lf 14228717765)) (lf 2056371) (lf 7896017198347805163550)) (node (node (lf 25841409253391) (lf 9224173755661961019406) (lf 25841409253391) (lf 25841409253391)) (lf 7583965201) (lf 14093889002893577273406) (lf 725157614727577612)))) (node (node (node (node (lf 39585103085577) (lf 765700456868823054) (lf 39585103085577) (lf 39585103085577)) (node (lf 7583703057) (lf 1125977980356444174) (lf 7583703057) (lf 7583703057)) (lf 46734814781461) (lf 3522833)) (node (node (lf 116558702772373) (lf 909820594022334506) (lf 116558702772373) (lf 116558702772373)) (node (lf 16711622839) (lf 7231925400095752077334) (lf 16711622839) (lf 16711622839)) (lf 50033349713947) (lf 5756068777307456864272)) (node (node (lf 103914386137229) (lf 693629117324804104) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228341791) (lf 1098968476817080356) (lf 4228341791) (lf 4228341791)) (lf 761945) (lf 9150296715071022415900)) (node (node (lf 101716168319113) (lf 801717707405148172) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410416455883) (lf 909824986230341682) (lf 120410416455883) (lf 120410416455883)) (lf 8121147479) (lf 9371927861033094037534))) (node (node (node (lf 112711552868493) (lf 909815645347594260) (lf 112711552868493) (lf 112711552868493)) (node (lf 102266796671155) (lf 7231889370199221420052) (lf 102266796671155) (lf 102266796671155)) (lf 121510330671253) (lf 3522863)) (node (node (lf 1253401) (lf 945863684692525124) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 945838393039405078) (lf 34638576050203) (lf 34638576050203)) (lf 138003407855771) (lf 7526983229984559317008)) (node (node (lf 105014032031895) (lf 801715505160667144) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114325151) (lf 7231925408891845099558) (lf 17114325151) (lf 17114325151)) (lf 974919) (lf 8043600157037493141532)) (node (node (lf 1417261) (lf 9224470992137856385036) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1098986069003124804) (lf 112713566560397) (lf 112713566560397)) (lf 69277555056730) (lf 8043735281518988918842))) (node (node (node (lf 10671497359) (lf 909815645750247450) (lf 10671497359) (lf 10671497359)) (node (lf 134702591025301) (lf 1098959680724058132) (lf 134702591025301) (lf 134702591025301)) (lf 103367511432038939215052822) (lf 3359063)) (node (node (lf 7969822190145161576596) (lf 137447141326881) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 102816351084699) (lf 801725400765317146) (lf 102816351084699) (lf 102816351084699)) (lf 6241755165) (lf 5829873772398985314328)) (node (node (lf 1351717) (lf 9002956938666584981512) (lf 1351717) (lf 1351717)) (node (lf 2105529) (lf 801734196858339370) (lf 2105529) (lf 2105529)) (lf 17114456239) (lf 9150566931048665137180)) (node (node (lf 12684992683) (lf 747675611388231694) (lf 12684992683) (lf 12684992683)) (node (lf 52232104534031) (lf 1126015363751493702) (lf 52232104534031) (lf 52232104534031)) (lf 14020102025499227619388) (lf 747686057956655112))) (node (node (node (lf 114908697043081) (lf 801732003941990438) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015642841239) (lf 7231862349700968775702) (lf 105015642841239) (lf 105015642841239)) (lf 14564384969) (lf 3539313)) (node (node (lf 981886983952629915) (lf 630578722541502472) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389107765) (lf 7748380198661611896868) (lf 8389107765) (lf 8389107765)) (lf 8523604055) (lf 7896017195049270280216)) (node (node (lf 3691372583) (lf 693631316348059660) (lf 3691372583) (lf 3691372583)) (node (lf 5839118407) (lf 7748542331546732412970) (lf 5839118407) (lf 5839118407)) (lf 68727329169461) (lf 7379535385880762466334)) (node (node (lf 11879702699) (lf 882783600209592334) (lf 11879702699) (lf 11879702699)) (lf 14027432137) (lf 17114587327) (lf 738678858970333196))))) (node (node (node (node (node (lf 1237135) (lf 88520081850380) (lf 1237135) (lf 1237135)) (node (lf 12819226795) (lf 78073244991502) (lf 12819226795) (lf 12819226795)) (lf 49483795300435) (lf 1056881)) (node (node (lf 1220629) (lf 91268122722342) (lf 1220629) (lf 1220629)) (node (lf 3825655849) (lf 9224110709665224228886) (lf 3825655849) (lf 3825655849)) (lf 14564368537) (lf 3375485)) (node (node (lf 51129237069845) (lf 639585921796259848) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685107357) (lf 7453250307880231714852) (lf 12685107357) (lf 12685107357)) (lf 14967070935) (lf 7896134288639582126104)) (node (node (lf 22542605918217) (lf 747674511876603916) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 945849388155682858) (lf 114912455598217) (lf 114912455598217)) (lf 16980582645) (lf 9150422816960100646942))) (node (node (node (lf 13490135177) (lf 945844441963970574) (lf 13490135177) (lf 13490135177)) (node (lf 11879686289) (lf 9224047658170929299476) (lf 11879686289) (lf 11879686289)) (lf 119311307530437) (lf 3490073)) (node (node (lf 30238650343447) (lf 1125993376136511530) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622825) (lf 801723204963287062) (lf 16711622825) (lf 16711622825)) (lf 121510733439131) (lf 7895891089861657165840)) (node (node (lf 8117414157133615890572) (lf 738665113598590984) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8523341871) (lf 9224281854147646013476) (lf 8523341871) (lf 8523341871)) (lf 1827025) (lf 6862963500321660567580)) (node (node (lf 1400875) (lf 9224254819355742208012) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 7748542335944778924082) (lf 44535388921925) (lf 44535388921925)) (lf 2039929) (lf 7527109346167288709164))) (node (node (node (lf 112161730035853) (lf 882794047717539862) (lf 112161730035853) (lf 112161730035853)) (node (lf 64324987412517) (lf 765693308432629780) (lf 64324987412517) (lf 64324987412517)) (lf 9002984002601856041108) (lf 3375425)) (node (node (lf 84628054252200188107210772) (lf 111055641034785) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67623924883483) (lf 7453223280784909303834) (lf 67623924883483) (lf 67623924883483)) (lf 9224371956933029609626) (lf 6420241635954756255760)) (node (node (lf 8191210140627843104918) (lf 9224173752363426136072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564861) (lf 882796794349125670) (lf 1564861) (lf 1564861)) (lf 2031816) (lf 837755300114546716)) (node (node (lf 33538124898317) (lf 7748299121773691174926) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912724033677) (lf 9002956971651933814852) (lf 114912724033677) (lf 114912724033677)) (lf 16980599003) (lf 9371927876426256826426))) (node (node (node (lf 13892837519) (lf 1125988427864424474) (lf 13892837519) (lf 13892837519)) (node (lf 9002857885867424645268) (lf 9002956945263654748180) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 118761685926038) (lf 3473761)) (node (node (lf 50029859676187) (lf 111061479899210) (lf 50029859676187) (lf 50029859676187)) (node (lf 9224227824150620029098) (lf 9224254827052323602458) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 14832853149) (lf 8043483061248158040088)) (node (node (lf 3490021413) (lf 7231763265011608305676) (lf 3490021413) (lf 3490021413)) (node (lf 46734412161093) (lf 882798990151155754) (lf 46734412161093) (lf 46734412161093)) (lf 17047339182) (lf 7527046288075924013086)) (node (node (lf 103915460010125) (lf 765690009897746446) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893197967) (lf 945866980341727306) (lf 13893197967) (lf 13893197967)) (lf 16980599005) (lf 909801896485855240)))) (node (node (node (node (lf 1122313) (lf 1098966829160628236) (lf 1122313) (lf 1122313)) (node (lf 12819226767) (lf 909805197973864462) (lf 12819226767) (lf 12819226767)) (lf 119861130461395) (lf 3449251)) (node (node (lf 46732801187861) (lf 141298385207334) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639449) (lf 7231889371298733047830) (lf 3825639449) (lf 3825639449)) (lf 9150562459341049888920) (lf 3473789)) (node (node (lf 85837127663781805736280076) (lf 9002677715489687502856) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091061) (lf 801730898323456036) (lf 16980091061) (lf 16980091061)) (lf 14967038159) (lf 6862900449926877265948)) (node (node (lf 101716168335525) (lf 9002776796880513089548) (lf 101716168335525) (lf 101716168335525)) (node (lf 972891882211803272) (lf 1125993373519233066) (lf 972891882211803272) (lf 972891882211803272)) (lf 16443416757) (lf 7896125284738862252062))) (node (node (node (lf 42333143965709) (lf 725164212334313492) (lf 42333143965709) (lf 42333143965709)) (node (lf 3624304691) (lf 738671707447132180) (lf 3624304691) (lf 3624304691)) (lf 134704470319301) (lf 3473693)) (node (node (lf 29688827412503) (lf 97865192489010) (lf 29688827412503) (lf 29688827412503)) (node (lf 33539064487963) (lf 882787998256103446) (lf 33539064487963) (lf 33539064487963)) (lf 122610245066955) (lf 6862891436130552741904)) (node (node (lf 52228882915351) (lf 7231889363602151653384) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325087) (lf 9224471005331995918372) (lf 12819325087) (lf 12819325087)) (lf 1810593) (lf 8043555121041219354652)) (node (node (lf 3892674603) (lf 76973733363724) (lf 3892674603) (lf 3892674603)) (node (lf 51132458639373) (lf 945853786202193970) (lf 51132458639373) (lf 51132458639373)) (lf 16712114393) (lf 7822257255745224917044))) (node (node (node (lf 43432789811215) (lf 88520753332246) (lf 43432789811215) (lf 43432789811215)) (node (lf 101716973740197) (lf 9002812830075578630164) (lf 101716973740197) (lf 101716973740197)) (lf 48934106587207) (lf 3506497)) (node (node (lf 101715094462613) (lf 134148203790369) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001394393259) (lf 747682205236772890) (lf 138001394393259) (lf 138001394393259)) (lf 6241869901) (lf 8043555114444149587984)) (node (node (lf 270365) (lf 909801896486158344) (lf 270365) (lf 270365)) (node (lf 2105535) (lf 91267384524838) (lf 2105535) (lf 2105535)) (lf 16644636840) (lf 8043681221830785957916)) (node (node (lf 97318390292645) (lf 675618017350172686) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758931085) (lf 1126007667170394180) (lf 13758931085) (lf 13758931085)) (lf 17114816699) (lf 134151224172660))) (node (node (node (lf 44531361882121) (lf 882795697723179044) (lf 44531361882121) (lf 44531361882121)) (node (lf 30239992635415) (lf 1125981278891327508) (lf 30239992635415) (lf 30239992635415)) (lf 5973401673) (lf 3359079)) (node (node (lf 49480036745243) (lf 1098993766457311314) (lf 49480036745243) (lf 49480036745243)) (node (lf 9224227823600260169882) (lf 84670314758170) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16980353229) (lf 7895918115857467949080)) (node (node (lf 11544101029) (lf 639588120819515404) (lf 11544101029) (lf 11544101029)) (node (lf 117111747322053) (lf 882798993372381226) (lf 117111747322053) (lf 117111747322053)) (lf 2007251) (lf 8043564129339985739806)) (node (node (lf 6936768500368374268044) (lf 7748434229762512535566) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465225) (lf 1098993765719113810) (lf 5436465225) (lf 5436465225)) (lf 9445872513900345000124) (lf 1098966828892192776)))) (node (node (node (node (lf 40134926082057) (lf 725164211931660302) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703017) (lf 9224317870850037137422) (lf 3288703017) (lf 3288703017)) (lf 51132995625029) (lf 3440913)) (node (node (lf 46182978256917) (lf 93469293461546) (lf 46182978256917) (lf 46182978256917)) (node (lf 12416639157) (lf 9002776802378071228438) (lf 12416639157) (lf 12416639157)) (lf 52232909905995) (lf 3383707)) (node (node (lf 121506572230805) (lf 7748308125674411048968) (lf 121506572230805) (lf 121506572230805)) (node (lf 9298010295745849426076) (lf 9224254832549881741348) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 17114587295) (lf 7895918118056491204636)) (node (node (lf 11342766217) (lf 801717704183922700) (lf 11342766217) (lf 11342766217)) (node (lf 5235114059) (lf 9002893911361545863218) (lf 5235114059) (lf 5235114059)) (lf 139104664330421) (lf 981871587702292510))) (node (node (node (lf 41783321034765) (lf 801729254290505748) (lf 41783321034765) (lf 41783321034765)) (node (lf 12282405043) (lf 747678906701889556) (lf 12282405043) (lf 12282405043)) (lf 119311307415701) (lf 3424553)) (node (node (lf 10671562903) (lf 107762944622660) (lf 10671562903) (lf 10671562903)) (node (lf 67624059232283) (lf 1098960780235685910) (lf 67624059232283) (lf 67624059232283)) (lf 138003676356763) (lf 8043483056850111528976)) (node (node (lf 86441664369572614550798358) (lf 765686711362863112) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325175) (lf 7748398214159633039398) (lf 17114325175) (lf 17114325175)) (lf 2105553) (lf 6862999529118679597084)) (node (node (lf 11678351531) (lf 9002956940865608237068) (lf 11678351531) (lf 11678351531)) (node (lf 114912724082829) (lf 1125997771565744178) (lf 114912724082829) (lf 114912724082829)) (lf 69827377979483) (lf 8043744286519220420662))) (node (node (node (lf 42882966880271) (lf 801729254693158938) (lf 42882966880271) (lf 42882966880271)) (node (lf 99517816152213) (lf 9002893894868871446548) (lf 99517816152213) (lf 99517816152213)) (lf 47834326425623) (lf 3391829)) (node (node (lf 119309428007061) (lf 10805493830) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015911211163) (lf 765696603746287642) (lf 105015911211163) (lf 105015911211163)) (lf 8389369941) (lf 7822320286348798918672)) (node (node (lf 1319069) (lf 1125974681821167624) (lf 1319069) (lf 1319069)) (node (lf 2105533) (lf 1098969576463302694) (lf 2105533) (lf 2105533)) (lf 1671340) (lf 8043735265026314502172)) (node (node (lf 95119232770189) (lf 738668408912248846) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523139599) (lf 1126010965704917062) (lf 44535523139599) (lf 44535523139599)) (lf 2072701) (lf 725164211529007112))) (node (node (node (lf 97316511015053) (lf 90167872618529) (lf 97316511015053) (lf 97316511015053)) (node (lf 101717107957927) (lf 693636813906198550) (lf 101717107957927) (lf 101717107957927)) (lf 5973286937) (lf 3457393)) (node (node (lf 120409073901723) (lf 6272523563778688778248) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107771) (lf 1098962979393536026) (lf 8389107771) (lf 8389107771)) (lf 8523604059) (lf 7527046284777389129752)) (node (node (lf 30239724216359) (lf 9002686724887965515788) (lf 30239724216359) (lf 30239724216359)) (node (lf 14228750533) (lf 1098971775351963690) (lf 14228750533) (lf 14228750533)) (lf 1728691) (lf 8043591150937750011934)) (node (node (lf 34637770743823) (lf 882783596988366862) (lf 34637770743823) (lf 34637770743823)) (lf 14027448525) (lf 14093889002893308837950) (lf 725160913262510092)))) (node (node (node (node (lf 39585103151113) (lf 801729253887852558) (lf 39585103151113) (lf 39585103151113)) (node (lf 11879702701) (lf 675621312663830548) (lf 11879702701) (lf 11879702701)) (lf 64327135158293) (lf 3375385)) (node (node (lf 116560313385109) (lf 945849391041364010) (lf 116560313385109) (lf 116560313385109)) (node (lf 12416622761) (lf 801723201742061590) (lf 12416622761) (lf 12416622761)) (lf 67626072694811) (lf 6346364587667236257808)) (node (node (lf 121506572181645) (lf 6272631650169745866760) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341883) (lf 90167872897060) (lf 8523341883) (lf 8523341883)) (lf 1056857) (lf 9297870667660967264284)) (node (node (lf 12416524453) (lf 9224173754562449391628) (lf 12416524453) (lf 12416524453)) (node (lf 13826097355) (lf 945853783786176562) (lf 13826097355) (lf 13826097355)) (lf 66528440148023) (lf 8043618178033072422952))) (node (node (node (lf 112711552966797) (lf 945844442366623764) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 765693305211404308) (lf 1482805) (lf 1482805)) (lf 134705007206549) (lf 3391797)) (node (node (lf 13745439023113) (lf 1098986072023400516) (lf 13745439023113) (lf 13745439023113)) (node (lf 67624193450011) (lf 1098960780370280470) (lf 67624193450011) (lf 67624193450011)) (lf 138003407790235) (lf 7600770206279531741200)) (node (node (lf 122606218076311) (lf 7453286321284087955464) (lf 122606218076311) (lf 122606218076311)) (node (lf 499769) (lf 801731997835083814) (lf 499769) (lf 499769)) (lf 974887) (lf 7379535384781250838556)) (node (node (lf 26941055131685) (lf 1125976880844816396) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738507) (lf 107760058941508) (lf 14832738507) (lf 14832738507)) (lf 69277555056698) (lf 8043744288718243676218))) (node (node (node (lf 11745239183) (lf 945844442769276954) (lf 11745239183) (lf 11745239183)) (node (lf 103915996881045) (lf 81371779874836) (lf 103915996881045) (lf 103915996881045)) (lf 119311441748119) (lf 3391835)) (node (node (lf 7969822190145161576584) (lf 137449758998598) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001260109995) (lf 801725403986542618) (lf 138001260109995) (lf 138001260109995)) (lf 8389369885) (lf 6346382606463792283672)) (node (node (lf 29140078370853) (lf 945830696458010632) (lf 29140078370853) (lf 29140078370853)) (node (lf 1450145) (lf 7453286339975785627690) (lf 1450145) (lf 1450145)) (lf 2080974) (lf 9298140883638609985564)) (node (node (lf 11611234445) (lf 7231889366900686536718) (lf 11611234445) (lf 11611234445)) (node (lf 14027448523) (lf 134148338384966) (lf 14027448523) (lf 14027448523)) (lf 114852675792889672658288700) (lf 747672313591545864))) (node (node (node (lf 7674566190327676371080) (lf 882796797234806822) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7010591510958326464662) (lf 738672806958759958) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16711885015) (lf 3424633)) (node (node (lf 119859250954395) (lf 6272532570977943535624) (lf 119859250954395) (lf 119859250954395)) (node (lf 4094009373) (lf 747687706016137252) (lf 4094009373) (lf 4094009373)) (lf 6376054815) (lf 8043618169236979400728)) (node (node (lf 29689901285415) (lf 738667309400621068) (lf 29689901285415) (lf 29689901285415)) (node (lf 47284235075655) (lf 9002920928561263624234) (lf 47284235075655) (lf 47284235075655)) (lf 68177774944340) (lf 7822257243650597011486)) (node (node (lf 11879702695) (lf 9224254820455253835790) (lf 11879702695) (lf 11879702695)) (lf 14027432081) (lf 1153061709118423230) (lf 1157515273583230988))))))
set_option maxRecDepth 524288 in
private def p23250 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x338e1e1839e82430484092830d013d33861c0854a993f116464f4cdf88b2102266ec30b043e0d8a406c80d10160d8a430c86110be0d8a60fc20b183d336e20d858499b309c411741198232099266bc1a102e133564f483831201334e0de81ae985330a42ee4cd18822333e248840a81030ffc0404ccb88b2332a666c38106e9332e1398c9e853b0a742d94cc984e608ca663c56d17b12fee1608bfa885f10bc1bb4cc5854e16ca661c1a30b65330629e853f169532fe03b80409867044c34580fb013a028416882db02aa30ca1b8c38106e132f61ac81ff03260a040c14cbb94aa107c5de411b81f6055c08d853a997316cc2a44cb784e630fa65ac38d06e932ce1bb8cb18822102a657c18702c532b602e80b7029132ae248840c995318d41a24ca7848e059a652c3a508220dda651c491073132860fa81ac993f02fc0594c9d84e608ba64bc2d1192d326e124822e99330ffc0414c9785b60d8a64ac25f02e5324e15581ae879b0f341bb4c91866a0522647c23f0461321620e836c98fb09141174c71883e1022627c1f10359311e0368038987f091c1174c3385420d8a616c24502cd308e160874d846206bc11f81bd02e51a5e20d84088c7707e431d864c8d17044c07f46818252040233cc49d081919ce08980a08ce315a433b86648c8b0fcc322461982a21862337c14f0e9919ae2698c708ca711d4642447182a211c22fac60318f916b630285ac8b5718142d5410f829e043a086c14f021904460a781108be718042f945dd8c0217d22d4c6050b51054e30185dc80eb054c03a407182a601c2065c1510195031e0a880c6818b054406240c982a203222efc6030bbd178e30185e28bb7180c2ed45e18c06178231ec6530c7918d633586348cdb19e4336463b8cf218ea333c6810ccd196634086588cbf1a2c32f45438d2e19bc2a1466d8ce6150a333c6710a85148633685208ccb199c29046638cca1482330c6630a41193e3308520868b193c1a2464d8c9a0d1209bc14d026d01ce0a980728273053409c4bf58a1230fa2cbc60b0b2d02060ad80808f3b054c3ce456b8c0e15aa44dc483188d183614f8c4e8c130a7c611408582b6021203fc15b00fd020e0ad80828247055c091412182ae0482092c157024905260aa8148828f05540a340e182b2038206dc15901b503760ac80dc8b6718342d945ff8c1217fa2f7c60b0bdd192e1888c2c8c6f222444d418b83160d1432586810c6d19461a2852118661942323c647068919fe1a286530ca114ce33f853291b7077c0dc488f80da0162444cbf51112236c44748898a7e14f44444c8d89760e8a645c1b30aa91c9e250839a8d931c9c01786c88da31b4436c80530d79322602780510edd321e095805a990b053c0458293019519160098219005a1912040c2270101320e069809e987f0fdc61f4c8187fa138c29d45698c0e15a22cbc59709d617ba63fc60b0546164c2d9412782ae049a63ec3010bc131ee23e850f07f214ea63cc55106ed11c623880a9018d31de0a782ff005a0442637c2470496292a30cc29508f2148430c80c68407080c0dd47c7877a010a30dc66b0c351e7610e83f500e11e2e25d83a08ec311041ba474d89be31bc2f186910c6319ac31847218f161d843a680eb0e411e2e3ce878b01ce1f1a3cec0e901ca1e7263ac2c7035d31a60a88c6898e70d14064864b0c471a0431146858c960d12322c151019601d430bc6230d02185a30ac68504ea185432246438d2e190a638c14f01ce13e4617cc2f021d189e335862698df0c040884c6d8c1a151a30cc6230d021992308c6110c3118ce34b863298d7009c05b8c1498d3032c31581108a6f126c20645338c1a14dc299838f0a8d319e220837698cb0e041b44c63871a0dca33fc60d032e152230ec6150c39183e1a2864b0c1e19fc2d64c618c1a06442a4462b8c561a2c31046778c2219da62fc1a102dd15ae10e83f50ad51a2634586888c5318543144c5d800e305262dc60b0aa5316617080f898af02fc00f4c558496059a629c49b0815314630485130a75313e11281690349311e1fe8c46989b18242b046698a4219a42124c4b8a4217dc34a86609893055c183832b06c530e661c84c2988f0dbc1c74c4589061112620c3f90a12310461d853b073a310e2418376988313842718376987f0e741f546498c920d1261ec1e702e530ee1fc83ea9873103c2b984c6985330a41a24c378a7e296261ac2c3046530ce30a866c8b470c8c2d14c318c1e19fa617c5210c561a2c33146398d1618e2616c15709e200fc09246698cc6195e34586568c27184c3348520985714941f546558cd619522d1c2850b460d142fb8c298c8e1a5634b8694984f0e742614c2596561274593463f8d1618fa5adc2c516b51ffe16c81ba8ffb1ffc3fe83628c831a043204c2382d23086185826281b3056406c4c1f8bf6158243dc87910f60d8a60ec25b031e05c260cc09b1832028260dc2a51833121c60a4c1784ae026a41ac833106a0d8a06fc1590916037a60ac15901bd304e16f81ba98230e941cc45f78c0217da607c68b0c553036303856918170d1433b86790c9930260eb80408cbb1a5c32e4c0784c205ca602c1f50361300e09580f291b7150446d4c01893a0e6a5ffc10501e12ff6082809697f709c41194bf9848e08c25fbc43101412fd630482050ac1) (ReplayFast.packedGroup 6 0x1d7a3bcc53506b60d5429780870116022413284450f5d06d60ec81b48ebb05540ab875c8e77376c0aa81570f6a1de4073873a9bb705540ab80fd1aed376629e885a8bab15742ea4dd78ac217142a946cf82b6055c367802f0e5d33ee2ff8560981708741fa8c0b0f39214e1f383a28f3b08742b44671843a0fd4338479987860e82313c529069a17fa30ec7d7000a214a290c1bd037104d66c08368825f0fd43c2410b8a0a33ea083c12f07ea08743288345020e042c30d86270f3a04ac063412f843a04ba098c21d08f20a541808131025f04d4099812f068a186c313879882630c0426f83f5043a11e414a86510a4204c4096861d0f3a041430c432182aa1e0c0ab832906421c846e187b487e7189c30d847707e537560aa815706320c7c3bd879b9b861c822efc15501ca056c36182f50a6a31fc14e8dcb0f3615ec2ef8dd30d1d370e29a8529069a370c14e4dd38cee15aa1f9c01307e6032c08280748be7166c2f94dd18b2a1d5a6e7c15b02aa1aec10e87848e9305540ab878701ce1d223a5c15502ae1d2a6e6c15502ae056437080e70dd51e663ce8105018d1d763ae80e50f31372e07284df0f351bc60aa815702b21bc407286e69953029c1448ca902711e260aa81570b7616e43af45b782aa055c2db874b8e961e226e4c45518e1048e27381229b8f07140b14dc5829e053407740e18542026424380e09b8715b42ff4dc1844e021221dc487088510d621a843b06c536fe1dd83a09b7b08240dd4dbb862636e610f81ee9b6f0e841fb83a29b6b07ac6d9c3cf0aad36c604b80e904610a6616e8257047a33940dc8171043e0ccc0ea82989b5f10440504dad85ba06e228bc5170bfd36ae1228da982ce08c46d3c1bd1b4b0aac0dc4da3884e0dd26d0c41d0815117e214845f081d367e689850907411c961048ce88deb0b8c07c46f382ae056437a808b0e491b1636280130de5367615582309b3708142b14d998a7a21226cbc4590819365646b8d938a7e22126c8c541111b14f44464d8f88aa115c4274d1b82ae05541aa834d1a35363622b840c9b07360c4664d8b82b6055410483e700d5362641384bb102d361e2a0881a9b0b0aac07c4d838976216a6c0c85b07061f5a6bfc15b02ae01026bec15b02ae010a6bdc2450461214e429854110b535e61ad835506be0d34406841d100935de42d8d758a7a2192187c30b061e15626b9c1eb02e535c612b8170824f03e427381269adf15242a58489054616242d94d6d8d82029c353461787b60e5a235c29508f2032430b807288cf11ac29284669ad70e9c1d486628b530a542d44d698a2e05226b3c49f0815359627384c483c707a40f182ee83cf07840f382ee8b2f0c3c2cb4c7998f216626b1c3e7073d358622b84089abf104404e4d5d8322001403f84010a95356e0c8800502de07842a584010105355e0e78d569ab3064415181709aaf07540c881b303060cac0b8829705dd34f60eb81b70372342469e4d558a2a03ea6a9c41b06d9354628585d10bfd353e19d833103753536199832b03750cde28983369a97144c19885fe9a5f34bc1cf4d499892143c1ba847b06c534be1bb83a106e6120c28484e107f20d8a283c5071a5d351e1d583689a8307642ac4d3d83ae14cc69e8d4102e5350e0dc81b702de05cc69f83031a8535061818d409a8b0b8c07f4d43865a350611082ee9a7f05cc14f816e833b06740b84d3d83ae14cc14f8172803b01b400e4d3b82de0c2c0b84d39832205ba69bc38306d134d624d839a9a6706ec18281b69a6308140db4d2f88fa31ea696c2e3020134ae1028ce8859f0b3c0dc4d29837634940db4d27840a349c68a832f00160522693c5150a2e159a692c225060a0bba14cc29905dd348e210836a9a4306442a64d1f82aa055c16e80f8982f055c0ac8c169a3b0e040144d1b85ce03e268cc009115a150443e470782ae056404e46ef82b605540ac87070d4e013c3774d178aaa155c18784ef89de17ba68ac2050375051e197850d01ee051a091c31102450cde19b85fe9a270eec1cf4d11891a0aa4070462b8c56031a687c4b9074134361028cec9a170f3c1b94d09836e0cb40dc4d078ac60cec2af4d05808e010c11380829a0710b4680c0a1013a0a8460a4cdd87a2155a64bcaa308362a721a7c34f19b930ce1a78c3282370d3c08d4c81869e325a63dc34f190131261a78c7a98830d3c620453b869e31221b1c34f0a750bbe1a7836285db0bb41a382ee83a7074c0db475f8ebe1e6a3a5c0e70e9533fe1de8c6299fb06f40db4cfb8652177267cc717014e1b923d3c6950bb91d4e3a9879101ca1eea3b5c4bd01f51ca63d3872901ca1d9a3b2c70b0ed603a43b24cf785c606e2636c2c703613186137822e98b710c41bb475f8f8a03943af4c4d893a102a617c41b06d5222608980468f03127c20646378f021de405586ea8c170ef41cf453383ae05ba1b0c14f05fe00cc617435d837a32ba1abc49107350d3e1a7838118d90d3e62681f10c160d841ab8533111215542a981bd079e07bc630834f035a18da1a7c36106ba0d5c1a78541035a21ea45cc24b02c9220624d83988a67316c1d283690a6622e42a0888099eb077c1e94cf385c6236a34cc6990ad133c616181b099df06140b14ced83be06da675c3a5072d33a617181ba99cf0e742604ce585ba06ea34cc6770d31)) (q (ReplayFast.packedGroup 6 0xa5432386850d2a30c40e685dd05f504e60ab807102aa1c646ed80e50e8a0c740ac86e702960d54297813880eb03940ab80710e8a376c0aa8719063a0564373814b06aa14bc03a81398b6a0adc2f7857b0c4e1c84300863f0eba11e414a860e80eb055c03887451bb60564373815b0d6e01d400780110e4604e417982b305e21cbc0b187390c1a05a440c820310d504e60ac815700e21b9c072815b0d6e01d4008872300261d3c2a2875d052a18143a281550e320c740a583450d0a18d461881cd0b8a055c038874502aa1c6418e81590dce376c1ad814b069a1c842828575027232a405282810e7907360ac815700e21b9c391874f0a8a1d7414a847906aa14bc2f7857b0b5901d6072807502ae01c43a281550e320c740ad86b70a6a0d6c0a580730c3607343ae85b3021631fc2b687390fa20bc41a241cd82ae056c03886b700ea01cc30d874502aa1c6418e81590dce0d6c0a5834d0c0a0a542358345014a029c178873d0e7208dc140410b82b2055c03886e7051e04c439c410786de230a072c07102ae055438c8ddb01ca1c8408380750e8a042c34c875a81cb055c0aa80710e32056c35b82bd0eaa0394026855d0e69039603881570ebe039426b875702aa376c26d87530a321d1417b860300ea1c6418e81590dce056c35b814b03990af60ab80710ebe039426b875702aa376c26d87530a321d1417b860300ea1c6418e81590dce056c35b814b009e0736654873d1b861d7414a864d0c2201cc007801311361d3a096c20900d503963af80e5020f16d4294834d02aa055c6ed875f00e21d142dc85ff0e4103960ab80710e8a0bdc301807502aa1c6418e81590dce376c29a835b0296178434886930cfe0a2414a828f0e7a1d7439c8dc30e42141430984751ba216ca03ac15700e21d140ad86b7020e376a038cddb00ea03940aa815b0d860c84194812d057e01c46e5875f0bea1a3c33b856b0eb501c66ed80750de203941908329025a37543ae847902aa055c18f872106361dbc15e815b0d860bd40a5875b07ea07343b285510f2200bc26e83430cf6186c32a861300e20ec41ee855d0f250d0e0ad81550ad61b0a0e6c3f5005a073431c86750ad10ca66ed80750c0e1d6a190c15b02aa376c03a80e50d86058610e875a825b05546ed807501ca1bc40ab812d05120a54147877b0eba1ddc6e1872102621e242ef875a826314d463f412d829601d417a812d0c9a19dc0ad81551bb60394361879d0eb504b60ad81551bb601d407286c3020f0fd43ad40759bb6056c0aa814b02ae05643c186ff0daa01d40b0812d0eba181423c81310ada189c3908329020e1f02098c1590dfe04b43ae84790c0a058403a815b0daa05543c18ddb0296055c1aa852f0f8204c408387c5065217bc17dc5c50e4104b60b0812d00ea056c36a8ddb02960c8417d87cf18161f0217dcddb06420584096807502b61b540ac86ff02aa1e0c0a581570ada189c39086010f820874083867f0a3a11d434987bd0bc616443e24161825a01d40ad86d502b21bfc0aa87831bb6052c0ab834305120a54147873b0eba1ec46e187210a0a05842c985950ebe1ef426f84750bc61a4430983f50f8105860ac86ff052a1d74144873b0a6a0a72096c1590dfe14d42bd812d05120a5439d829d0eb904b61aa852f0af60bec3e285ef02b21bfc29a812d010e022c3de8573088904b60ad86d502c21ea410c807502b21bfc6ed814b025a147c28e847918ee1d743188321068904b61aa852f0af60bec3e285ef02b61b540b087a902b21bfc6ed853502aa055c32287b9025a137426c87530f7a0dbc1a0c573088504b60ad86d502b21bfc0b087a90c8a1ee4016821900ea05543c18ddb029631dc634862d0c620044311879f018e1514096875d0c0a0d1217dc15b0daa05843d4821905f505862bd815b0daa058410e87c082c305843af82fb8f82137c301807502b61b540ac86ff02aa1e0c6ed814b02ae04c41fa875d064215ac33d867d0cee186c33f87b505121e7c39d85451b861ee439084770a0a19920b0c07502b61b540ac86ff06aa14bc2a885ef0f821eec01784dd02c218bc088808705f602243d842fb86b60d542ba826482c3056c6e986d4821319dc2b440759bb6056c36a81590dfe0d54297834105fe042417d83010f521ec43e287c100ea00440b0879f0af618242ba85ee80eb056c36a83f500ea186c33d856882c31ea43d8815b0daa056437f80110f3e05a40b0858d10e9054e0ac81570dce15c42c5858d0eae1ce4051808d106d01be0aa81571bb615b40a985db01ce189c39084f70c02056c35d84d31b9a15ec0a581590b22164c051877f0ee611d4045828f00dd176e6ed81531b9a15b42bd815b02aa052c0ab81590d5e1c3c31384f90e4218042ed85910b26028c3a18737099a11d4147808d00df2114250849f107a108c3cc865b0cae1fdc314866100de032a2edc15502ae1c3c19484f90e9616dc26886870bb5054e2b6857b1bb605540ab80e901d6189c39085bb09ee0c7c386871f05ee054c343c7a70d0d1c360aa815902ae1b742c8859301461c54386808d108918fe0aa81571bb615b431387210e320c74378857b02960adc3c482c50b22164c3ab8739051e0234324863f04991d6e0aa81570eb603943cb47b580220a4c03a81090cfd1d766ed875d0f851d7e6ed815502ae) (q (ReplayFast.packedGroup 6 0x358230dc3110371184620e861086870d0c1b64619883e3582308c41b1489183e20e833c8c0f09241b045f588b602d22f9c4bf074517461f38dbd04120e8c2e885668bbf2dc457382c11735177616181ae8bb7092404a45c58a7a27f22ddcdb1081516e61c18d228b6f115c33c45ad870630ba2d4c41b1899168e20f840a8b3b11643c0459b8836107452e4407893a101a1e8c3d106c51656089809c8b27061c0b2459188861c1a2c6c52d09d234122b5c3310acd15a60208c99008d0c36131830d0139157608180f084cf0c34185826706a60c3418580830081147e29e8a148a3b0e841cf85090989146e0ca81828a331504501451787a2047c0234505858206ba27cc457070613de26e84df874a0da226eccab0741099e02383ff008108761db82668437086c10e44db8b960c242f744d78f5a1dc405486f8815b02b43ba80a70df902b605680ab0dd1036e06d86fa89a70ce40a444d182b2055c04d44cb8446020a264c18504d2060a24cc185030511e629e89e688ef14f4507446b8a7a27ca232c0f9098d11261028d32888f2814212c53d14310fd60f681e505dd0fce0de816687630b0c5fc437b905614f44114361858208c21a1c3a5199e0e8219ec40906f60daa194c38306d50c8e243809a8643138427483a0863b16742c14301848e336217dc53f140d0bd605e809e859f0f7c1db839e857f14f44ee42bd893a0e6215bc24718c10ace224852b088d0abe2f885c2852b0e7c1d2836c85270b045fc428f82b2055c0518814851306e468482e884ff076c167426787820d8a126c4c50025087e1628230843b271c2108a128437106c20e89c884070e9463241cd83a207f40db41818c02168a0b0c4dd06c1054e6ad8d5c82730c0433740c987ee0322099c3bb1b3d04c61c48da2825f07646a1410b840a159a084c2dd0201041e19e851681cb0cf46b440cb86623542064c3f906e5031e2658523099101d627285ee80e7087c108407183d605ba037c22106660604108401382aa055c6ed8071002603a407580730e4201d403785190a36031c38f82f70bc21a3c33b815702b60554355879d0e35031e0aa81571bb601cc39085c50c4d01d62da862680df01bc3028ddb00e2004c07480eb02aa05640ab86dd08f201cc39080c702b61aac0a58074818f05540ab83550a5e1344266871f0e2a17142c585ee80eb19c438d407380de376c038801301d205540ac815701d61b7423c815b0d5618140a585bb09ee01d438f84d105ee178434880730c2501d6009831f00e213dc2dd806f1bb603a40aa815902ae03ac36e829502b61aac302814b00ea133c38885510e361d9410e82f3185101d66ed8071002603a40758075063e13dc2dd806f02aa05640ab86dd08f218140a5864f0d2a17ca03ac15702b60554355807387ea1c6a009c0711bb6004c073815502ae01d42b686270e4213dc269806f00e63732062c0cb084a195c310407388f21814062401380ea15b46ed80711b9a056c0ab86af00e6004c39f80c7099e133424a874106d2041c3a140c780e2376c0aa81570e1e056c3578dcd00ea15b4313872109f215ec03784790c0a052c06386830c260fd43a340c788f2166c2d4407382aa055c6ed807100e61c3a03ac15700e2376c03a80e71b9a0d5429780c709a2133c26684930e961d0c2f780e51bb601c403a80e702ae01ce0ad86af0e8e0fd410e806f1b9a0a5423c807302560324084862481cb055c3a0815b0d5e004c39f836906de15cc45e407382b6055c35783f5043a01cc30d867b0ad5031e0ad815700e2376c03a80e70d5e1d1c27c806f1b9a11e4302814b0ce101d66e7815502b61aec03a812f1bb601c40aa81570e42031c27b870f09a601bc6e684790c0a14d4294835b02960d54297834d02b2184c34885f50e9617bc2ba85730ef21864052828108ca18da063c3550a5e16d42f785b6818b05540ad86bb0296031203ac07102aa055c38784d302b61aec0378ddb1b9a11e4302814b00ea0316338878480eb376c03881550a3601d42b4878480eb055424c81570e1e134c1aa852f0cea1a242fa874b0b8a17ba037c0711bb6056c0aa814b02ae056403a80e709a603a435d86eb0f0e01bc2a2877d025e1e146e784770c0e15ac33d83f30c260a2427b879b0e7501be0388ddb00ea039c0aa80e90f0e0564375815b0d76134c1ad814b02ae0d343b1829304360044063857b0ada189c03787210e9618042db83010bc61fcc34686930c46190433f865306461dfc39d85950ee6022412680c504560294002827e818f376c038807501d2055407387870a6a0d6c2d9407580e2376c03a815502ae1d24075871c80eb01c429a835b0bb616ca038cddb02b6055c03887450d6e05840aa815700e21c640ac86e702b61adc3a28ddb06b60d5407280750256042c19f82f3055e0bc4397873902621d7423c81330192031c00880870e4605a40a982668267055c038807502aa1c640ad86b7009a1cd402787550aba1d146ed8721027204cc18e87a70c3d042e0aa81571bb601c407280750e32056c35b804d0e6a013c3aa855d0e4218040958745063a0564373853506b6052c0e682030eba042c3428623019211d42d985910ead080e23c829518e5073609c815700e2055438c815b0d6e01d46ed813301ca1d1418e81590dce052c00880130e461d3c2a2875d0c0a) (ReplayFast.packedGroup 6 0xd5429c852f069a0b9c37f8d4381f213122d3c5a70a9134f62bb82e49a4b14d40ab852f02b2134404e82610885227669283a507862272692c3650a7214bc1c883d303be3492699c4910556004a692c3910ba73494294815502ae0d54297834d1a66174c2b982e708c9174e294815502ae14bc26184c10ba603e2699c5350a5205541aa8539069a004c08d82e49a4b14d4294815506aa14e4297834d0aea15dc260801302360baa434c8690a8221c244ec1bd113a34940028001111632844124d258fd234dc4644ce199c20da2684c0d10872027266ec437087a0d8a30ac6150b55336619882ea995313a42224c99831e093c0b84c8387560db263fc487017531de0b88d2502e531ce24285b2853b122414e4099890e0262612c22901091d2e6128ae90e962f42612c65f17ba1284575465f893a126c57844a38cc2197c2514311862207ba564c003029106660e7819902dd13b627684448c6b104404f45038a060d1431a813689af026c04f84ed024902b605684d681bb07fc0c981828133026406e49d393a6282c2508a168f7b081c3de4ac7984a2b34564849b158d309661284a1093e2c8a634c4590169186e30d80f8989f15dc2ba8c4f098a138c1cf4c4f8aee15d40634c4983aa06e234dc2f1051a191a31ec63d0d3530a602183fb00c23412607c5570aa60c4c27585ee98170cbc17345bd893616f25ffc2e7065e03ea5fec79d1669141e28383b918920e8a32cc41b0cb12ede24f8c0296c707146504b11834235c24fec2c304611e7e130817082db15043cd89fd0f3e09bc0758c6107a208fc161853f02da281c1f38be30be629162b68aec82db07d4650817f037a06140b64a19837a32824fec53f16f221ac3cf80a502ea318411f8171034200324e3c1130ad121d613788748f3f05d42a0879e830313f40c041398c0604e23dcc29f03491e7e3cf89c70f72003c4fe80a5001927f60758ac507ce17cc38a8b20938f1e7c3dc800f138d277615581008647044c1918672938f0294582800d10d70f9c10485628f3f1ee400780a5001a09bc3cf83e70746124443589c6939310445778a5f0ce626ba4e3cd9716f121ae0c387c184de0f4465781a902fd1ee63dc87c08fa32d3c38c8b508f832d3c22c82730686104420e82f5146d1ee63e887f30f7209bc43587c108b22de443acc6103ea05fc0af8ca090d7281c22c87c08fe714fc58f47d18f721f0422c80a5001a03ac5778745068631841e88411047e0aac0dd820703fa235c52f80a11906045417747cf822603e23e2c2a104c51f0e29f89ae8f7300043dc895485eb02cc17a822e8f8303ac1a18411083a09bc63083d1081a02cc11f82ab092202f405a809f0252040451447bd83fa0bba3ddc3ab130500e600a80388f730f9c1d184911b2d1ed60ec8c068f6315b458e47a787b630023a9c53d16491d1e29e893689ef14f449340eb8e8e16dc07584f70ea62fa42db80eb08ae103424f856d17d91d4e310874689ef1d1c075875308ae1e9c2b68005081a13dc24f838312c91e9e3a380eb0f4e115c6b084f708360e0c4b047ad84621ea61558d148f4f00143a9479d8a7a2ce23bac53d15fd1d4e3a385b70a8203ac5a984570f361e043ba8b588a430aac290816685eb08fc17a474781d61e74052874717be15b45f18009093e0b143a9474781c6106c3cd87468f3f08cc155835d03711e763ce879f08b21e0429f87a58ada2d423cfc79d169e15b41378be3058a08ca3cec79d0836038c3cf80eb0e8d1e7e3cd879d97be14fc5a6479b88360d0a3cbc1f103751e4e60a852b02491e261f183a28f0f106c6b347858bca15623c1c53d16c51dfe11f81668efb14f45c0477b817a02ea2e6c3a30b9a157a3bcc64b07411dde29e8bb28eeb14f42a0856d16ad1dce29e8b108ee315b45ef476f8b0e15523b2c53d15191d8e0a68151015d1d7e57f8cd7125916fe30086030b7d1d761f385628eb706440b847578a7a2eda106c20d0ac516962d282328eab14fc5d147539572300c50346bb84e6116435d4111981e04423a7c49f093a2f5a3a5c49f17ad1d2629f854114bd1d1e5778c4d17a91d1620e83428e8313141d0473f83ba1cf616681b88e7707ac60347398452020a39ac49b1b411cbe2488bfe8de71bcc3d240eb88b209cc20680b501d63322391c1df0e430f0c2ab471f874a1c760de85568e370e8c2488da08e330b0c664471585860f4206dc087014a003c05f80da8e1f07ac66e470d89ca154a37fc3a100260efc1b146fd84ce099237dc3ab0731145e0de85168df3197422e46f182fa08ca375c2c3180909361a6852f06aa0ba412646e99a2e05ca36ec3d507351b561628cc88cf709cc33d46c384de09cc5aa46bb825602d235bc5a10b851abe24f8699858a300a34ac1d519291a4e24883a08d1f0aac0dd468d8a7e2eaa343c53f17011a0e0eb81728cff12841cc467d9a7a075c6bf467b94ee09bc569467785820b14586467587aa0e941cf467184922c72337c2ab0465199616083d184de08ca1e4c3c907a1196e2108bfc8cb310845214657817e025232ac4bf0f31194e0de8c4e8c8b12fc1d046418206028a31fc2c516f518e6210836c8c6f0f6c1cd462f8a4a0522316c3db190d18a60a781510121108e32c84228c4f092411845f5825617d2312c1c502cd085610a818a8c47071462a46218836)))) (q (q (ReplayFast.packedGroup 6 0x102a34cc6ef1b2e3684421463b8dde18764598cc911e117662ec861d1afa08cc401461d9afa1bbc40182731021176602c826d07560d5e677839884db016437788a904da21fc62782ab07a109b6004882104da22ec02c88b707b60d5c434426d8742124402c84bb0dde22f46c688b680b30d341aa82e9049a14a42978013098e06ec0f8839f07aa1bbc02c8857190e346202cc34d06aa0ba412685290a5e004c263839f00b209b46be881284db004c2488d8b1afa1bbc3fd86990fe901661a6835505d214a42978013098e06ec0f883d504da362c40b805900da1872136c6ef03e20f54643826d058a362c416426d8dde0f446c582051035093629a835b02ae0d54297835f069a0b9c12688b50bb209942258d1b0c76203c13688a710aa20d445082c5103909b60ab81591aba09b44318841020a1d0c370808d0e6d09b66ae826d0f5e20ba136c15704da211440ec10508421d0a407c157117e224c42c88390492357408287368c7718ec6be88048c77346c12685350a5e1764225835506b6099445a834d05ce20746be863b101d20760ad8157105e1fdc42288331ad2012231dc8131afe20022ecc355069a0b9c0aa815701f222d43778355069a0b9c009849106b60d7c40e8d5d18ca08c2136c6ef00260f4424885c118ea300c30185d90382170c377814b036230d4193826d0c7522d61aa834d05ce004c24886ef116a22446278857058e300c68ccd19103d35fe16187af884209243d7424d8ade093243dccc9102120764538855058a300c1e8881d001221ea6b4c1bd18e9357616082c310cd0dc620883708ddf21f43774d5b838a06b2670cce11af9354665180fa99eb055c0ac8d5e8e5b00c43964cef892221a2670c0cb1afd313e0aa815701f1305e25d8868911b333c07d484790fa21644108c03108d1cc6398884d801236423d1c87d1b1e1ff442647318012365236dc1c5035d1b3642d883b020a201a35ac6b50d9a00cc36d46d182b605540ab86ad0da201443d1802d0e61014602680510f19174e3e385d290fb002c6ca800b1b2121b6147804890d305540ab80fa90a3055c0ac84310139213e1dd83729033205412288189093091c2c9466f881a124433780128fdf14f447847e3892203ea2c8c5350a5e1642126cd1b0a52093200bc01701291cce1d586388d8f239441e863911751ab60ad81550e661f8c35680330d72014c36346ad82b605540ab86ad00a61aaa3f1c15502ae00c4027802f0e151cce365802f0e651b2e0ad81570d9600cc358471b8a5205540ab852f0fc50a3e38d8009051d1fb6458883d049223923f1c4c101f50a3e38d800b051e1bbe6cc884e851f0a3c3f18c170e36002c3f685350a5211a429c83eb000a1fbc37787f18a7a1fc2377cc170dde14f442146ef8ffa02fc377882b104e37242b888288ffb115c22d88f08fdf1f9441188d71076233405f84590ddd1fb62bb87e28fd31fa405f883c8fc71c6c00581bd0fc607c43f681bd0a7a06b445247ed835a225a3f1c34d06b60a04147871b0fbb06440c147d98726103238dc7d9000e1c6c44688848e37150442487dd0e3615d442d88970cca22b23eec541112e06f40aa8157192603e23ecc5290a720fac1a680730ac51cce0aa81570e660134389471b8a520d54297834d0e351f5e1d28dd68e370bac263801288cb14a40aa815706aa14bc1a682e708ca004a170c5290a5e130c17084c08dff20a42108814851f0d7c1aa85d303dd036e294815502ae14bc07d80f905c61302065c0cb037a0e9406d813582b605641b4838119de00a206dc6ff03b221a400280cb8dfe1fbc0ec81bd074a036c1ce80cb026a038c147871b0fae002467a8803188e207a3ebc13501c614a43eb8c4f10d91f5e1af835b034a04d40de85350fae15bc65c47d781c614a429784c50aea32bc43e471b837a1bfc0ec87ef01b60e7406583a5026a0a3c0718d50851f0a3c3ee87d8851f0e941478163030a3382147c35b06aa0d7c1a687fd188e362c40c4135837a0d6c0ad815502ae0d541af834d0fae04d43fe885101f206cc0358c47103104d63eb8135037a056c0aa8157191a03e40d9806b051e0d6c1aa835f069a20346238d88851f055c0ac871b052a10440b3823f01460a3c62387f68faf05540ab81590fae323407c8d1f0fda0aac3f1871b052a1f544e4c411191e028a065c7ef01b60e7437f81d9074a00ac0658d5b139215043f249c9837a05540ab83691b0203e468f82ab1391356e0de8d5b195e34dc4384d5b81c606f43ec87dd1aa31f8c67ac529189d1f760b3823f048a3542065ccf501961f724e4c491070621c46c188ad081a1c6c1b685a502ce08fc4e44cf599ea032e10280ca99eb34dc4424c65847e1342065c1bb0196159a3f7c6ff06ca14e42978cf481b705540ab86ff002603ec0ec81bd01b61f6463287ef02ce08fc1258d5189a21f5206dc3a502aa055c07d88530026354463280db069a0d5400982e9055634dc442885b1046237c00588490aee2edc46640db80260d6c1aa82df04c6134469b85350a5e0d94225835b06aa098c442887111a220ec0058c6f0842036c4244d518a8232bc4384c6586aa0d342b6857105d11fe640088030ff21fec44ec2c118051a9600b86a48dff0e9444e852f0a720d941e986ff18ca14d41ad85b30a8d1bfe2b7856d0ae214d4294815502ae) (q (ReplayFast.packedGroup 6 0x93602887370a5e14e467083d2826b36343774059838a311a028c0510d2604d436388a9026a12e4410805900a2191442c86ef108e0b04449839f07aa093225ccd6300a10d7e1a082df005e00ce019869e80a304d4028873110410b7e0ad815702b20d0436f80310d39014609a835f10b2014402c86ef025612e414782df00260d7c25e44b9826a056c0ab8049098620121afc05900a205540ab8c5880a301641af828f0d5604d41af828f0e622084377852902b6055429c8859025612e435e84bd002606cc3b683eb00a112f609a8731104212e445d8491072a0f6c45b44b98dde04d4398882110b204ac6be8805089600bc02a805703e20f542b1444b8d661bba1afc1351afa2014454815b02aa055c1aa834d09860d7c44984b90896216417282c10d921ca2225c1351afa201425c84c306be224c02c844b0f0a22fa225c1351152016429a81570a5e05642bd84bd013620e422582490de512f62bd835b06aa09942c884bd1926004a25cc13509860d7c449805906b60d540e2886f0f0a05cc13285730b210d7e09a80590dde1cc467b88210256216209ac0590dde0d541af834d026a1914350802b09721374354812b098607bc35c86c705ca004c24880ef020a3494377883701d620fa363c57500b11ae62b980588d53016409a8d0f00b204d432286ef069a0d541ad835f10c20e8424886a908ae216a354c34d06aa0d6c1af840d10c1137602c81351a1e13746b1882689bb04d437784dd08ae358c41144dd89ba04d225cc059026a191437783a1073e1cc424884b907aa1aa4413881701d6207c6098823040a361a354c6ef049a0d341aa835b06be21846d0882f0ada1642350c059026a19143778ce10ff61a841d0839f0e6212441ea824d0fe91a863c88645074221f424885750ff109366018c8705561e5a09ac135049a1c1402c86ab0d4209341ad815b02aa055c1aa835f069a0a3c02487f70d5220346bc888c8d53055c02c81550ed51a8602c86ab051e055c02c81550d71093602c815502ae1b1c350813510ba0eac354824c8d8f0934354828f049a04d402c815502ae0eac42e86b98f0a1dac2c8424d826a01642da86ef029609341d583ad075e1f3442e883d0d560a3c261878511ca15cc21088e30812368427f845109451aae0aa81570d431dac06d424d8e620932261c4c30d710d060ab815906821b8a126c13500b20934355882f0d4220f414786cf10651aae02c8135049a18e4355828f0f0a228436386cf872e0e641ea84910da2004c0f882ab03611aae3778059026a1a84355801305560b7c42b8cc910c91aae651885c8d4305540ab86f4849b05540ab8817102a1bd4147824c8683056c0ac86f7005a1a82126c6390f0a20a209ac059049a0d0439886ab0d9e0eac09a86ff102a18e42b688288dff1bbc09584c303b21ae2367c6ef107a209408286b3825603b469980ee826b04d440a836d020a1bfc01d81bd0f0904d6377815502ae04ac2618711188e04143ea813510611aae12686ab07561aa2355c059049a0d042b687310dde14d40ab852f02b22394412812b09861ae40ec887302ce08fc12380a3116215dc22146a999ea0db231dc6090051130e0ad815502ae130c388802d0d79130e0ad815502ae00cc01886aa868301641478785051e09341a084c30a6a14bc225815b02ae20f447286c7020a108439686b28987038c1aa834d07561bec248849d00260b942bb883f0c7223b21a0c70700b214d42978340849b056c0ab824d09860a3c38d80491012056c0ab804901c60d541a686a90fea18ec3a146a981c61bbc1aa834d180618ee248849d002634f440544c380b21cc412686ef19c21fd4601849100260b7c43d8802849b0aac00980590a5214bc071857309850166126863b0d9e1aa402c87510e3633843d7480f904a128441647af8dde056c0aa88131012128460187f50e4e04b61ea812c8f23358c3fa40598d5218ec02c87911a3e35f440047918d521c14367471b82b6055c43688008e0b33843fd46a98ea21c6c36780590d52217443383ab0732126c2bb885e8d531d4438d8059049a1b3c0aa85290a5e131c37781590d521e442bb867f11e61274382479180b2093436787510e3614a429784c70d5223a43c8857711c51e46377815502b2127c382c40d0f2202a438246a98dde056c0ac83ab11d215dc471849f081a03c4079802f01521aa23d5c6ef0f56238c3b388f28f571bbc6018bb7093a23a23b3c4a118051c6e02c87510aee1c6a3a8c63b00b21bbc0aa81570ea2347c60b889f01f612446c688968ea314a429783a1098a15dc02c46cf8c76093402c88931a3e35f440286cf0742124468f87508d9f2164461852902b6055429788bb098e1284009884707360e6407883d5006601ac0d986ce8ea3362c423474382b605540d881f107360f54035470b8936365a35cc15b02aa055c3b3870b005e1ae2029c05303611cde45b853d11811b660ad81570db21eac01687508dc3233460b885a8c7701641268cd306aa14bc2ac85710bdd1766403853d1021093602c82ab0aee0932077c12b01dd0936009852902aa055c2978d4280b305540ab80591b0a01642ec824d182e18ea34cc3d1111518ee377826d91623324473424d849a01641368869092218ec34c86e11b4220da370c0db02ae05646af83428d331a640ab81591392) (ReplayFast.packedGroup 6 0x55c0ac866f19f235b401681ae809f1bbc4488cc91149004e05586ef0092115c655801280930224140802f074a00cc02486ef011205540ab804d0ed6316430e404d806611940448c4f019615dc17040498dde022468f8051055609b41ab8088806700e41dd802e80630d5c458402f805e00c4044815502ae00cc3f18048806702240aa81570fc614f43d1840d11e100c60448d1f007205540ab8c1710a221a407c8491055600cc018804d009e08c421787ec809f022443484910c6e0122026c0490c6e22c2019c15500121bbc044815701f20aac60b8d1f00661a644584033811221a4248839b02aa056c0964031811221a4248815502ae03e4155876b0072214468f881f105a08c42e088190bae3502017c039011a00bc3fa80310146318c3e9403190461bbc413845701961244053402f811a00bc0278031100e20043e4808900721bbc294815b02aa055c29c8159182e21441f588090fee0f6c074849101fa0e5c15581b1035e013435186b10066030c17f83f10cd5013e017880710021f24046808901c600e4377852902b605540a581570a7205640278c1710a20a3c1f588090fee0f6c3c6876901d21afc389821905fe133c087805b0dda18c40fb80c10689013e01780319016201c37784571956032a017c08d011200e443e85350a52056c0aa81570062305c06584630922012468983d5009e1e8c3c78717005e1b02027c03906e60e040ad815900661e8c353815702b21b94017870280671bbc054837e806321f429a85290a720a3c1f584c30062013c23486ef098600cc054815b02ae1ad2019c15b02b20d0401982de8157012424880ca8147022401c86ef02b6056460b8851051e205405f835e811b02240aa815701f6358c377849100920144155808d1b1a238c3a1889e811b358c24880510072214400082ab011a20243a18800811b0144155828f02b605641af86ef009200243f485410e8621e2018c1570db21b2c018802f0e55014662780888093022401c80a300a222b468f82350166232437780a308a6114404687cb0112038c0ad815702b20934147839b074a01241f6880705be0584017869e8147233409a805181660414055883b089a0144051808d011214a40ab852f02b20a0c11f808f048a1b9c43884c102e61aac1474283811208c4140c2ab189d014641d822b0dde21f41ad815506aa0d340ac856f11a209941408050820b02ac41d808d0bb6102c468856f119902ae01c815702b221444668cb10139028e05986ef0112038c370845911ad0236059808901c61bbc0ab81590156041468f88ad05061b84117823f0816104404680a310750a0e05986ef020a022468f88ad01562324056883b19362344608803906ee10bc208840b1199041601c815b02ae174c04480e30072201c08286e1046b0eec65941058dde02cc054828f1192304426140e987362022059c08901c602cc20686e0816702cc044815502ae10343b588cc80a7014c1cd40b38a52056c0ab853901d202cc46488df07d6208c1cc83a5020a0a3c44b8049100e1ab40f88cf1026b15dc456410591be02243778d1f189e22b415585c307a217c40858884816703a401c885101661bbc41d80bf00021f92059c089189e0aac37788c9001222143a180b304de225c68f88ac81d314a429784c1019721a404440a7881a209a044c6ef0a520d54297834d01d20414263801305d215dc04488d70e96365c46640899aea14a429780e9020a131c29a887d08d20d341aa801305d215dc37787fd055605540ac87ab026a1c243ca8089014e032c3db4135820a14a429780e9098e0d341aa801305d215dc15587ab109a203a044c34d06aa03a4294852f020a131c00982e90a6a21f423486ef06b605540ab81590e121e543ac80a70f6e0a0c11a80090f66022440a410581d200e40ad815706aa0d343e382e511ea2194408813510a2210c08282eb114a004c163872e820b00e40ab815b0f8e0b94432813510a2362c082413585ca235c43280e911ea23c424f813485cb00e40ab815b0f8e03a43778dd90a7a237c29f8885001212f4428859d119903a66bb873101d200e40ab815b0f8e0b9429e86ef097a2144466845919ea1022172c6ef06f604ac01c815702b603a43e3853510fa14a4234815511ae2044225810510a21ff4360802f07761e3a074c2e51afa0e94398837b01d2239c30b88d681d31bbc6bb844b0a7a232415e8399119a03a42bb84dc85cb35dc01c82e510a2101c398853d020b20444158843020a112a203c03905ca214439884bc85cb0b9420886ef09a2235c466885b1192116420344d18dde1ff420487ee85cb14a41aa8539069a134400982ab0aea173c172873107d616442b382051b21164637788d709bb332445644d18a6a21f429484690a5e30e225ec85b0d9a112c41144b9857a329462643d38776154a126c3991191032e11a84d0815b00e442880da80a30924056403980a21cdc0658039049a05ba048c0bf0121093601c83d30322365201cc3d310e20f4c39b824d00a20f0c1d2815b02b2235c25e8185007222141b4818709b900e612680510786235c25e8737100e0e9425c8897038a00143f2803906d1137668e87e4897b201c6c984b91b8e225a25cc0510e6e032c69843d382b6056425c83d3070200a40cb8d9089731cdc1e983830fe10f4e39b84df00a1))) (q (ReplayFast.packedGroup 6 0x32e236cc2c7176d129625784a4876b0efc1da80328bbf177c36c82c705862b6a36ccb5b15a902be05f80ae8daf0e9464246d18a7e29a2344c53f137519862ed8030831f0914312418d831a063c01845a58586169429b4615956e106c55a447b88f631fa302c37519520dca1e4c225079117860b781bd0bb916ae28985fe8aff15fc2c2c5410f8515fe4c3853d13050cfe29f89b883a7074c018433d87b614d217ec41b06790a2e2c1831905161852148c603074e35ac3308c310d120bf42d5833f052217842c242fd8b0615fc17e85e08c07180c302857e8d9f14d41b3833c8d9b071465746cb88b21a5a184c32d0611076e0ed81b8810300f404046c98542014214dc29b182901fe1ff807e8d8f158c2ab83d519d51b060db802d00d51afe608804287db041c07c810109ce0fb2352cdb707420efc01943e587ca00ca33dc3bd1ac519c629f8b9883f714845fc40e183f615a206cc0e101b2096c06f8374894b1294019432788620dd20fcc32703f10d361a5834c8c6b15ec35244758c6a19c2045c475011518d6052867a8b2f165c0b9412f896604ba297c63509c90b261648c4889cb138c297435789060d5a26dc4e509b51af60048d26832b06542d885488d73161c2a9459786ee165c2ac46b5806202cc2ed46b38a7a2d1a358c00117e91ab62a085118a7e2de2287c50f0a22159a355c2c1036110d623d84348d53143c288855e8d4f150452e46a58c66107c2108b948d470fbc5d08c6f161d1a861f385f286f313ec1bc428185021a845a7845716a91a8622c845b169509c655e8271154519c6539827114ed0fbe1f78245048e29721f7c671145d0de6237837907de1a7e37c864e899b0cb402841e3899a078a34ecacf0a7a2b4a34cc4e30a12309a349c4b1006514d629a833c8cdf0eec621884e81330eec689813306ee0dcc1fc812c805300a415080988cd70eac6a9466985ba08f2229c35103b6114a32cc1a1071a152a1a0c1130081007e00f80bd068117962f285548c7b00ec1b681031b5d180650f8601144918d6292852b19cd180622a8a2089fb29645348a51144a03ac51543f189fa1804625437b87e213541bd424d849a1a9436b424d802a00443804235849a08d45c24633949a293c20d8a4888ff28c45338247149911f623e847f0a8d16661d98032861f17b418785988247044c04d40458086048c02240c588ea0312128c34906a2094417340698a2a01a4269444d87060dfc1cd844d09220dac208840e8c6312ec429461f8c3e2252315c42f073d187e29e88a282a313a4019414d82a2053422b80b08c3b099c13143358a7a2512195c32b066a03e21a6c34d067203e230dc25f006117de12b875a8be30f0c0f585568bd7126c01745db833605ba2ecca950c5a2df22eac53d170d174e12780508b3f14c4615459184e631a22bec06d00ad14e613c8251047914d61bf8405073514be28483f7006514a624485b28a0f167c2c144dd879e318a26cc34706a60842268c17302de08fc0c2865718ae1044666410f88620e840878374899f115c3c044c78a2a3232087c36f021e103a110c221034a0d2410844c384fa0b4c11e44bd8d2a05c40b98225006112a669f8013036d12361b9837507ee04b2186c30d013d0d6e07d835b01fd114e0dc81b705ae0b34229448186a60d641314473897e3512232cb1b048e2f62231c0790085114e0fd803088a30f1c444444b8242027221ac481013910be0898c28826f2fd41bb410d8c3e18cc09b408b81161364315810c88031004012808283f317dc31e81f88553001c154433b867617fa211c42b06ed101e2a98dbb0aad0fd62f5855286130c2401843ed8a1613021e4c2a700610dee23983670cd10d8e1c4837486bf2f041618b6685530aa42468c1486b70cbc0a44027804e037a072c0b701c90d5e27483fd006500b61ff802c86ab123415485b2869f171c03a434d86060cb401843458462102c2be85c0868305941b5823f0c690c1e6898dbf0092213a17fc5f319d212fc17185d485df0e7c02483a085d70ef404442e5884e122c1ba42e18b8606c42f881f10acd0b7e24483f900650a665a1853d167d0a3e16282c112710a0e52a8a5b143e292c0758a2885032a245468455151509b60968374849b19645b5841f147908d63088b6c843b298c1228ba88433294c1238a6c83cf0d14318810c83c713d4202846d0846198a0b0c2ab01fd036615080d882b703ec18382e682b30b3430d415782ae250c125890c82af091c122890e82ab0e141b9414b86a20a7c26b413587b634d2097c2cf095200ca009c0130f7904b60098cdc821f004c2834105802631da074c0130791036e009821c8197004c1fa40c3802610d2060c013053102ce00981e6815b004c0f140ab802604ba053c0131aad028e0098d28811b004c6a44089802634ba028c013069d013e0098c80809b004c63d40498026310201cc01318a100ce00983628063004c177402f8836102a016c03d1b81004e29c815702aa056c29485350112004c02183a5023612441cc80130112056c0ab803900860e943e38041051e347c0aa802d01f20aac05681d7107a35ec43940138066012400980890806036a016c0310111004e0558049005e00cc2ec83a5011205540ab80130556013462c804f005a3544458402d90fa14a429a840308c61bbc22b815b02aa) (q (ReplayFast.packedGroup 6 0x16dc55347c9953e365c5d14771800e08b217dcd0b079e1dc2116c541045a0bea3b8c3851a0908b62a0829d0ee207d443a853f035a301411685930f8f2ae400189548ee30a7429f8b7903f61dc20bccd5b02f2371a3e1c54105f51cde171873719d11efe3398cd10d15080e0b3820302c908b60af822d02fd1ef611f80bd0c811ede29f854117a91ece29f89728eab049c08047378d161cdc3e7474385c633a434587cf096e0ce45644737896e134a388c67302460f3c21d47098a821d5214ec54105390a461d48290853b15d43aa406f80de0a72366c53f13e51a8600987ff0061174629f89548b9b14f45d5455d8a7e2f9a1e4c54b0792151a28cc41d0836298a233c3ab190906ae2b981ab08ce150458d44678b9a1a842b981ab08ce146432a87088a3306ac2b98519035615cc19f81ab0b9a0bfc5b185730aea15722e6c5410356119c2b98aea835706ac32a85cc891f0da41b683810822123a239c64508e600fc67b45cd83560bac3a185410f5e2b820d5c5410fe6173435081aa8b9b15040d587430b9a1d0c0d585d115ad173600086cc835715040d587430b9a15461dd864483571bbc38887b30aa205b42f983d5097e27344ba81ab0e6d1ece2a887110f6615d45c847b38be60f5425f87b30aea27ac4cb81ab838a07d43db812913ba06aa3d9c7370aea265a39bc645074a17cc25f879b0e6e0d6c081803b037a15b467b8b768e6f14542b68d2d16ed1c463a185cd8a7e2bba2a8c7430aa22b8417f89a10c8a2d9c0e283a513ee311c38845518aa21ecc00187bd045623e42e687368f7b0714657879b0ada254a3dbc1f500b51ece2a887b305fe000c11589310b9a15b45bb47b38e861eba366c97b0d9a246a3d7c79b14891eae3a28a288aa3000c2a88575127a1b344cb45518e8615442ba8b5d05ff191417f8cf68aa315d456e42ff8aa20bfa3a1c5410e851e8e20f80968e87119c3f9455d8ada1d0a202c411080a15723cac53d17311e3e29f89908f1b0eec20344678a82119a32fc65f02cd1d0e5b08b8706022e1232fc23f0c7917362c982470b8f1e6c5c844678b8e119a024c3bd0c160e8402483728b8f1e641e185c70aa51726001895288cf1d0c23385750ada174432f85cf0b9206e40de8ca7060e2e421f3c3e70b991d0e2ba856d08ce101c1d283bb0e862d9c5df8bfb17211d0e3aa8d530e85101e2038dd68e872f7c5fd8b768e6f15b44d6471180062522377c53f177d197e3cd856d0b9f14fc5ef44678ae60e2e29f8bda851308240db420d8aa20a220cbc20d0cbe065c2e7874308ce0e2c005820503760aac29e8cc914e90e2e1c58aef15f22bd424d86ee88cf173c10681970e6e119c2b786dd15ed119e39b820d04561c442b7878c841b119c2e7865f04191d4610285630ac2352c68a47438012173a36ec7a917f1197e39b81970cbe15b436e81fb848e07ea36ec74315ed197e2ba846795ba0bb629e8ade832f0e2c0cb865f05da1c4436e8acb15b22b7c57c8a770f1e100c063846715de115c3a8478f95be2be43ca8af48ea30b0c24d87be8dbb065c32f87110dba14f43a847118016173a382c4550819197e0cb85cf041b0e2c382865f15de2be41068d348cbf0e2c2e7800b0a7a29d422c865e86130c242aa465f8cbe1032382c7050aee2bd232bc24b0cad1c162bb8704832f065c2e785750e222b2c56c8adf0ada2bdc123862502ce25f40de8db28e231c442b6878e8e8714f457646dd8a7a2b720cbc7430dba065c3cbc53d15c91bbe1c586ef0735065e2e7853d071608343b6891d032e152c1c085348edb0e0c29a46dd8e86173c1c58ac515c21db432f8797040a1b742b1479795e22bbc56b87970b4a2b723cbcaf10ae217ac576476d8b9e2bbc2ba800b0ada1db23c8c25504791d662ab86531bad1d4653a863f19911d0e3a187590ea22b923acc7590e6e173c3c8838b15de173c3cb8d0d12fa00146a3838312391e5e57c8ad90aee2b7c3cac2c30ade2fe457b420d87aa083437747918ade15dc3c7c00b0f1b14f43b6cadd15da32dc53a4769874a155a3acc5730e851d4629e8ae08e871c1457a47378e222b2a398c49b18a6104460883768e5f0734018472d879e0dda157c2ab055d1cae6088c628e53091c0bdc16502f608ba38fc71f072d1c6e1d283768e2f0dd42a3854b086e3312389c54b1986151a101c185037a152c10185568e2314f456246c783e206f436347098a822baa383c9d10002246a382c53d15d5173e2e78aef0a822b4a2e7c53f0a7a2b3a2e4c5cf0b92322c2b043378ac20cdc2b147038a260faa380c261180e110463c42f588220bd237fc0c907d50a762a5829d0a91130e12c809e897b095c26184bc8df30d4460c438b95d214f4579419d84b606721c3c38b070d05461fb81508def09144fe415b82b604021a9c34b06a60b9a37ac30305cd1bce5778be3093e2f6a377c9d507b62bca376c3db06fd165e036803487cb07642cb431387a636fc189855687c30f841f246e78aae154c189c31300e9129612489fc87bf0e7c1d083df09491b9627184e9081d132e1ff84ca884f109c252463f8dca2d7431f8ad68dcb1b9421582c717491b9656e82c315e11b8e6a785fe8dc310c4207442b858a0b045bd43cd806610ac1e6455d8aba02821c3c38700651b7e54f89eb02562b722ccc3b90b3102160428c2506b2) (ReplayFast.packedGroup 6 0x13240b14405882201b400e801906ce02f43208036863b001407989b112ae0c745bd81c5188e0e943128dc7048e06145f086b90a910c764ab89b103f62f842b78bdd00da36a46d5823f14c202645e0883f068507066b384050f0103ce18e8b0f063a213418e80f3172207044cb8b910f7e2e840058a9f0d962e8a0e0c465173a0eac0e0836c88cb213c42641c1883620a2079c31d13d603cc00281c1173a15cc2b68b9f08ca265c276851789722b72232c0050fae24f20e0c1c101e50c762b684651076119458f831d05ea17d218ecb1d145e0fbc18e44658ada119428b85731405145e2328a05048e03cc392896902ce06f42ab8555079e175c66d89f688cb15b400287b10f1a03cc28b8837032e15cc276846504062eea41bc2c10ae62fe45ec45178ada145a3dfcc1f032a032c2f24517800a1ec40798837108e145c2c0c24702ce06f42aa85d702ca06142d385808a2f100c5de8203047e0fbc33981230f7e121c15584430a2e06ba423c40309db342c1e782fb07120ddc08984ec906f03cc3c68837032e0b0424e87ed98061fb2422cbf9177920de5e9800b156632dc5ea47ed97f2140a3d8c56d01e61ec44d68247135e327442247b1838a001465387d712a51e363c688370ae6280c183879b13ed1e3607987ed0ada2c742b98b1b0f1a1e6c589478d809220ec3c687b116251e360d3878c8fdb15b43f680f3108e15cc5ec82930caa2baa423c57308ca18944d547ed8ada001407981c1108e1fb4428879b0caa2b82428cbbd15da0d0c25f84110b3619cc2408c328fdb1fb412386250f3626823f6c95315da26b43f68644908f0b041498bdf1992140e0058ab68383069c024878c824301b444781ad00aa070428140f381e62d74090884d172221442b68ba108362e74626884690a32e44427c56d0f362e82090c0f3024221362b98b9e8dbf001449e412181e62d7409086df108f34ac56e46df973a1274278cba31b2e002c54f41218ada03cc5ae82ff1742002c54f86df1746116466f8d9718e202c42088491149602f404e83a109e20ef409046798cf210245d4841b17251646552879b153903ce0798b050b2220ee2b98b1a8b23164458c800b14fe08146748ac5093a1ebe6cb8b1e8b23275c2b982ff16362b140058a7f0256164458f40f38f5e20ec51f800b152203cc5bc484383f626b241dc7af0ada1a8c3d645bb883e16ea41cc1f1111d0a0e071800b050520d64d5897505ea26ba3d7c7af0ae620ea3d7c7af0ae6210c41a800b01322acc17a8bd4906b15cc42181fb106e002c1c88839106a12743d48c028f5f15cc3d7883b90762dd241ec4bf0be603ec28a835a9077002c54882f516f11ebe42187af001620ec55447af907a03ac41c82ff0f5d21160058974908707ec66348418f362dda41fc4110142027c08180bd006e0d9c00d483d83f6002c41a483b85ea2efa41ccd2b032d20de2b68a04906b15b455b4833800a2452418c00b139920be0058ab2905b2fac40e89b290572fb429e8bd6879b04c41e648298ada2e82413c53d17dd209629e8b8a904714f45f444b38cf20df460043e189660f82410c3cf18cd207e29e8ad8903b0b0c36d481b8a7a2f2240cc53d179d205e29e8b6e902b14f45d7481382861302408c2e706061be2407cbd309362f82406c53d148d202e29e8a98901314f45f348078a7a2fca402c1c518e91f2e3e5854a900702b42ab453b820214ec07d47ff83e2016a3d8c79b0f611fde1d083a3074a0ef41ea897f188e1ffc44745f5801629fa116c05f0681043e218822d021e04dc257860b0fed09ce13985f4900314ac29284c08fff07c467e468187b6113222dc53d13b102d6664827308b60aac34080b480b71a0402d445f8976044c22f80fb098e036c3c547fd8a7a2c523fdc53d15091fe61a0805d0f9d18763398595054218721f0c3e10745095612a8c188ab714f459444db877a10bc30543df89b6236a0e9c01303a50c861da83de82670eec6df8133098a0c841bb44db87861e640ef84db0ab51fde1cf844b05ca16623fac3e1076a0e7a0abc15704611fc60038a8c8fdf08144f347ed874a0162283c22f0a0e102218ec41f063a31c23ebc1c51ab6311c0f887d68fd3077c2ab42f584e6116417a84088fcb126c37d47e3883a359a361cd0d133109c6361827115150cee2b1833b0abd13460de84d08caf108432b47d584b600c23e9cb070e322c923e6c06902011f2e29485488f93091410f4229845215a2022c3fb00891f0612d81708e2f0794200412785ba030408482c9024d18ce30d81728a030b0c67886c7035d13fe161874c822f14ac08b448b86ca18ca238c7610e2d108e177837283f314040fc431387760c4a1a6c3490699052e152814a845b0ee421141e7891631aa086c15d045902a627f80a9021a11c20a7c14f03cd1dc6123820281e709cc63e405380a603ca392c1c5194d045e08b8d028c6b0b1c3b3430184ba009a14ec3550a9108b611683010e4a0a72319c6330c6a10745d6429d845a0a743568541000e00042e881870a7e1f0455c47058a821bba378c541071516de25b814301f50c062a08573071616dc0d581970ada1bc42a0830116f2173e0fd85ce86030c042e746f185821bc4355445588aa115c557468d8ac6194c2ab45b78356065c3b8868d093a15d42db87c88d1b15d434645b78e0a))))) (q (q (q (ReplayFast.packedGroup 6 0x1abc2b68b70821f16b454786bb16dd042e48880eb125d03f65b680eb152d03160958d8d1ac2115c24980c5016103ce29e896081e3115c6b0840d082212443bc80a081470e0c69b867506fd026e4ae8383178d024629e8906811f0f6c3b6405587b61c9a00bc005002e03cc02a8b05001629fc5878b210e322c7a02ac01700aa2c6c58789d71242023c04882051a6206ec0de82ab05ae08cc1188269047e060c05182a50246026c4bf81030b2d024610281bb055608c42b783ee80ab005c07980551632042c590408f802e03cc590805516322c3c4eb8ac5058a12840058c0314fd015600b892113ae2c3c02a8b1b011e1e2c2028b1f074a25fc0058a7f188e369c664408f802e03cc5908b0f158a002c53f86d5163d015600b8921161e002c53f80551626023c17a8b1e811f1d14517405594fe275c3fb84910f5d00fe248806d111e01541c98129006e040c07e401781e600fc0a88b5d011e043c00b8091000a044c005856f026e271c0de81ad02c607c40c283370305024601f82ad173a05444f580f3174a2b7425080f0802f043c01f808f1496001449e8091172215bc5d086a31a46108400b88b8812300fc0478005127a292c2b7800b0d462a7c048810305f5043e01f89eb02a22d7404788af01e62e944cb81c5021e021c15880e3000a24f409c8c4717220e9462d410f807e05445ae8997011e292c311810e855b00fc4f58151011e03cc15682b500162a7c17b84bb02261ec2180c3e306b50bde56e863f180612443cc42b1807e03cc0a882b0855b00fc0478a4b056a0ab4170c1bd0e410ad601f80f302a22d7404789eb132e0714158878b074a311c36f42b196ba265c31f86da855f16543e28672855b3154087c56f1741023e079803f173e27ac5d2815116ba023c5ce849b115622bc1cd840d07aa0f5c1ee8c530732104423684d5074a184c34883771722106c08785e305ee0b82078cb5d15ba18fc029408f82a2023c01f80f3000a27ac5ae8087173e22bc5d2893d055a2e4407880e30272265c0a7c3c30c5504e603681c51ab61b6c3128dc7188e00d40f981f7056a0a341d7814e81e32d745d28add0c7e127c6b386db01e2170420d8138855b27ac5ae8049132e071462383a5084505460798750811f03cc01f8b9f174a292c0a8808f173a126c6298da10732104438d8b90811f2d7436f8b9f011e064e3a28b90811f27ac5cf8049132e22ac457817500da356c36d8625038a371c00581f303ee1a6c01a8a9f0a86023c66f4151807e03cc5cf8ba502a22e74085c49b07360f54102810b055e06ea0a8c03f173e054424884f082a300fc5cf8a4b07420e946428dbf172103d60c18193138d00fe079803f141211944f082c3001627346648a06808b11043b086730602165201fc0f3007e0114232815101ea140402284650ade16045bb428380162a420a8cb7b11c223740ba800b157615bc0a88be105720ab41238cb7187e059c0b28667050e085c342415197f203862b78be0808b001407080f3007e119407a80450a022dd208fc1af0d8e06c2022c0e101e600fc232804501ea126c1cd83d5023e0b0c170411f98a6126c1cc84d5081a11b41cd83dd07ae05d430f8899147e198c0058a9105ea199a087c49b0b7a170418f85a107e10386079803f08ca011407040f582ea2f5c46388cb16e60b0c0d781b1037e070c0fb823104821934005866d0e322aca022c04501ea043c37b8b74821f091424d822f02ce05941cd8287042e0f5c1ee8d7b18a618a416182b10576105420c88990ca103d65ee895700162aec6658be2808b2f5c37b8b72807f03d42b78005007e0c740798049008a03841e18ce30f321424087842f098a139c614410f947e297c38c800b143d03865ee8a6100162aec17a8be2808b09143cc8491008a03846d089fd16e90386122835f046101165ee8da1178100fe00280f3063a0114087842b007e0114141800b023e044c07083f3047e048c3398c1901ae054208fc00b040a34c422481bb05560ba411883491a9e08fc0858c1907c6192c08f87408507002c5548bbf0f52332201fc28314b61af4698800b143e00fc2488d9714bd00fe01f83a0885709143d6428395c21eac575415188220a5421781510a5e3552087c10f1b560a0c162800b1b5208fc0e08ab50daa2f6a087cbdd178203ac0058aba81eb03cc18e878d01ea043c21583c30f16182c57647b181f6131c1ad442b800a03cc18e80f5021e0bac3c683c319c61e64248842b0c1610bc3d88bf90586168c51f47b187622dd2305c3b115ad10ae5768bd9177a10bc213c59b068504de1ac84811831043e07a80f3063a10ac3cc84910fd903d6686831c81c303840db4045877a182c07a83a10f1604dc0878045084d03d61de860b000a1ec41d08c2901ea34523d8c3bd0c1600141d08c290a1235923c6cbe10f1a2bc43d88bdd0f7f12ec3cc47b185d61e6c5e0478d83f610ac5fc44058f1612ec35e8d31007f00fc07d431d800a0c74202881d001625d438c89ae880b10144c588430ade36ac4b8800b1069101620280f30ea22dd43c6856f16ed1e361238bf9187e059400582ab0c7e09a40c284bb03061f341d1464183e217d61ea888e880b1194498830716ce1e6c5bb8203047e091451f85f5080a0d0a2fac18502be152462385d7874a1ae2232c2051a6206ec0de82ab0466) (q (ReplayFast.packedGroup 6 0x80c39089a680ff03c407383070022005c03f815705fa1b740f941f981ba271a0f9c9330b7234dc5218189874a18aa0abc30701e2055c36e8b6a82af005c008830701ce03c403f86dd0786338c3cc842f092208d4205407f8ee203d412381570dba187c4c480b100da059c1ea83d902ca2fe40de81c903960e7c0c482bb00fe303468b86d282af07ec5b840f583f624ba078c0f101ce005c183801101c607cc07a81571a6e0ca41d281f917e20b0c1188d7b073e10bc23f41f99a6e0e9420e839f09f210bc0058a2282af258c1e18ce3058610bc0ab40f5979a0b0c61a81af036235ec13481bd03e203d452b41f381e606040f98bf1103a26da0f9c0a909f2002c4bb418191f620744b140f3979a20744d140f18302005c008830701e607cc00b8011060e03c42328d3706520e94315861083e7257449a894b08a61d1448782af001610446b0891881e703cc0c0c465170903ce05180e301e202a4232898e81530e0c036801d1a6e062430783a500360e7c1ea857d111e0dfc19280a881e311945b640ef80162ab2073c3070022005c07380ef0caa091c312853d134a1e6c4dc40ef8caa19141d285f307aa0bfc12380ef1a6e02c6058898881df24bc3cd893281cf004432283a5060e005c073865501e6016469b89a281cf19141d282ff126a34dc5b640c5896a1e22058c88f045e05940f884c88147119449a4095927207ec4b14011816207cc0588017012a028c00889ed096615bc4f740a3812a15bc00b8095016203c4008c0110162028c00b8757058e31d436d81bd0a7a1c844ce40a38ada02560588017012a11aa04bc37d0819025604a80b1002e039c0588097012a005c062818117522e9c2d68b92812f025c04a80ee812f028c04ac0110162005c04a809712020c1c4f48d37074a343c4fa871d18e9025e04a80110162005c1838335012e1e641e1855703da0a3a04bc573055a07e40b38c7518aa08645cd899f0706025c19441f9837a07144ca87691a6d025e2088034812b02c400b8307012a27c404b89ee812b02c41838011002e07e45ca8941012a0e0c1b483a50652104401a89990f320b3c682811d051f0d3c2a9403580da071431280350f7a006a0fcc28f03f10ab64cd880517690a3e29e8b99043f16b45d941f992860bf449d4011816200440f9c2ed002d004600880b1021f11ac00b409799aa30bc4f440118162005c008810f012d06061ed8795070614d440a410f8ade03c62e680550ada1e9c5d840978162004404b801701e22d845af80550ae62d92078c7a716bd025e04b80ef8162005c073c5cd00aa15cc3ab40978162005c05180c5012e2e545d383831a8e1b0a04bc0970cf2115c0058c97189a2a82062c93f128625042d4893a814702c400b8815002e02c429e8bab07b612746268ca50729025e3d38ba8802300440588783002d0046008856d040a34c422481bb037a0ba40b18d4d0931004600885730ea10046183801701620cd400888150162005c04b879b1a62002c0de8a9d02ce08fc0784097802e2e5c051845700161642008c095172e29240088b94812b122c194401198e2168c20f824b11720df404b809501ce004402b40b1802e02c4062853d13a903160588465002e031423c80ef0ade11e407782c102ea15b435585050426043c50b8a0b13a61c9c29e81f90b85043e1608231096608fc12289c503822842077c2c10526043c50640c5818a15bc06280b108ca005c23c856d01de147c07581518a7a04de00589ce81df03bc18389f881df0b04118823f048a03bc4ff81c1138103be1dd853d18ce272a062c01708ca02c423c8293084902c6062856f002e11940588197018a03bc160810f0ada202416082310466090c085849f18da1e046e285c303e60602085c53d17d903be0cb856d02160154077410b96fa2e0c16287c9043e290411f81c0818b005c058819708ca031408582c10526208c087c1b10d8e1412085c10b0ae6091c0b28185187e09a410f8b830306002c0f8862d1535042e5bf80550ae62e3207ecb7f170a023c49a40c5802e02c40cb8465018a0a4c41387a7104503be3d38b88818b03141238c3f02ca09a40058185030607c42ec87a715261aec5c040c596fe1e9c5c240b1816215bc07780c50162005c07e87710a7a2bda07ec30715c60ec42b98ae681df0314232881f002d03160588017018a03bc07e856f07060b0414982310a0a09140af853d003e29aa07ec56f052614f41838bca81df15bc149800b123209cc4b040c5802e02c423280fd0ade031469b83a5001603bc123871d02cd03f62b78573060e2db42ef8bf881df2a5c1398b8a818b15bc49a8bf90ae60a3a058c0170162031429e8af4818b02c41838017018a002c3cb853d09f229da062c53d123902c6183801708ca002c05880c5058203bc07e83831a6e0e94118824507420e7c282849107aa057c601837f003e180207ecaab04e62f22077c91704e6257a062c93316d62a5469b812b074a0e841cf849107aa03bc2be810318522632058c00b01fa0a4c1608231048a031405880eb070614f4282815f003e2892058c0b10a7a2aba058c2c1046208fc09586bb08ae35840588411017a027c27e40c584620914120823f02160314075890b038214f42b68ac0818b0314489410b929603ac48c40fd8016042c08780fd026e03ac4054137951e) (ReplayFast.packedGroup 6 0x2c542418b8a7a13e40c4c005124d060600b8011025e156c00587fb040a06ec002800b089203ac29e8acb124e0b5c2d68cbd165a065401840f38ae6005c00880a901e504be00b801101521ff207ec00b14f903ce3fe855b0ada001429e89270b5a2cb2054c00500160c1c09780a9002e004407e818b029a15bc30b83a501e5053659387d3150103f6183812f0152005c00881970ade1d4407e86170c6e0e942508c5b165e28cc3038b0c825f15cc05440fd964a09cc54040f5925204d449140a98022005c2ad80f50092005c008853d164a0f6c1cb83a5001602a454240f5802203d407e812f124a260400b83db0722223c0f885630ac2144c37f412f802e0f6c008853d021f34d459840fd802e03d41ed8391002203f44928981111e07c46eb85630ac20f1438140fd802e03d41ed80fd072e0e9420340fd802e0e4469587a7032d03d600b8011060e1d4a078c2490b7503be09783a107460f8c06d4011800a0042047c3db0d9e185a01ac3cf01e5004601a810f006a005c078801107b6023c3ca844d0669023e00b80350a7a2ebc00b803501de004407a808f07b603f207ac0ef002e00d419a856d01e903be07880350f2a005a008c0110ade00d400b85cd01e200d400b8795066a205429e84f90299004607880350022005c19a81810b9a03bc3ca4181802e00d407883350f2a03d640a853d043d03c6078856f002e060401a80f481fb03f44a040f580162054085853d154d03c600b80f10302062407a8c5a831708140dd85611b360b5c2d54189830200d400b83db0eee14f438f8c5514a1060600b8035060e1732078c0f10af105860ff833701b9055e2ab85551a2e13bc18a86f8829b002c553410b8c2e0e9405440fd9a6a251a078c01701e2004469584ed080e03d61d2861681e300d400880170af215442e640e786c61662058c51b006102461c4848c80b70e0c29a8d3706fa1f6201ac0350ade024402d8035002e15b429e8a150a7a026c50e40918122016c01a8011002e11dc2b6853d143a20744b78ce3078610bc2ab89cb037a30b2048c05b002e119423c407f8206058202dc0350ade005c008803500fe0244058805b0a7a14045f940b18ada00d202dc56d07b60e6c24d8497072e0e942bd805b0d9e039c46280b100162ac2073cc670152002c51340b188ae05346b0837b0dd902a622b8d6106e21bb2048c07f002e00d40088091015215b429e8bc917e6257c40e82c3065208c44dc8d7b082208fc3398a68815315b4054853d02160b0c1188d7b035e057c5e28a6512b6007e1c1801e815315b429e80a9103a0b0c61a8d7b035e09a40de80b10aae0e941e18d3711f902c652c81f9134902a629e80e31032259469b80a90c1e0e944df862b14dd024600b807f006a15b4183853d1056207416189b51af62084532407f802e00d403f84650ada17541ed853d0736126c5c7407f802e01fc04840958a460d6a03fc017002211942ea80e30a7a24dc03f899100922dbc3078d370312291a03fc0a9060e2dba01ac07f006a005c21280950ae614f41d88a1c80ff005c03f801101ce005c008803500fe02c41ed805b072e0e9429e80f10a7a0f6c1cb83a500b615cc5e5844d0302243c217868c81e3316c535405b848a0e6c0b3849104620aac0d4805a8163005c03f801101ce005c232882480ff02c401a807f002e03c45fc82c30a7a15cc5f640f1806a01fc008857317d60b0c61a882d035e08c413481bd03f20872058c07f002e0246232877c806b005c00880350122147c212824702ce059411786250a7a06f40c28269030625bc0ff89c70ad2040c3d189ca8137126c29b837d0735024601a80170122025629e824702ca08bc0c282690fde060a048c46513c900d60488017002200d41ed80b107360e5c29e8bcb074e1b3c04d88ef11d6080c376836b048a078a01ac017002201fc0488095006a091c29e8203178900d65e18be512b20ca41c184110a3200d430e89b2812b02541ed80b108ca03f45b6409582ea0254123816702ca08bc10b828717f20c6417980f501e21b745be40f18b5a03c207ac6dd16d103c63f587e703150246048801700fe004407882470c4a14f407384ed136903c6048801700fe0044276882307b60e5c1d280f101e7303c1bb40f187b60e5c1d281a7080d024604880170022039c03f80170efa1b7404840e787b602c65fc82ab048e08bc1348165030a0e6c24887ff030502562328b7e8123004400b807f012211945c28b7f026a2e32048cd2b104901fe0088017060e01fc04a85c5097602441c180e6812b1efc04a824709760594117818504d22fe40c1800b0556040426384d2812b02542b9818101de03ca051c1b30201025605180b1012a10140778746812b15cc077809481cf137c1d04095848e05d404a81fb0c3e23dc3f0816702ca08bc0e481cb050e2fe415d818a8163028c25d80b1080a205a058c24701ea1b7405883d50745028e07380a301df34dc1d2878a81cf12ec5e580b501dd01fe1838011002e01fc07380f102ae07cc10c8a17103a329c170896a843316b41d8890883e727fc40e8ca705c2259a0abca1b13f620744b68a130786338c1a1842f043503c632283a501e217143cd8d37120503c632283a5120a34dc4fd40e788ca278c47f89e50b5a277a03fc30701ce03c403f82470c4a059c0de8bf90586))) (q (ReplayFast.packedGroup 6 0x6c50140158022005400d8055002e01240298be7000a257c1c183691a8e0e944dc85570aa607b42b885ef0a4614b41f5833a80af01ec1a040558a7a014e00d8111002215c400d80110092005400b805317ba01545ba863515d600144a880a517b2195c52d806f02ae0374089805707da03e42af80690ac1015e0f6823905aa19cc1e4889b181d01565ee820501da065c347876680a7006c00a8bd08037014c00d815100aa014c00d84570a7a005c29b8a1c80ab006c00a8a0f0a7a014e029801b1061014e00d8a07002a006c00b8a010e16282200dc04900a6023c00a801b00a6004402482fd0ae22fa2029c0110092005400d805300ae005c02a8be309361b6462986fb1b42065c208841b135e297c339825917bd015e029801b009200540088b7901da065c2d480fc80a7006c00a8bd4803714f402480150022005c02b801b105e014c0058571156e18546a98c83074a25d42ab81ed0aa617bc03a84f30129014e005874b00a603ca00dc0110092005400d80170506015e2b88056803714f4024801500221af41028575001603b40cb80c701622acc3a588331802313415e8c890822185420e83670036287c05e84c28163365c2ba874e80af1b2c4078d96802b02d400a8a150a7a280a00ac0b500ae03d400280a50022012405a801500ae15d40d3857117e6257c5f781610cae29a40ab81bd18ea2bd40a7814c80af14f405a800b156a001405280b50022012400a857512a215c45ec865714b6015c0588aeb029e037606e81a702ae04cc0f740b1814a2f7463a81bd02ad015e2ba8571034e01ba00ac011016a00540588b86802b004402480b50a7a2dd4102800b01da34c40dd8005156a2bac0de82ab12a204ac601849107460e840b183d5074a015c00a83688223002c55a40b5816a0124008853d05fa04d40058110826b188429e8571000a13e44b041118ae22afa085c53d158102d602480b5002215c43cd8a04816b005c02480b50022042c3cd85710a05042e08585710f361b640528bdf15da365c66f849102220c041d14111883a234c2cd80050226254c09c89ac82171e6c08840b5802e012400880b50506002c0768abb14ea359c2b88614816b004408580b5026a1b2c2b88b76826b03b4365857115d904be3cd8bde8213339408480690745042e3cd80fd8ae22f7a05ac459081a1b2c24f811080ab002c55c40498092015440d80550092171402480b500aa005c29e8bc5026a2f3a076c20519c902d602a80491036015402485c500aa0124008857501fa004407680b5000a14f45b7894d00161154206849107460e841f183a506b6016408989a4816b14f45e78ae516de1b6405a40fd8ae214f452c8bcb083e092c0b28583030a169a076c2050016339429e8bcf15ca133c55740b580162aba02ac0050022012407685750a3e042c02a8307002215c405285d50a7a2fcc5f38bef0c6a065c0b080351372071462a8a6902ae0c440f780fd0169042e29e80f580162af202ac011040a15d407a8ce5032e147c2ba880900aa201a076c049060e03b4008853d141e15d450e849b1b1a04da076c04901da0c1c00881950ae215d429e80350352042c2b88575006a002c0978978835304bc4da4195860e00442ba853d170204d45c7418b84d2327a076c0b10021012607689f70022280c0c589e10aea28240248a010936281c6cb88308093281c2b88049140a25a441881c5000a029422c8c550c4a102436d89c3047e1044155809f06c60a6c11e418b8022280c2ba8a09140e08140058ce5139a16744e840ed802e03b45dd8bdd0022001400580b1156a2dd42b88161060e2f645e8863515d613b44d581c518aa296c0ab831103de0c1418580fd04790606286814882670c14185823c81fb09dc11b8c1881db005c00880ed1782002c5df8aa908b200144a4813316ce03f45708d970922126c5dc83a1074615c41d283e3177a01641ad8c711342044c52a4133840a33940dd8ae105562eda076c00b01d9047e25c8196822315c45f040ed800a004418380b10222047c02980ed026604bc4ba414d862207bc1a8825481db004400280ed026715c427640ed81da04be36d8d5b0c4a0aac0f8823f066e08f208fcbe31576255c22c840908220ddc1d28059079e26c2088c11116f502c6102844903760b4c11d80dd016103b64d4870b135d014e0cb874b058e014c076411196f22dcc3858a9081fb127c6cb86d916f103d6008820519ca04ca079cbe31b2e2aea076cbd51b2e2aca037c06f066d02d6165879081530b1c24f86b70819005e2ba8011802e00443b980170022116c00880f301ea02a405a80170016001409780ed01fa0b0c08f814c81fb2c1c340891e81db2c9c34089288153005c00880b501da1e2c1d280a9000a1ff469b84f681db03d405a80f30152005c00880fd001600140768acb15862b3438c8a7081db19dc0c58233046209a4142856f030231d463685bf05f207c40c181850ff631b40fb8c7504261c64095889d10ee2cb449380ed092a19243038383003a04420c5ca8719922cc20c0cb0b0daa29ea07ecb1716062c5438c80fc81eb03cc3a840b5802e00440c080f301ea2c8c1ed839b001612445638a83016a2ca207ac0170022060409780f3000a03d41c1833d0ea5060600b8011025e03cc0c0818b16562c240058a830e322ca20c5c18b0a7a) (q (ReplayFast.packedGroup 6 0x2440648ba302da1ab460381bd0a8214fc55c800702c1076e5038007157103262a0853f1746024409880c9039715043a682c30f362f82064c0910a822102029c0530eb90246048857101221cec06441c98a8214fc0cac1a717c50326064853f170e2ebc09881a717e503260e580910072032429f81950936069c5cc86fb1339065629f8261180e06f409889bf0a8207240ca40c98192072e34380910a7e301c0de813117da17745d54091812206a409881eb0e1e17bc2aa41b582262ffc34541a984be30f20cec1eb1a2e35ca048c091033206a40da819d067d07261d5863c836b15740d4c19902621edc0d481b50bd61a220dac53f137d06a63db81990122067612b8173037a0eac12b863c819306643c787e5026203220ccc0390e0902460988091033206745da8bad17521f944cd419d8a8206640488b9f0262106c5ce866b18a6267a0ccc091026215040cc819d0352069c5f841a997a626b409883ab11022f820cec0910a8206640ce813117ba069e1618c3502fa06c20cec131083606743358c53136106764d4841b06da06741d683af184614fc34b840b185e180c27a846f034e09bc61a87630945069e425869e833b029420d836d075a0ebc29f8697081630bc30184f508de231c34f4199826206645ba813116e619ac2f5899283332e345c28b7f0fca263a048c0390a822e442a08039177a066401c8bbb032a0b0c04880391771066601c8b66832b00e40988bc083131e4c60c41318ae604c20b2c031009e05560a087ce829f1a540cc819d0061053623d84428263053434a80ed026105362b6814d0a820e2c29f814f0072150409786ee829f03b401c8175029e054c683859f0b6615242a381a107f20e3a0a9c0ad0bb608420a6c0ed029a17ec056816f02e6066c30d414f8ac2047c2b185fb07d60fdc401414d8ac2014e076820f040202b431940398072014c086813881bf148c06f4053807203b402986950263054c01882d9002606d2029c039011a36d4058815500a619642a080390d5a05d429f857f140e25542fc81f50bea157a08bcc2315dd037e29283e081b3001c08985b7012a000409680d8812b0f1c231408d8162055402985f907d2157a044c0ad0cc102161dd8088807300e4218809518b60dd41fe8085029a001c00080d9011a096c12f83cd029e1ad206cc59501b219ca046cc5b02e6192c5fb4085807210c404a837518b60ff40ca814d015615bc0988085011a02c406f408d88620dd462d83fd0aee001c08b8053028612c40ad8101081e0cb4046806a829b053401c4095812a15dc01c4095807210c439681a7007202540b2832702620e14058803301be050c258800702b60d240c440df8862112c092800701bd069e0008094824b0d442258125054202820cac039086232d20b2c0390aee05920c4c56f08620c341728c1482cb00e404a8007064e0e142188377026208240b286e50dc2014c27281778a16159a0b2c50f08d1053619383850162014c21883770d521b845fa8068812b00e400d8431196a15bc29f854112aa2f7c4248ba2807300e404a87b5007202540a6857882a7073c2ed409581320252087c2d70246034c01840958de21edc2a0809518ce0e94440810e823f158c2898560812b150404a40b982aa014a04ac38b007202542bc40b582ea003204ac5410a7e2f5404a853f02ea2f8c05a800d0412339408f40958a7e15045ea84b9032e339416e820703fa06e429c8051006219a405c81588073054c356809502ca04e401c81f10af220840bb81b10a7e15041618ba282ef15040bc89b0812b05940ba81550162014c2bc8441104232d404a85130ac2136407e85490b0e36e42aa40959a0e158c03980fd01290596356854102ca0e342384165827205942e88175030e371c2bf41658ae200d20b0cca1140d055e657895482a7054c0b081570af1058632c80ed1b6a02c412b8173183207a4056812505aa08f4199833682ab0f140aa40f581da095c07a8173047a09f4056415382a6055e3b0879f0a8a1c020a9c57901da095c0b981e9015a09f411e832d01ea33642b0415180aa0dcc1bb83850259053e10785fd0ac1032629f8b8e8123126c1a240398162158c2b083e90192024401c414d8d2a095c0b981cf018205c4341814b00620b4c11e8333037503d612b82d501e904e60ba853f002a2c7a09bc3b907660e1c13641358a822f62099c013095206ec0e7812b85ae00c2088c53f0a822f8a087c53f17c50416115827081fb004411040f581da0412079c0c715f903b60cf87c081bb054c00840c78012004205ecd0b079e044c0218717111102d624d872a81630f2c21e8376812b1dbc2a4406f80ea01ba047c2cd03b501ee134806d111e15f40bb81290ef6006203ac3e30a92152c24482df076a1c34352406f87460cec034c50b0abd01561d983b900a704b41b180328093158c2b083e30dc5006e0088017802a1fcc57d40158a821dd2008c011002e006a008c0150092005c58d80110aee00542ad8049802200540248b1f162a15c459685ad0311012629e84030022006c00a800b14fe2c4c36585711639006e00a801b13b214f44eb401b802a006c2ad8b1a80370054008801b163e0c1c59283db0aea043a00dc3070a7a0054008857516422c6424d8d97001614f453f40178aee004200ac0110aee006c00a851f002a) (ReplayFast.packedGroup 6 0x159211ec573023619cc18581b50b2a044c00080030042010c5fa8173069a039411ac56b0f9d0396072856482e70b9c0c0411b8aee08d40b980990236044c67183c3008618ac0118074813300e404c81d2847719cc21d8122846f02dc089834102d601742b48c15069618ba11ac23502460e442bb8575042e0b2c11b82d500620a942b8829c84730f3c02142378aee0e4411a811b0ae2048c1aa821b0ce60dbc0898237008208942a64237843619cc1ac8123090e044c0108223183202dc07d84e50ac508d61c885770aea08e410b422198a62cea10fc52b0a4a13041ad421d82920004680421b8226010c1138888843303c4356411b822615d42b8821704720b543398123090e110c291852d09c213a408d8cad0085085e089868b0f9e1434260852b09c2138c2ca8043016e0084680417382e6031a109c6730b2a0a842b782af1842083e18187f884131e6c0c4420784620a2c117416b80420d02009c1b703720b34009411d823a0d441a380b304be04cc0b540cd855e044c3398595068e0c0c13380cd030105ce089825702e2048c0b982a501660b54195823c830303fc0c080f8840b09fc0e686a0840708c45c842018eea2bea0c6ccc116a902b660e80ad031a05ba0d3c1a701e107fe0d481b483d30afc4ed41dd807e043400d40698d3201a426241d396a614f45a441158bd207a412f8115062d068e12686c50f41029e0638d31040a029c0dd406f8092030c0d1806e8187081c0e981dd018606e20fec5211af506ae01f81aa8383091c0e041f9832207ca0c6c18d015a32520fac1910ada07ce2a48d590f95076e65a838d0a8e121438941d9832205c42a585491ab2162429441d58a8200fc08687f28397155427785568393047c67d41c7845603c20e0cd9d1b79068629e8b42833f106c0cd419d848a10741188c830556236c4c1419b8f4a2d320ccc6b31689065651b85a3169906265ab853d169904c65a8853d16b104be37d89ac81e31c242a080f1026207042b8853f025d04c6078854101ce15c43db853f021a06640c4813117c1062634b8c2f083611bc629840b06da237424b82908273044c22f84bb0f6104d602e80790d2603ea078c1350ce204d4078854102720c1c5ce4139807e03c400d81350a8204345d2813902622e7a09cc56f0a8204d401f80f1003604e40868ca1038a00d44cb4139826a03c436641358e0a04d401f80f100361f0c2a0813882fb15c4189413983ea14fc6ad82eb135d04d638280f10a8215dc3db803f003614fc08681d517b504c669a83d5026103c6078870482631a341d28880824311f4354846081e3042407380f10de219ec08685410a7e2f8c3988bd4821315dc38440f182ea05e42bf40e7807e04e2061c1fd061103061d980c301cd00fe055803f0a82066c29f856d0261014e2578788807f02ac35680530e92066c060803f0a8214fc2f8810900a605d409a857f11aa2f7c46c8bdb03120f9c1248955140e31840fa8ca101e208c411781c7057209ac0904135826a066c0608541007e072c27f8bdc826b066c2a0803f06260d7c3138bbc8183066c02987490ae6150429f8111094a2f7a01fc135007e030402981091ae601c40cf86fc826b014c3a4819b0a8214fc5ef8249000e318455c41338046010201fc03f0d59045e0998b7a807f1edc0ce853f0a8204d401f80530212062201fc5850a8214fc02989550ae6297c5ef8bdb022e09243a685a318c208bc155819502fa00fa0cec53f0a82072409a419b8a8214fc09acba3021315d4084412783361f2a084c571026a067433e81090a8214fc2bb86f10de60682084c127021106860d081cf8b462f7a093c2dd1b79042616481271b5a33940e783390062174c3348279192212d408441ad8a620e14302419d8d5a06740d0c0530e9106760e0819d0e8a06740d082eb0e0906862b881ad0342076c3e541ad83b205cc0de81af055606b411e81f1066d078e1b98c4506ed0766029874900a6076411c824f04a608fc0ba81e3006207cc0ba853f0a8215fc5df8aef0cb62f7a0f9c755028204f400641e3833635ba0ecc313033b15c409ac19d026a07643db805303c607cc353841b19061eca0f9c41d03e61cd464189bc83e7107417e8133190626c20f1c053186e078c2a08bbc83c7107c2a08c53178104d60ce85770aba014c2bb86d10aee076409a85770a822eec39989aa83b7093c0cf817083b31edc0e081d58a8214fc3988be2838315040ccc5770715020626881ae8053000c0d08c5f19ae0e346318cb5010200a20cac53f03b506262b681a119ae34ec13282a30a9105861dd866f06ee11142f383d282a7158c683815306b20842099c49b0b4502d61d184b50675014e0298577016903060d080708123024409940b58a8214fc5d180b50182001c2a0853f1b7a0aac0b04131832a1ab2060c0b50262001c35685410a7e03020b0c3d1157102d605a80530ade04c4064c1d90dd102d63848131016a1ab2060cab90e2a2f8a05ac5410a7e281c2a0853f0dd62f8a029c05316220302029c0c1016a014a060c1610de102d612b868301821a5405a84bd0191058602981310a7e15045f18ba301da1a540998aef02970b1464781c08193062426b40b584b6052c0b8409183aa1cf2029c0c901222c443568053016a150429f8257000e281c50c817281931bc40cc85410a7e)))) (q (q (ReplayFast.packedGroup 6 0x1e4680804308860fdc12e805100d5013e089804101f60034000811b0f9e204425685b70046031c016860d0616013c01940418002044c0208061011d01060a18025005a044c020821d0066025403c8443008609741fb80510ac501060208023018e046c000802d0c1a0c2c027c0cb0ada0a8c157804d8906153a020c143004a046c016830b001a06d4260806719c500b6000800d0236044c3398323005a10fc0038c1906a215b417387cf0176050c3fa402d800e0004012811303da00b40308710805b19cc006811b0226010c03c802d025a01742db82e70f9d00b608980430ce60094191844309c2017407d4023801a046c0898023000200b434580fb028204ec408804103c202cc619825b0246306c0b84041805a1a2c089802301f605040068001023604ec40882d101b200944448cbf180e0184018825b047500b60328023007e12440168889074a0024026402d805a14343e782ab096e14940328023000200fc0068025022606f4004800703a6340420881af04422cda016c0230002044c016852b09c2001c680402d805a2224011806300ee01040328025098200cc191825b009e0554059402d8046018c03b806500020094271802d098206a469f816480c7044c03140418046000401281130a5a14c404a80790086001c1fb8d010082110c0918c1b0f3d0196011811300fa12d403283b708c5019603e84ab00ca00cc12f832280fb008c006811b022603ec0ff80670be5019601184ab0066358c0118323097e009412d852f008201dc02f805d046a00c2020c1130082008c12d80b302820d34035406383d60102011c1eb0045015e242854c8047015c1a0802302dd015e08981eb00e208a41a0404d8732074a006c02502260034026805700c610f403e87cf01f60b8c16b84c10a4e0244026807d022603ec2488039001a031c0e98c11022601f407d800d009a018c21e80250f9e0b8c260850b0a12149c02b80471a0a000c032407d809a018c22080570236044c03e8003001602dc09f8123025a11441e381d703a21834610804308020392048cc090a66053c39c407d80ae1cdc031804d0882009408d857880cb015c012800d0e6e047410b4063809a165433982a100c6079c1ba40638b2a19cc15087cf059a0b5c3974057809a003401281130002001c02b806501f6018c400843d1a0101960068025009a015c10b82cd000e011408980950236050c02e812d18120aba031c063004a015c006811301f61304284817680c700340128057042e06cc116405799d20b8c03287ce809b33cc03e81230b2a003408d811300ae013405d82cd05ae018c29584e909c210fc444821b01f6182401882a30121018e006807d0b2a013405d82d7059a048c012811303be0d0465f803119da09740318443100203ea047c05d008501360ef802500fa048c08980570b2a1634006804d043e110c12e801280af01f40918595009a003401281130002023c10b82d701a2087c221825d0062074402b40d18a4613841ad407d801a009403e800102d6034c3a1808f0256085a03ec1df00f9024602681130122340205dc0250d161f3c270881281230174021889b0a9d01f61a0888919da017c26540618a5613a4680404d83be000c1a0888919da001c265400d804a044c026800d0d1603ec1d083a31b6e0cbc16683bd078214540198ac90292342411d823f039a15a409e81bd02ce006a006c00d01ee236a008c77f0245003625a84ab004a046c0898159001a000c31584db01b6342421a80d1047602ec14b809104c500360268061036e075c008800d0f9e056403081b703a201340eb801b037a1dfc08740618f9e0b5c1558159096a013408d811303660d044448223074a0ef406d84cb006210d400280d5021e08fc1518061091e15041014061891e08c459e404d88e600940898001000e18ac026852f00c21f3c360805f03660102030c065028e06ea012c113004a12ec09c804d81f6019c1d14025822601842168429004a04d4021804d028603a2026c11300c210b42148025026a010c02080070002046c3e7876b01f6139403581b3065a2042012c061085210b408d81130ae6056c012804d0086008403e812300660c2c258868b01f606d40838515023b06cc2b3404d804a0184214811d03be15cc08d804d060a302a026c04d0d150476214811301f6013625880e8804b01340ad8061086610a4216811b02260d040b580cd02660094091803309621a2c181826301cb0a8c2a6404d82b6044c026813302dd01360ad811d000615cc0308433085210b408d811303ae07fc0b984b1006601f402186b1009a084c3e784d301ca18ec091415b82d2056c030413d816e04f43ea812282570744095415b801a15cc214811b02b6077c0f681b5096203a42178183027a1f3c109c3310abd060e2ff855e82b715cc08d83411112271c26580e9069633b4258813f02b505a60088005015a07ac1a589c6819b0d041ff888880c3046c03082130ade0332030c67d0ce6165415085730236044c0b4834102d608dc3e786f506620d2c1a6856900c2159a0b4c6730b2a0a8411e81690012001c154860d004e15320b4c6730b2a0a84089824d002205a4059832b069a060a126c23d0ae6046c339830b036a129c25884910b2a0a84089800d016e03443e7856f00660b9c2668331055e00fc0e986bf07f6) (q (ReplayFast.packedGroup 6 0x2d42027c00d009d0196201805080c3008c027c061159d00d601a8b4b05d6013c0e94063959e008c5a840358ade15cc01a404f80c6013c567800d0046065424d8b5080c70f3c396856d0b1615c45a88559167e06f40ef85dd1669018602681d300bf017c0278b4480bf127415e8c01074a0e9c1d485a9169a220c443840b081a104c27d819b0c9e197402f845d01d615c459f405f81521fa459a404d809a2d2c175805f168901362f88afb0ade06241ef8b350526013202fc3c301c6100c3cd8b4d00a315b41fa851c809f0bac25c81d2809b15dc59f40458b460622020c1d500820112023c03f01e22c02022c04d008a15b40c486b305fa14f42b98b54808b008c020c1f5018d008e0268575168a013c57d8573169601044c1802303d6011451b86d70f0901062b98b4b009e2bec0268b450ada0624023841b01562cd40208c8303a5013e02785731695013e0268b450b6a013c0e98645074a067c1b6404f809a2d140278b3519e633dc4c181bd0756119c32f8a36809f16d40cd804d168a106c6418983001a28dc64283a50eb10136028804f0aea01340638b3f00be014402680c70ae615b40c4804f048e2d3c5a58061146e107c2834061809e014402680c70ada076c495800d016202e404689830bf2047c0f486410abd017e028804f009a01760638afa80a3043402687f3009f150402680c7008601340638573031a15d402680c70342013c2b9804d018e15ec12380510a7a076c2768167130e06f43928cf71671014602680c700a214f404686191475015e0ed892c80a314f43f8404f809a031c2b9801b01e615b40468189145a18640038a78809b15cc02680b101da02e425b804f022a02240a28100809f0b4416d8088809b15b402683a503b200fc2a881d30aea0624023804f00a2001c140853d18e228ea028c61703d1013e5a08a39049208bc0828397000e0f6c0f4404d86ee15b40f184eb0aa5011e01f85751696011651b8045168a32141d2864503a6119c4c1807103d635cc14f8119008d01160c48a37083e100c2a88db50156260c5a78cdf151219640d68007125607a40a983eb07aa20e408f404180822d443cd80438ada0622020c4ff167e15c40c48b4f0d9603d4544403d9ac607a2019c93d01022a7a018c5ed041900b60e980f116e5009651b8245167d008605f8092802303c459f400d823600340088341019a00b40108025024600f40b587cf06a6020c0188349008100c60128011024605ac1a08113007a033408d800d005a1f3c1a98083000e2042012c021005a004406688890682003408d804d09c600cc28687cf04a21bd41a5802502d601040414025823600b400880211112013406684e30066003428687cf0046094418182630b1e1652010c02d002222240118025023614ac2928323009a20041de804500421f3c0218595087212040188ac9138d010e01087cf0022010c1914021808a00b400883230682008c006811b04a20c0c37a8263069610e44e380210b2901161918045009b00b4006811b0d160c0c0da40458646009408d8011005a22241a0800d0a5e1fe402f856b0de900b601180c700220334444802d09c612dc0198323008a00040898cbf0f7201341ab8056809b008c08d8011019a222401684e3096e00cc2b680450646083c1574045802222241d28023018e00b425f81dd1946074a016c11301f600f434582d1002200b402280230022222401e811b08820dbc131829f01c900f600880cd11120d043398123064613a40b58033028604fc0418359182900b608980fb002200b401e80458b2a010e1508236807b1a2c16d82d1022603ec0088023023600f42f28262807b004444484e9004a0d6412e89c708861494564402d822603ec008805d06810046006811b00220d1c016868b05b606d2016c02d0a1a1f3c1558023001a00f2020c00118b900f60de803d018e06bc5fe403d835e1ab2016c113005a14ac29684e109c616540218021022634040038d04805b00b40088347009e0b6c3e78141017a15b4018c349068e008c012811b04c608ea016c02300220d2408d81130f320f0c67184ab096a010c21783fb004200cc2ca812308723082008c00d0236044c016803103020c14173883d002200f408982390062044c016811b004a003401180c703020c1417381dd00220e940e9839909220d6c292852303ca15b42218c328023010401680230226006c0de80431a0a00840084041805a008c063811b022600c40c08305001a0b9c0ee852706b612442e584bf03a60e641d28552806300b400180410062099c02840318006008c0168025018e044c030860d0062033c151825d0b2a02f42c6804d088500c601180c700c20104006802d00e6046c08982630062342410d813f0006044c02280330b1a02dc2ca404f801a009408d804e80c30104028c0b70245013e26081b48083003401180c7005a01cc08d81130f9e03ec18282e7095a12dc02081230646033c0198031043601161fb85628083044c07d811b0f9e0c1400682e7095a00b40128041019e0a5c12e8595017a0532020c02d0046031c08d87cf060a003417381dd022603ec25f81d3092200c411386be805b001c016830b0002008c006811b022601043e788110b6e013c04a8045025a0aba027c113008203ec006800102361f3c40884ad004a00b402780010a62) (ReplayFast.packedGroup 6 0x20c04e8077000e15bc023800f010615cc029804f00ca1f2a023c0170106027403b80030ba224aa00bc047013e011c05380170ae600fc09884ff017d011e0538053008e020c0d040b583f2031a053c5410ae605740638131014e14f45a182c30ade2fe40c440a782ba029a050c13109fe2cd204fc00b00ed01c60c88070811f0764063407780ee020e06381910ade07ca03cc7dd0ca634e203bc07700f202d404f8077014202ec041808f017a05e44bd863112d102f60478083007e08ac05e800d18c215bc35140bd8e0e164c123856f15d902ee01f8053160a006c42984bb01062b12050c54100ef02ec029879d0176028403b857302620b0c29e8bf915fd028605080be817702d40298b3501760b0c06140bb8ae62d4204fc0b50176027c05e80c115f6308c56780410fa1030e6648b4e818302f405d80b50ade062465b8b4e817b02d4137803f013e02ec61a80bd056e15cc59040bd807e0384086856f1639027e04f80bb8ade02f405d803f017f014c3ce40bd817600fc05040bb802a15040c4853d17f202ec14982c3032e010409840bb80a62ce205ac0b500a6202c05d80b509fe15cc08540a189fe028205dc0b5018e15043b240b580a62a4455c853f1512031c0c885e10ae62aea055c53d168e28ec020811f067630ec238409f80a6027a053c053018e1e72050c5730261027e2888b34813b014c04bc01116b902060d38be280f3014c35640618b922ada029c0250a8214fc01f8b1f00c200942a0805300f2000414481bd0a7e055a03cc57713d501860128541007e1fcc02980250a8214fc03081c1140d018601285410a7e15bc5ef405380a6042401240538ade009401f80810a82173a022c7b7004b029c0228025007715b4098402580a600940e9809b0075014e029818c808b014c0c680450156005401d4045808a15d40c4809f0075011601d802503a604c424d8097004a074c69a81308077011451b803b015615c457d8dab167d011601d8053169600940e98079168a01841d580451305018601281d300c22b3c02982bd1695018603c8b45001a018203cc053169600ec63383a50af600940e98881033500ee0298b4b004a074c0c48079130619ac5a2803b074a02740208131093632ca04ec05316962b3c01281d3031201e44c1866b09722d1201dc02503a6014c5a5803b057a2b3a01dc0531696062403c8983016a107c51b8411017633dc1718ce9007603e404e80a106721b2205dc02503a6014c05d8b4a816b00940e98053169602d405dc881026102d60298b4b004a074c15e8acf00f2260c67b82e30076333c07f403b837a040c01d40798312014c5a5802503a601e45a280b5159e008c05bc041093604c205ac5a903a501e60298b4b031200940e98079167e15d4098849b0b4628dc00684b9159d01e60c4867d03f62bea029c57700a62cfc03c80ab15f501864c1802500c1027e29e81fb1685014e2bb8052813300342bf40538ade062429e8b430ae603240fd8014804b0094053818d0ade15cc03780530642012419d847d081e0e743734025814e00942b881890f3600940cc80958aea05f203ac5710411009614c80ab0132009404a81bd02c6061406282ff0dc601d42af409990d6006a012c09903f600940c440998332100c1b28099016a2b3c6d48343047e104404f802b8056260a05ac53d15a61e6c02180b6813f027c0a5813101de035c1024099880602d46d58a34804b0574063856f031a05740638391004a14f46d580991475009601280bb00d6319a05dc15d018e36ac51b40258456057406380bb146e00940fe40bb82ba031c05d81fb031102ee567856d016f052c09840b5816a1d1451b40b586ca14f45aa8b470c1e28ea04ac1b9059a33dc04a856f0395025604a87231306155c01583bb168902ce4c180a380562d1204ac28903d214f40db81f119ee1c8c03780910afe17d44964093930a003451c40918be602d2047c87501e102261ac81268107199407840818096006a03ec571031101e60fd80778ade0622039c2eb130d01ae06280c080d314fc55c4065834a03f41a581c880bf16d41d2805f166a0f9433e87bb1689017e1d282c700be2d141d589831ae608fc12b8231167d017e62d8377169610446b3404f86920d6410881c88093303c44d85470a960a9c639402b969600ac0328b3480572d2c0158c8316920824015856d009100ae5a5802b0836017c5a6402b9696106c5a6841d146e1ed457d84110056013a024cc83169201bc024886b125607c44ed85f5052901960328c8306862d22032c41b169a066c0328afb1b8e06142a585490702175c1b440658ae213fc59f406183a60eac0308b4b057a2204031406183a60eac1cc8491072e0f542b9856f16a219fc567855f0ac61cfc08380a30395017e0e983ab0ada22045a8404f8ada013c2c385af0b621ae42aa83b5077e03141f1811f00d2341c061885300e5013e0ae85470702137c2a48185130615b46b18557061e276c112801d03de01bc4954045801a013c02840238722014451b8023008901460e9800d00be2b3a011c5710045013e1e18064804700d45a28b3f00d62bec011872303a606740278a3680472cfc2018b3500c20f0c03b802300a101de1e18b510586334c2ab4061966a2cfc0e9806116a216945a7406b8cfa35cc59a823f00cf0d84567802313fa))) (q (ReplayFast.packedGroup 6 0x14fc0e7402b8776009e00b802b0062009c01280030e92013c6424031804e00bc0188585004900c60128003006201141d58c850e9100c601280190e1215c40018426805f005c015c38b0049009e3828024803300940ba8018803f001400c401d811e006600c80030e920074122801d02f6006200ec0e70033005400c8acf00820054098801f003a2bea00fc015004a2cd416180031af628da00ec015004a028200cc017002a000c51b8b4b00322d1420e801d1ace04c200ec015000628dc00e82490085007600a802506c22cd200cc019002a009459a8003031228dc1248066803300ec00b8015169601545a785a503a60bac4c1881d09fe2bea00ac541011e01dc2a0808f002a062400c853d000628ec124841f0c3231c42278206802b00740478541002a074c04d803a802b005c00c808f0a8214f40018a3b00ee0154307804b00e6063c00a84ff026215b40b04019811e150429e8b43003e025400c401f811e15040e9801f0aea04c404d8076803f023c2a081a08033023c2a0853d000628ec00c801d8a82023c03b4019811e183c0254013818e00362b881f8800f371c31286db1ab60a34178831b0429000e00180c70eb6098405a4003800e039c0038541001a000c086801316ee069c5f040138056001c2a0800d0e52025a006c003005e06f4003810d003e15040158027001a2e445d28ba10f0e2b740098351039500360018007021a1504006872917c1003601781bd0006007c003800d003200f2006c10d0a82126c00e8031001a04ba018cda517f100762a080270e522ef200cc02f037a000c0038541004e06e41558845005e06f40db81f10062007c1448003000e043429f854102da1e6c20b8061088e233c469818702f600341218241135a0074036888f06ce0de401b80190f02022a01ec5410e522f4a018c003005e06f40038541004e06e415588450686007a001c007021a14fc2a0800301022de2001c02f037a001c086801f0a7e150401580271746012c01e87b702da06dc55c81f1000636a44aa815f02fe005c29f82890a82281c39181210aae15542bf807b00620f54048403d803e001c2a0853f021a2f8c01781bd0ed22202017c007004e1c14003802b0e12007c003853f0a8200bc0b68caf0f8d00360068be102962bb2017c01f000e043429f854117aa2f8c24d8caf12aa00bc37d857e805f00340018aef01d601a200fc0170de2001e00b802f0a7a2d54013804b007a001c00f802f05fa062402a80150ada2074098403d805e14f40158b42803f001c013802f0096057417e818904c21e7c0c2853d0ebe0e0c69b805b003a0e9401e81d2800f009c025802f0a7a00ac5a1801700aa001c043801f0126308c568401f805e001c02a82fd09fe00ec0c4400780aa00bc29e802b1686005c017853d16aa15fc017853d004e003400f8007168d007e1608ad2800f003429e8007046611d40758764800f0294001800703d2006c0d781b10462070c0df81f70482057c11982750c86007c3ef87db0c8d00be0238983001a2b3c02680508057005c0248027009600ac2a0853f01ce1edc5ed810d17c6126c2b8802f17bd013e1d287e88057005c013804b0092013c015805180a201da027c04903a601dc013804b0a7a15c40c484b308362b4c64180988093009c024804b8e0a0662024c0170ae2012c02485410a7e071c0d580e702222f6c5ef89550d5a106c6b38aef06ba36b2025c04b038e06ac03786ac8097009c0cc804980ea01da023c0170146009e00b8039004a014c013800500960124631838d196a2d2c59a8983074a1d842088189009e011c0988d67159e22040e980c5026d013e0128725166901260258027000a00e40248afa809714f40138005001e00e41c6876100ad012632c8027804e031c05680b10172082c08f4027804e00e41008017009200e40418151018a1a74025800701be0a043c081308097012401c815107c600940a940498072013c025804900b1012e01c802500ca2cca024c03903a6009c0258afb00921a7402f867e8093020c02488808097020c01c804a809f020c0138039009e04c403584ff00962bea035c02500962cd2027c02700720154027820080ab00945fe404f8072308c020869c804f014c2bf8039004a009c5fe404b8136074a013c1c50072012c0e9804f0312009c1ba8373086e1664062806b0d39009e01c804f0312014c1c4802700d61a74062805505dd01ae63a829300b304c4023c575008d009e0038d6310a6226c2cc83b9096a112c0928026809f00e42b68c67026201ac027404b8072012c496853d1255012e1c8815d010600e4025809d03d212e40cb805900930e941bb8c670082012204ec53d0072001c544809d05ea0042025c39102ba020c01c804b03d22d3c2598197000e2a3405b8d8c80970e440ae808300720d94043804b0972065c5a780ab03e2356a04ecd97093602362ba8130810700e403b40539b6636d40638039004a06f4029856d079e13740f2808d1bae084407e83490f95014e01c8db5018e04c400682eb032e074c0298377074a19fa029cdb5018e00e401280870822359c63a805280ef005c0c64065810e01943568bfc80cb01944068a3e80cb17dc0634053802e290c01c8b36809f06bc163869c808f068400840178aee020c00b809d008e00fc0298b350ae613fc5a84047802e) (q (ReplayFast.packedGroup 5 0x26ac009800b00f2062c4ba4001802e002400e800d004600045e88b9f075606446b88a5b0c7215c45ec40018046003400e800900022e74005857117aa2acc3658bd28003008c012800d000219ac2b885f714b900960158001801a000420e8c83001900060118013001200044a78bd5001601e40c58ab28047005c006801d0026002401f81d316960044335807c801b005c01f800d168a00740098011169600240e987310119003600e800d002e008c0048b9f173a2e4401287e51749009600b8009173a2e7c0208add0b5220a2011c017001200745cf8b9d0a2e005c0048b9d173e01043988ba48043005c004803f00e2074c00dcb4b0046126c24e80628027006401280190026000c51f4013803215c45bb800916e6005c00c8b750aea045a004c01d001215c400d8013010a064a00dc01d000600242b88a4a8027005c0094009802e0024009c03f169600740098b9e8013006c0168009004e0e440008019003a00ac5d08b5d127a2b7420f840b0016124454f803300fe0082016c009003a171c5d0402b800600ba00dc01b00130e44000803f005600245a780190322002c5ef8b7912aa35c455c8a5f083e01e413480210b4602bc0818491025203ea004c009005a06446b8859b010a32ea016c03f0312106c0428b448013005c01f80090be2021405940098056006464c8191001635c466f8a91156e287c03c827b0b46124400480c50112052429d402b804e00fc5678aed15de000c514841f0016337c53a4027802e00ac0138571003a2e7a013c02b01c60e440008019005a006c0188027003a000c2b68a4b0c7e002c0194031805a00c400e8b908063000c016802b003a15b452587e3174900be00e8a4a805b15c4015c02f005a005c017803f0056004c5a5402b805600bc01f80310f0e15d45a84031802600be00b803100560d941c88001007e000c00e82b309162e7c59f893d005e30bc1c0819101ba348468881a2805f00fc00e8009167d00ae015802f006300745d0402f805600b65ef801717b200645bb80a90aea2f8200dc03f003500ae001801700562eec0b08312805700ac016801702c100b6015803f03ea2d12015c31314aa107c6b38bc08053007407840278032009600e8b5c803f007c0018a36803f005c3a28b4a8037007459f4001800a003c0008b4503a6006400e80970ae2062400b80050f362d2a007c01d01e2001e00c86ac8003000400c8005003e00b410c8029003233fc00d8005001e2cd44418887000e260a00cc027004a00643844027804a009c01c8749006200ac01780450936009429f802f0ae2073a018c0250aea0442015c57100560e84248802f004a) (ReplayFast.packedGroup 2 0x150002003c02e80c7000e001400c8b35038a000a003c0090052001c004c0170002031c00d80088007000c00e8a370022059c125807c80130004063800f00122d140e98001018e007a004c001018e003c01a4005801e260a000c001004200140018970800b005c010803f0002260c00288f9135e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23250 : (runProg 6 (evenMask 217) (s23250,get4 s23250 0) p23250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h99 h116 h118 h119 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u120 := (R u119 (R u118 (R u116 Z2867 116) 118) 119)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u121 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u117 117)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u186 := (R Z3842 u194 194)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s23250 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z6054,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u119 Z1184 119),(R Z7137 u99 99),(R u119 Z1184 119),(R u119 Z1184 119)⟩,(R u112 Z2074 112),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z403,Z6412,Z403,Z403⟩,⟨(R Z1409 u123 123),Z7312,(R Z1409 u123 123),(R Z1409 u123 123)⟩,(R u112 Z2275 112),Z3861⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z6737,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1535 32),Z7501,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2409 48),Z5014⟩,⟨⟨Z967,Z6952,Z967,Z967⟩,⟨Z1818,(R Z7665 u123 123),Z1818,Z1818⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z5262⟩⟩,⟨⟨⟨(R u67 Z172 67),Z6130,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R u96 Z1232 96),Z7181,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2156,Z3433⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z6482,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1451 96),Z7345,(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2315,Z4742⟩,⟨⟨Z719,(R Z6797 u99 99),Z719,Z719⟩,⟨(R u32 Z1578 32),(R Z7538 u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2471 48),Z5072⟩,⟨⟨(R u116 Z1031 116),(R Z6992 u99 99),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z7702 u99 99),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R u51 Z3016 51),Z5375⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z6222,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1309,Z7230,Z1309,Z1309⟩,Z2182,Z3566⟩,⟨⟨Z568,(R Z6562 u123 123),Z568,Z568⟩,⟨Z1483,(R Z7397 u123 123),Z1483,Z1483⟩,Z2342,Z4778⟩,⟨⟨Z764,Z6832,Z764,Z764⟩,⟨(R u32 Z1633 32),Z7581,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u51 (R u49 Z2591 49) 51),Z5139⟩,⟨⟨Z1098,Z7043,Z1098,Z1098⟩,⟨Z1959,(R Z7740 u99 99),Z1959,Z1959⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z5743 u120 120)⟩⟩,⟨⟨⟨(R u67 Z333 67),Z6324,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1353,(R Z7264 u99 99),Z1353,Z1353⟩,(R (R Z2236 u99 99) u123 123),Z3758⟩,⟨⟨Z617,(R Z6599 u99 99),Z617,Z617⟩,⟨Z1511,(R Z7444 u99 99),Z1511,Z1511⟩,(R u112 Z2375 112),Z4910⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R Z6881 u123 123),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1656 96),Z7636,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u120 120),Z5186⟩,⟨⟨Z1133,(R Z7109 u99 99),Z1133,Z1133⟩,⟨Z2007,(R Z7795 u99 99),Z2007,Z2007⟩,(R Z3182 u54 54),Z5983⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z6070,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u119 Z1190 119),(R Z7144 u99 99),(R u119 Z1190 119),(R u119 Z1190 119)⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z471,(R Z6416 u99 99),Z471,Z471⟩,⟨(R u32 Z1419 32),(R Z7323 u99 99),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2285 112),Z3874⟩,⟨⟨Z679,Z6747,Z679,Z679⟩,⟨(R u96 Z1549 96),Z7505,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2429 112),Z5042⟩,⟨⟨Z1003,Z6972,Z1003,Z1003⟩,⟨(R u116 Z1858 116),Z7672,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u121 Z2976 121),Z5266⟩⟩,⟨⟨⟨(R Z193 u66 66),Z6158,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1244 96),(R Z7193 u99 99),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2166,Z3439⟩,⟨⟨Z519,Z6494,Z519,Z519⟩,⟨(R u96 Z1458 96),(R Z7353 u99 99),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2329,Z4746⟩,⟨⟨Z724,Z6805,Z724,Z724⟩,⟨(R u32 Z1582 32),(R Z7550 u123 123),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2476 112),Z5093⟩,⟨⟨Z1044,(R Z7001 u99 99),Z1044,Z1044⟩,⟨Z1929,Z7709,Z1929,Z1929⟩,Z3075,Z5459⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z6258 u99 99),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1317,Z7238,Z1317,Z1317⟩,Z2187,Z3615⟩,⟨⟨Z590,(R Z6570 u99 99),Z590,Z590⟩,⟨Z1497,Z7404,Z1497,Z1497⟩,Z2346,Z4802⟩,⟨⟨Z775,(R Z6839 u99 99),Z775,Z775⟩,⟨(R u96 Z1644 96),(R Z7597 u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u120 120),Z5145⟩,⟨⟨Z1107,Z7050,Z1107,Z1107⟩,⟨(R u118 Z1966 118),(R Z7752 u123 123),(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R u121 Z3138 121),Z5879⟩⟩,⟨⟨⟨Z346,Z6350,Z346,Z346⟩,⟨Z1360,(R Z7276 u123 123),Z1360,Z1360⟩,(R (R Z2240 u99 99) u123 123),Z3762⟩,⟨⟨Z628,Z6626,Z628,Z628⟩,⟨Z1515,(R Z7453 u99 99),Z1515,Z1515⟩,(R u112 Z2385 112),Z4924⟩,⟨⟨Z920,(R Z6892 u99 99),Z920,Z920⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z7644,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,(R (R Z2865 u52 52) u55 55),Z5214⟩,⟨⟨(R u118 Z1139 118),Z7118,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u119 Z2023 119),(R Z7815 u123 123),(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R u118 Z3193 118),Z5998⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6094 u123 123),Z158,Z158⟩,⟨Z1195,Z7151,Z1195,Z1195⟩,Z2136,Z3335⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z6450,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1426 32),(R Z7334 u99 99),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2295,Z3878⟩,⟨⟨Z697,Z6767,Z697,Z697⟩,⟨(R u96 Z1559 96),(R Z7520 u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2433 112),Z5064⟩,⟨⟨(R u116 Z1019 116),(R Z6980 u123 123),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1871,(R Z7688 u99 99),Z1871,Z1871⟩,Z2984,Z5280⟩⟩,⟨⟨⟨Z263,Z6178,Z263,Z263⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z7208,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,Z2171,Z3456⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z6502,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1473,Z7361,Z1473,Z1473⟩,Z2334,Z4760⟩,⟨⟨Z738,(R Z6820 u99 99),Z738,Z738⟩,⟨(R u96 Z1602 96),(R Z7566 u123 123),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2481 112),Z5106⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R Z7008 u99 99),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R Z1948 u54 54),Z7717,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u116 Z3093 116),Z5603⟩⟩,⟨⟨⟨Z310,Z6294,Z310,Z310⟩,⟨Z1336,(R Z7246 u123 123),Z1336,Z1336⟩,Z2193,Z3619⟩,⟨⟨Z595,(R Z6590 u99 99),Z595,Z595⟩,⟨Z1502,Z7416,Z1502,Z1502⟩,(R u48 Z2351 48),Z4817⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6849 u99 99),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1648 96),(R Z7604 u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u118 Z2780 118),Z5157⟩,⟨⟨Z1124,(R Z7073 u99 99),Z1124,Z1124⟩,⟨(R u118 Z1970 118),(R Z7769 u99 99),(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z3147,Z5951⟩⟩,⟨⟨⟨Z377,(R Z6366 u99 99),Z377,Z377⟩,⟨Z1375,Z7293,Z1375,Z1375⟩,(R u48 Z2249 48),Z3787⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z6646 u123 123),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1520 32),(R Z7460 u99 99),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2389 112),Z4932⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6908 u99 99),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1759 u97 97) u114 114),Z7651,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R u121 (R u113 Z2928 113) 121),Z5235⟩,⟨⟨Z1148,Z7125,Z1148,Z1148⟩,⟨(R u48 Z2041 48),Z7831,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3211,(R Z6022 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z6114,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R u32 Z1215 32),(R Z7170 u123 123),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2143,Z3395⟩,⟨⟨Z501,(R Z6459 u99 99),Z501,Z501⟩,⟨(R u96 Z1444 96),(R Z7341 u123 123),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2311,Z3884⟩,⟨⟨Z705,Z6776,Z705,Z705⟩,⟨(R u32 Z1573 32),(R Z7531 u99 99),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2456 48),Z5068⟩,⟨⟨Z1027,Z6985,Z1027,Z1027⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7695 u123 123),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R Z2998 u114 114),Z5304⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z6194,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u121 Z1287 121),Z7220,(R u121 Z1287 121),(R u121 Z1287 121)⟩,Z2178,Z3528⟩,⟨⟨(R u67 Z555 67),(R Z6536 u99 99),(R u67 Z555 67),(R u67 Z555 67)⟩,⟨Z1477,(R (R Z7368 u99 99) u123 123),Z1477,Z1477⟩,Z2338,Z4769⟩,⟨⟨Z749,Z6828,Z749,Z749⟩,⟨(R u96 Z1606 96),(R Z7576 u123 123),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2485 112),Z5122⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R Z7020 u123 123),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z1955,(R Z7733 u99 99),Z1955,Z1955⟩,Z3109,Z5712⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z6310,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1343,(R Z7255 u123 123),Z1343,Z1343⟩,Z2205,Z3710⟩,⟨⟨Z612,(R (R Z6595 u99 99) u123 123),Z612,Z612⟩,⟨Z1507,(R Z7432 u123 123),Z1507,Z1507⟩,(R u48 Z2361 48),Z4868⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6860,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1652 96),(R Z7632 u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z5178⟩,⟨⟨(R u118 Z1128 118),(R Z7093 u123 123),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1984,(R Z7779 u99 99),Z1984,Z1984⟩,Z3165,Z5974⟩⟩,⟨⟨⟨Z383,Z6402,Z383,Z383⟩,⟨Z1389,Z7307,Z1389,Z1389⟩,(R u48 Z2261 48),Z3830⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z6722 u99 99),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1530 32),(R Z7488 u123 123),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2405 48),Z4979⟩,⟨⟨(R u51 Z943 51),(R Z6930 u123 123),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1770,(R (R Z7658 u99 99) u123 123),Z1770,Z1770⟩,(R (R u121 Z2942 121) u123 123),Z5247⟩,⟨⟨(R Z1173 u55 55),Z7130,(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R u112 Z2061 112),(R u119 Z3251 119),Z6038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z6058,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1186,(R Z7138 u99 99),Z1186,Z1186⟩,Z2083,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z404,(R Z6413 u99 99),Z404,Z404⟩,⟨(R Z1411 u123 123),Z7313,(R Z1411 u123 123),(R Z1411 u123 123)⟩,(R u112 Z2279 112),Z3863⟩,⟨⟨Z671,Z6741,Z671,Z671⟩,⟨(R u96 Z1546 96),Z7502,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2410 48),Z5023⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6962 u99 99),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1822,Z7666,Z1822,Z1822⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5263⟩⟩,⟨⟨⟨(R u67 Z173 67),(R Z6134 u99 99),(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R u96 Z1235 96),Z7185,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2159,Z3434⟩,⟨⟨(R Z511 u66 66),(R Z6485 u123 123),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1452 96),Z7346,(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2319,Z4743⟩,⟨⟨Z720,Z6798,Z720,Z720⟩,⟨(R u32 Z1579 32),Z7539,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2472 112),Z5083⟩,⟨⟨(R u116 Z1035 116),Z6998,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z7703 u99 99) u123 123),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z3018,Z5422⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6226 u123 123),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1312,Z7231,Z1312,Z1312⟩,Z2183,Z3572⟩,⟨⟨Z569,Z6566,Z569,Z569⟩,⟨Z1484,Z7399,Z1484,Z1484⟩,Z2343,Z4779⟩,⟨⟨Z765,Z6836,Z765,Z765⟩,⟨(R u32 Z1638 32),(R Z7586 u123 123),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R (R (R u51 Z2600 51) u52 52) u55 55),Z5141⟩,⟨⟨Z1100,(R Z7044 u99 99),Z1100,Z1100⟩,⟨(R u118 Z1960 118),Z7745,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5744⟩⟩,⟨⟨⟨Z334,Z6338,Z334,Z334⟩,⟨Z1355,Z7269,Z1355,Z1355⟩,(R Z2237 u99 99),Z3759⟩,⟨⟨Z618,Z6602,Z618,Z618⟩,⟨Z1512,Z7450,Z1512,Z1512⟩,(R u112 Z2376 112),Z4912⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z6882,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1658 96),(R Z7641 u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R u119 (R (R Z2836 u115 115) u117 117) 119) u120 120),Z5197⟩,⟨⟨(R u118 Z1134 118),Z7111,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u119 Z2017 119),(R (R Z7796 u99 99) u123 123),(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R Z3184 u54 54),Z5986⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z6074,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u119 Z1192 119),Z7145,(R u119 Z1192 119),(R u119 Z1192 119)⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z472,Z6418,Z472,Z472⟩,⟨(R u32 Z1420 32),Z7325,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2286 112),Z3875⟩,⟨⟨Z680,Z6748,Z680,Z680⟩,⟨(R u96 Z1556 96),(R Z7510 u123 123),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2430 112),Z5058⟩,⟨⟨(R Z1014 u52 52),(R Z6973 u99 99),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1859,(R Z7685 u123 123),Z1859,Z1859⟩,(R u121 Z2978 121),Z5267⟩⟩,⟨⟨⟨Z247,(R Z6162 u123 123),Z247,Z247⟩,⟨Z1254,(R Z7200 u123 123),Z1254,Z1254⟩,Z2167,Z3452⟩,⟨⟨Z522,(R Z6497 u99 99),Z522,Z522⟩,⟨Z1466,Z7355,Z1466,Z1466⟩,Z2330,Z4751⟩,⟨⟨Z735,(R Z6809 u99 99),Z735,Z735⟩,⟨(R u96 Z1599 96),Z7551,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2477 112),Z5094⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),(R Z7002 u99 99),(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨Z1931,(R Z7710 u123 123),Z1931,Z1931⟩,(R Z3077 u52 52),Z5473⟩⟩,⟨⟨⟨Z300,Z6261,Z300,Z300⟩,⟨Z1327,(R Z7239 u99 99),Z1327,Z1327⟩,Z2188,Z3616⟩,⟨⟨Z591,(R Z6571 u99 99),Z591,Z591⟩,⟨Z1498,(R Z7409 u123 123),Z1498,Z1498⟩,Z2347,Z4805⟩,⟨⟨Z777,Z6845,Z777,Z777⟩,⟨(R u96 Z1645 96),(R Z7598 u99 99),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R u116 (R (R Z2677 u114 114) u115 115) 116) u120 120),Z5146⟩,⟨⟨Z1112,(R Z7051 u123 123),Z1112,Z1112⟩,⟨(R u118 Z1967 118),(R Z7766 u123 123),(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z3141,(R Z5919 u99 99)⟩⟩,⟨⟨⟨(R Z350 u69 69),Z6354,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1362,(R Z7290 u123 123),Z1362,Z1362⟩,(R (R Z2241 u99 99) u123 123),Z3763⟩,⟨⟨Z634,Z6641,Z634,Z634⟩,⟨Z1516,(R Z7454 u99 99),Z1516,Z1516⟩,(R u112 Z2386 112),Z4926⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6894,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z7645,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,(R (R Z2866 u52 52) u54 54),Z5217⟩,⟨⟨(R u118 Z1140 118),(R Z7119 u99 99),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z2025 u99 99),Z7816,(R Z2025 u99 99),(R Z2025 u99 99)⟩,(R u118 Z3201 118),Z5999⟩⟩⟩,⟨⟨⟨⟨Z159,Z6098,Z159,Z159⟩,⟨(R u32 Z1203 32),Z7155,(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2138,Z3337⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z6454,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1430 32),Z7335,(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2302,Z3879⟩,⟨⟨Z702,Z6769,Z702,Z702⟩,⟨(R u96 Z1560 96),(R Z7522 u99 99),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2435 112),Z5065⟩,⟨⟨(R u116 Z1022 116),Z6981,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1873,Z7689,Z1873,Z1873⟩,Z2985,Z5287⟩⟩,⟨⟨⟨Z267,Z6186,Z267,Z267⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z7214,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,Z2172,Z3460⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z6506,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1474,(R Z7362 u99 99),Z1474,Z1474⟩,Z2335,Z4761⟩,⟨⟨Z739,Z6822,Z739,Z739⟩,⟨(R u96 Z1603 96),Z7567,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2482 112),Z5107⟩,⟨⟨Z1070,Z7013,Z1070,Z1070⟩,⟨Z1951,(R Z7730 u123 123),Z1951,Z1951⟩,(R Z3101 u123 123),Z5638⟩⟩,⟨⟨⟨Z320,Z6298,Z320,Z320⟩,⟨Z1338,Z7247,Z1338,Z1338⟩,Z2202,Z3620⟩,⟨⟨Z605,(R Z6591 u99 99),Z605,Z605⟩,⟨Z1503,(R Z7421 u123 123),Z1503,Z1503⟩,(R u48 Z2352 48),(R Z4834 u120 120)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6853 u99 99),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1649 96),(R Z7610 u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u120 120),Z5160⟩,⟨⟨(R u118 Z1125 118),Z7075,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1972,(R Z7773 u99 99),Z1972,Z1972⟩,(R u121 Z3150 121),Z5958⟩⟩,⟨⟨⟨Z378,Z6370,Z378,Z378⟩,⟨Z1376,Z7294,Z1376,Z1376⟩,(R u48 Z2253 48),Z3789⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z6650,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1521 32),(R Z7466 u123 123),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2390 112),Z4945⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z6915 u123 123),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z7652 u99 99),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R u121 (R u113 Z2936 113) 121),Z5236⟩,⟨⟨Z1151,(R Z7126 u123 123),Z1151,Z1151⟩,⟨(R u48 Z2048 48),(R Z7832 u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3234,Z6026⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z6118,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R u32 Z1218 32),Z7171,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2144,Z3397⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z6460 u99 99),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1445 96),Z7342,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2312,Z3886⟩,⟨⟨Z706,(R Z6784 u99 99),Z706,Z706⟩,⟨(R u32 Z1574 32),(R Z7532 u99 99),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2458 48),(R Z5069 u120 120)⟩,⟨⟨(R u116 Z1028 116),Z6989,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z7696,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R u51 Z3004 51),Z5305⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),(R Z6198 u99 99),(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u121 Z1293 121),(R Z7225 u123 123),(R u121 Z1293 121),(R u121 Z1293 121)⟩,Z2179,Z3540⟩,⟨⟨(R Z561 u73 73),Z6538,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1479,(R Z7369 u99 99),Z1479,Z1479⟩,Z2339,Z4773⟩,⟨⟨Z761,Z6829,Z761,Z761⟩,⟨(R u96 Z1607 96),Z7577,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2487 112),Z5127⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R Z7034 u123 123),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R u118 Z1956 118),(R Z7734 u99 99),(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3121,Z5720⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R Z6314 u99 99),(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1347,(R Z7258 u99 99),Z1347,Z1347⟩,Z2209,Z3715⟩,⟨⟨Z613,(R (R Z6596 u99 99) u123 123),Z613,Z613⟩,⟨Z1508,Z7434,Z1508,Z1508⟩,(R u48 Z2362 48),Z4870⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6861 u123 123),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1653 96),Z7633,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R u118 (R Z2786 u114 114) 118) u120 120),(R Z5183 u120 120)⟩,⟨⟨Z1129,(R Z7098 u99 99),Z1129,Z1129⟩,⟨Z1990,(R (R Z7780 u99 99) u123 123),Z1990,Z1990⟩,(R Z3179 u54 54),Z5977⟩⟩,⟨⟨⟨Z391,Z6404,Z391,Z391⟩,⟨Z1397,Z7308,Z1397,Z1397⟩,(R u112 Z2269 112),Z3831⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z6728,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1531 32),(R Z7492 u99 99),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2406 48),Z4984⟩,⟨⟨(R u51 Z945 51),(R Z6937 u99 99),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u51 Z1773 51),(R Z7659 u99 99),(R u51 Z1773 51),(R u51 Z1773 51)⟩,Z2946,Z5253⟩,⟨⟨Z1175,Z7134,Z1175,Z1175⟩,(R u112 Z2065 112),(R u119 Z3252 119),Z6042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z6062,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u119 Z1187 119),(R Z7142 u99 99),(R u119 Z1187 119),(R u119 Z1187 119)⟩,Z2084,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z405,(R Z6414 u99 99),Z405,Z405⟩,⟨(R u32 Z1414 32),(R Z7318 u123 123),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2280 112),Z3864⟩,⟨⟨Z676,Z6745,Z676,Z676⟩,⟨(R u96 Z1547 96),(R Z7503 u99 99),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2411 48),Z5024⟩,⟨⟨Z989,Z6964,Z989,Z989⟩,⟨(R u116 Z1856 116),Z7670,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z5264 u120 120)⟩⟩,⟨⟨⟨(R u67 Z174 67),Z6138,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R u96 Z1238 96),(R Z7186 u123 123),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2162,Z3436⟩,⟨⟨Z512,(R Z6486 u123 123),Z512,Z512⟩,⟨(R u96 Z1456 96),Z7350,(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2326,Z4744⟩,⟨⟨Z721,Z6799,Z721,Z721⟩,⟨(R u32 Z1580 32),(R Z7544 u123 123),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2473 112),Z5089⟩,⟨⟨Z1036,(R Z6999 u123 123),Z1036,Z1036⟩,⟨Z1924,(R Z7704 u99 99),Z1924,Z1924⟩,(R u51 Z3019 51),Z5436⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z6230,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1315,Z7235,Z1315,Z1315⟩,Z2185,Z3579⟩,⟨⟨Z586,Z6567,Z586,Z586⟩,⟨Z1485,(R Z7402 u99 99),Z1485,Z1485⟩,Z2344,Z4792⟩,⟨⟨Z766,(R Z6837 u123 123),Z766,Z766⟩,⟨(R u32 Z1642 32),(R Z7588 u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u116 Z2674 116),Z5143⟩,⟨⟨Z1101,Z7045,Z1101,Z1101⟩,⟨(R u118 Z1962 118),(R Z7746 u123 123),(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R u121 Z3132 121),Z5745⟩⟩,⟨⟨⟨(R u67 Z343 67),(R Z6342 u123 123),(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1356,(R Z7270 u123 123),Z1356,Z1356⟩,(R Z2238 u123 123),Z3760⟩,⟨⟨Z621,Z6618,Z621,Z621⟩,⟨Z1513,(R Z7451 u123 123),Z1513,Z1513⟩,(R u112 Z2377 112),Z4915⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z6883 u123 123),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1712,Z7642,Z1712,Z1712⟩,(R (R u119 (R Z2838 u115 115) 119) u120 120),Z5211⟩,⟨⟨(R u118 Z1137 118),Z7115,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2018,Z7800,Z2018,Z2018⟩,(R u118 Z3189 118),(R Z5994 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),Z6076,(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨(R u119 Z1193 119),Z7149,(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z475,(R Z6442 u123 123),Z475,Z475⟩,⟨(R u32 Z1424 32),(R Z7330 u123 123),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2287 112),Z3876⟩,⟨⟨Z694,Z6753,Z694,Z694⟩,⟨(R u96 Z1557 96),Z7511,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2431 112),Z5060⟩,⟨⟨Z1016,Z6975,Z1016,Z1016⟩,⟨(R u116 Z1860 116),Z7686,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2979 121),Z5277⟩⟩,⟨⟨⟨Z261,Z6166,Z261,Z261⟩,⟨Z1255,Z7202,Z1255,Z1255⟩,Z2169,Z3454⟩,⟨⟨Z531,(R Z6498 u99 99),Z531,Z531⟩,⟨Z1471,Z7359,Z1471,Z1471⟩,Z2331,Z4754⟩,⟨⟨Z736,(R Z6816 u123 123),Z736,Z736⟩,⟨(R u96 Z1600 96),(R Z7564 u123 123),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2478 112),Z5095⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R Z7006 u99 99),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1937,Z7715,Z1937,Z1937⟩,(R Z3078 u52 52),Z5592⟩⟩,⟨⟨⟨Z308,Z6266,Z308,Z308⟩,⟨Z1330,Z7241,Z1330,Z1330⟩,Z2189,Z3617⟩,⟨⟨Z593,(R Z6574 u99 99),Z593,Z593⟩,⟨Z1500,Z7410,Z1500,Z1500⟩,(R u48 Z2349 48),Z4807⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6846 u123 123),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1646 96),(R Z7602 u99 99),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z5147⟩,⟨⟨(R Z1119 u54 54),(R Z7059 u99 99),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1968,Z7767,Z1968,Z1968⟩,(R u121 Z3143 121),Z5923⟩⟩,⟨⟨⟨Z354,Z6358,Z354,Z354⟩,⟨Z1363,Z7291,Z1363,Z1363⟩,(R u48 Z2243 48),Z3764⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z6642,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1517,(R Z7458 u99 99),Z1517,Z1517⟩,(R u112 Z2387 112),Z4929⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6898,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z7649,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R u121 (R u113 Z2924 113) 121),Z5226⟩,⟨⟨(R u118 Z1141 118),Z7120,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2032 48),(R Z7817 u123 123),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u118 Z3202 118),Z6002⟩⟩⟩,⟨⟨⟨⟨Z160,Z6102,Z160,Z160⟩,⟨(R u32 Z1206 32),(R Z7156 u123 123),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2140,Z3339⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R Z6457 u99 99),(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1432 32),Z7336,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2305,Z3880⟩,⟨⟨Z703,(R Z6770 u99 99),Z703,Z703⟩,⟨(R u96 Z1561 96),(R Z7529 u123 123),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2436 112),Z5066⟩,⟨⟨(R u116 Z1024 116),Z6982,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),Z7690,(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,Z2988,Z5298⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z6188,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1281,Z7217,Z1281,Z1281⟩,Z2176,Z3465⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z6530,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1475,(R Z7363 u99 99),Z1475,Z1475⟩,Z2336,Z4762⟩,⟨⟨Z740,Z6826,Z740,Z740⟩,⟨(R u96 Z1604 96),(R Z7569 u99 99),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2483 112),Z5110⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z7014 u123 123),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u118 Z1953 118),Z7731,(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z3105,Z5658⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z6302,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1339,(R Z7248 u99 99),Z1339,Z1339⟩,Z2203,Z3677⟩,⟨⟨Z606,(R (R Z6593 u99 99) u123 123),Z606,Z606⟩,⟨Z1504,Z7424,Z1504,Z1504⟩,(R u48 Z2359 48),Z4854⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6854 u99 99) u123 123),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1650 96),(R Z7616 u123 123),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u120 120),Z5167⟩,⟨⟨Z1126,(R Z7080 u123 123),Z1126,Z1126⟩,⟨Z1977,(R (R Z7774 u99 99) u123 123),Z1977,Z1977⟩,(R Z3155 u117 117),Z5962⟩⟩,⟨⟨⟨Z379,Z6390,Z379,Z379⟩,⟨Z1385,(R Z7298 u99 99),Z1385,Z1385⟩,(R u48 Z2255 48),Z3827⟩,⟨⟨Z654,(R Z6710 u123 123),Z654,Z654⟩,⟨(R u32 Z1522 32),(R Z7472 u123 123),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2402 48),Z4953⟩,⟨⟨Z936,(R Z6923 u99 99),Z936,Z936⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z7653 u99 99),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R u121 (R u113 Z2937 113) 121),Z5241⟩,⟨⟨Z1160,Z7127,Z1160,Z1160⟩,(R u48 Z2050 48),(R Z3235 u55 55),Z6030⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z6122,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R u32 Z1221 32),(R Z7172 u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2145,Z3399⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z6462,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1446 96),Z7343,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2313,Z4733⟩,⟨⟨Z714,(R Z6791 u123 123),Z714,Z714⟩,⟨(R u32 Z1575 32),(R Z7536 u99 99),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2461 48),Z5070⟩,⟨⟨Z1029,(R Z6990 u123 123),Z1029,Z1029⟩,⟨Z1899,(R Z7697 u99 99),Z1899,Z1899⟩,(R u51 Z3007 51),Z5306⟩⟩,⟨⟨⟨Z289,Z6202,Z289,Z289⟩,⟨(R (R Z1301 u73 73) u81 81),Z7228,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2180,Z3543⟩,⟨⟨Z565,Z6542,Z565,Z565⟩,⟨Z1480,(R Z7381 u123 123),Z1480,Z1480⟩,Z2340,Z4775⟩,⟨⟨Z762,(R Z6830 u99 99),Z762,Z762⟩,⟨(R u96 Z1608 96),Z7578,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u51 (R u49 Z2589 49) 51),Z5133⟩,⟨⟨Z1095,Z7035,Z1095,Z1095⟩,⟨Z1957,(R Z7738 u99 99),Z1957,Z1957⟩,(R (R (R Z3126 u53 53) u57 57) u189 189),Z5733⟩⟩,⟨⟨⟨(R u67 Z331 67),Z6318,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1349,(R Z7262 u99 99),Z1349,Z1349⟩,Z2214,Z3716⟩,⟨⟨Z614,(R Z6597 u99 99),Z614,Z614⟩,⟨Z1509,(R Z7435 u99 99),Z1509,Z1509⟩,(R u48 Z2363 48),Z4904⟩,⟨⟨Z883,Z6866,Z883,Z883⟩,⟨(R u96 Z1654 96),(R Z7634 u99 99),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u119 Z2833 119),Z5184⟩,⟨⟨(R u118 Z1130 118),(R Z7105 u123 123),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1992,(R Z7781 u99 99),Z1992,Z1992⟩,(R Z3180 u54 54),Z5978⟩⟩,⟨⟨⟨Z392,Z6406,Z392,Z392⟩,⟨Z1398,Z7310,Z1398,Z1398⟩,(R u112 Z2273 112),Z3832⟩,⟨⟨(R Z668 u69 69),(R Z6729 u123 123),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1532 32),Z7494,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2407 48),Z4985⟩,⟨⟨(R u51 Z954 51),(R Z6944 u123 123),(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u51 Z1782 51),Z7660,(R u51 Z1782 51),(R u51 Z1782 51)⟩,Z2965,Z5258⟩,⟨⟨(R u119 Z1178 119),(R Z7135 u123 123),(R u119 Z1178 119),(R u119 Z1178 119)⟩,(R u112 Z2067 112),(R u119 Z3257 119),Z6046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z6066 u99 99),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u119 Z1189 119),(R (R Z7143 u99 99) u123 123),(R u119 Z1189 119),(R u119 Z1189 119)⟩,(R (R (R Z2105 u9 9) u33 33) u169 169),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z459,(R Z6415 u99 99),Z459,Z459⟩,⟨(R u32 Z1418 32),Z7319,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2281 112),Z3873⟩,⟨⟨Z678,(R Z6746 u123 123),Z678,Z678⟩,⟨(R u96 Z1548 96),Z7504,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2428 112),Z5030⟩,⟨⟨Z992,(R Z6969 u123 123),Z992,Z992⟩,⟨Z1857,(R Z7671 u123 123),Z1857,Z1857⟩,(R u121 Z2973 121),Z5265⟩⟩,⟨⟨⟨(R u67 Z176 67),Z6142,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R u96 Z1241 96),Z7187,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2164,Z3437⟩,⟨⟨Z518,Z6490,Z518,Z518⟩,⟨(R u96 Z1457 96),(R Z7351 u123 123),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2328,Z4745⟩,⟨⟨Z723,(R Z6804 u123 123),Z723,Z723⟩,⟨(R u32 Z1581 32),Z7545,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2474 112),Z5091⟩,⟨⟨Z1042,Z7000,Z1042,Z1042⟩,⟨Z1925,Z7705,Z1925,Z1925⟩,Z3052,Z5455⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z6254,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1316,(R Z7236 u123 123),Z1316,Z1316⟩,Z2186,Z3614⟩,⟨⟨Z588,(R Z6569 u99 99),Z588,Z588⟩,⟨Z1486,Z7403,Z1486,Z1486⟩,Z2345,Z4799⟩,⟨⟨Z773,Z6838,Z773,Z773⟩,⟨(R u96 Z1643 96),(R Z7595 u123 123),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u120 120),(R Z5144 u120 120)⟩,⟨⟨Z1103,Z7046,Z1103,Z1103⟩,⟨Z1963,Z7751,Z1963,Z1963⟩,(R u121 Z3137 121),Z5746⟩⟩,⟨⟨⟨(R u67 Z344 67),Z6346,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1359,Z7275,Z1359,Z1359⟩,(R (R Z2239 u99 99) u123 123),Z3761⟩,⟨⟨Z622,(R Z6622 u123 123),Z622,Z622⟩,⟨Z1514,Z7452,Z1514,Z1514⟩,(R u112 Z2378 112),Z4916⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z6891,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1723,(R Z7643 u99 99),Z1723,Z1723⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z5213⟩,⟨⟨Z1138,(R Z7116 u123 123),Z1138,Z1138⟩,⟨(R u119 Z2019 119),(R Z7801 u123 123),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R u118 Z3192 118),Z5997⟩⟩⟩,⟨⟨⟨⟨Z141,Z6090,Z141,Z141⟩,⟨(R u119 Z1194 119),(R Z7150 u123 123),(R u119 Z1194 119),(R u119 Z1194 119)⟩,(R (R Z2131 u73 73) u97 97),Z3333⟩,⟨⟨Z478,(R Z6444 u123 123),Z478,Z478⟩,⟨(R u32 Z1425 32),Z7333,(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2292,Z3877⟩,⟨⟨Z695,Z6761,Z695,Z695⟩,⟨(R u96 Z1558 96),(R Z7513 u99 99),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2432 112),Z5062⟩,⟨⟨Z1017,Z6979,Z1017,Z1017⟩,⟨(R Z1866 u99 99),(R Z7687 u123 123),(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u121 Z2982 121),Z5279⟩⟩,⟨⟨⟨Z262,Z6174,Z262,Z262⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z7206 u99 99),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,Z2170,Z3455⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),(R Z6499 u99 99),(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1472,(R Z7360 u123 123),Z1472,Z1472⟩,Z2332,Z4757⟩,⟨⟨Z737,Z6819,Z737,Z737⟩,⟨(R u96 Z1601 96),Z7565,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2480 112),Z5097⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R Z7007 u99 99) u123 123),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1942,(R Z7716 u123 123),Z1942,Z1942⟩,(R u116 Z3092 116),Z5601⟩⟩,⟨⟨⟨Z309,(R Z6286 u123 123),Z309,Z309⟩,⟨Z1335,Z7245,Z1335,Z1335⟩,Z2191,Z3618⟩,⟨⟨Z594,(R Z6589 u99 99),Z594,Z594⟩,⟨Z1501,(R Z7414 u99 99),Z1501,Z1501⟩,(R u48 Z2350 48),Z4808⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6848 u99 99),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1647 96),(R (R Z7603 u99 99) u123 123),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R u116 (R Z2679 u115 115) 116) u120 120),Z5152⟩,⟨⟨Z1122,(R Z7066 u123 123),Z1122,Z1122⟩,⟨(R u118 Z1969 118),(R Z7768 u123 123),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R u121 Z3144 121),Z5943⟩⟩,⟨⟨⟨Z366,Z6362,Z366,Z366⟩,⟨Z1374,(R Z7292 u123 123),Z1374,Z1374⟩,(R u48 Z2247 48),Z3784⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z6643,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1518,(R (R Z7459 u99 99) u123 123),Z1518,Z1518⟩,(R u112 Z2388 112),Z4931⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6899 u123 123),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1749,(R Z7650 u123 123),Z1749,Z1749⟩,(R u121 (R u113 Z2927 113) 121),Z5230⟩,⟨⟨Z1142,Z7121,Z1142,Z1142⟩,⟨(R u48 Z2035 48),(R Z7830 u123 123),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3207,Z6018⟩⟩⟩,⟨⟨⟨⟨Z161,Z6110,Z161,Z161⟩,⟨(R u32 Z1212 32),Z7157,(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2141,Z3394⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),(R Z6458 u99 99),(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1440 96),Z7340,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2306,Z3881⟩,⟨⟨Z704,Z6772,Z704,Z704⟩,⟨Z1570,Z7530,Z1570,Z1570⟩,(R u112 Z2437 112),Z5067⟩,⟨⟨(R u116 Z1025 116),(R Z6983 u99 99),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z7694,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,Z2991,(R Z5303 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z6190,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u121 Z1284 121),(R Z7218 u99 99),(R u121 Z1284 121),(R u121 Z1284 121)⟩,Z2177,Z3510⟩,⟨⟨(R u67 Z543 67),(R Z6534 u99 99),(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1476,(R Z7367 u99 99),Z1476,Z1476⟩,Z2337,Z4763⟩,⟨⟨Z747,(R Z6827 u123 123),Z747,Z747⟩,⟨(R u96 Z1605 96),Z7571,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2484 112),Z5116⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z7019,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z1954,(R Z7732 u123 123),Z1954,Z1954⟩,Z3108,Z5693⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z6306,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1341,Z7254,Z1341,Z1341⟩,Z2204,Z3708⟩,⟨⟨Z607,(R (R Z6594 u99 99) u123 123),Z607,Z607⟩,⟨Z1506,(R Z7425 u99 99),Z1506,Z1506⟩,(R u48 Z2360 48),Z4861⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6855 u99 99),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1651 96),(R Z7630 u123 123),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R u118 (R (R Z2783 u114 114) u117 117) 118) u120 120),Z5173⟩,⟨⟨Z1127,(R Z7086 u99 99),Z1127,Z1127⟩,⟨Z1981,(R Z7775 u99 99),Z1981,Z1981⟩,Z3158,Z5970⟩⟩,⟨⟨⟨Z382,(R Z6393 u123 123),Z382,Z382⟩,⟨Z1388,(R Z7305 u123 123),Z1388,Z1388⟩,(R u48 Z2260 48),Z3829⟩,⟨⟨Z660,Z6719,Z660,Z660⟩,⟨(R u32 Z1523 32),(R Z7486 u123 123),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2404 48),Z4957⟩,⟨⟨Z941,Z6929,Z941,Z941⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z7657 u99 99),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R u121 (R u113 Z2939 113) 121),Z5242⟩,⟨⟨Z1162,(R Z7128 u99 99),Z1162,Z1162⟩,(R u112 Z2058 112),(R Z3236 u55 55),Z6034⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z6126,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R u96 Z1229 96),(R Z7179 u99 99),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2146,Z3432⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z6466,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1450 96),(R Z7344 u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2314,Z4736⟩,⟨⟨Z715,Z6794,Z715,Z715⟩,⟨(R u32 Z1576 32),(R (R Z7537 u99 99) u123 123),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2466 48),Z5071⟩,⟨⟨(R u116 Z1030 116),Z6991,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z7698 u99 99),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z3009,Z5368⟩⟩,⟨⟨⟨Z293,Z6206,Z293,Z293⟩,⟨Z1307,(R Z7229 u99 99),Z1307,Z1307⟩,Z2181,Z3564⟩,⟨⟨Z567,Z6558,Z567,Z567⟩,⟨Z1482,(R Z7395 u123 123),Z1482,Z1482⟩,Z2341,Z4776⟩,⟨⟨Z763,Z6831,Z763,Z763⟩,⟨(R u32 Z1632 32),(R Z7579 u99 99),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u51 (R u49 Z2590 49) 51),Z5138⟩,⟨⟨Z1096,(R Z7036 u123 123),Z1096,Z1096⟩,⟨(R u118 Z1958 118),(R (R Z7739 u99 99) u123 123),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R (R (R Z3127 u53 53) u57 57) u189 189),Z5738⟩⟩,⟨⟨⟨(R u67 Z332 67),Z6322,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1350,(R (R Z7263 u99 99) u123 123),Z1350,Z1350⟩,Z2219,Z3735⟩,⟨⟨Z616,(R Z6598 u99 99),Z616,Z616⟩,⟨Z1510,(R Z7442 u123 123),Z1510,Z1510⟩,(R u48 Z2364 48),Z4906⟩,⟨⟨Z894,(R Z6867 u123 123),Z894,Z894⟩,⟨(R u96 Z1655 96),Z7635,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u120 120),Z5185⟩,⟨⟨(R u118 Z1131 118),Z7108,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u119 Z2006 119),(R (R Z7794 u99 99) u123 123),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3181,Z5979⟩⟩,⟨⟨⟨Z401,Z6410,Z401,Z401⟩,⟨Z1407,(R Z7311 u99 99),Z1407,Z1407⟩,(R u112 Z2274 112),Z3860⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z6736,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),(R Z7499 u123 123),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2408 48),Z5007⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),(R Z6950 u99 99),(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z7664,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5261⟩,⟨⟨(R u119 Z1181 119),Z7136,(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R u112 Z2071 112),(R Z3260 u123 123),Z6048⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23250 ok23250)
