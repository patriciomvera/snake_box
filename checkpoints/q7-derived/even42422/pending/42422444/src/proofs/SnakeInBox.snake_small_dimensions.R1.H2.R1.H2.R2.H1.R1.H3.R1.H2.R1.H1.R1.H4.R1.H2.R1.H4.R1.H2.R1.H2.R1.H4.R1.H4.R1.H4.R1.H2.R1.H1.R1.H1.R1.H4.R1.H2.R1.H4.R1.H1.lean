import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s31270 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3506497) (lf 1138821) (lf 1138821)) (node (lf 1360147564766560303) (lf 8855337962174994251806) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 130305886871749) (lf 11409825834) (lf 130305886871749) (lf 130305886871749)) (lf 8255266859)) (node (node (lf 927837191354318991) (lf 3506545) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134702322458773) (lf 8043699245025388494892) (lf 134702322458773) (lf 134702322458773)) (node (lf 119860996235410) (lf 1157562558757945448) (lf 119860996235410) (lf 119860996235410)) (lf 68727597867061)) (node (node (lf 1261056277933719577) (lf 8043492068447412797464) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 9224227824150619963546) (lf 9298086856935755857978) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711884953) (lf 90169885884436) (lf 16711884953) (lf 16711884953)) (lf 13946306040904549089338)) (node (node (lf 160531650773029) (lf 7379535384781250838556) (lf 160531650773029) (lf 160531650773029)) (node (lf 1515697) (lf 141297177395220) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 130853293113386) (lf 17114587351) (lf 17114587351)) (lf 3547567))) (node (node (node (lf 110511187370117) (lf 3260747) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288703017) (lf 9372080983420424912926) (lf 3288703017) (lf 3288703017)) (node (lf 7449747535) (lf 15570575464) (lf 7449747535) (lf 7449747535)) (lf 139104396091597)) (node (node (lf 1269907) (lf 3506553) (lf 1269907) (lf 1269907)) (node (lf 16577388723) (lf 9298059828740921819182) (lf 16577388723) (lf 16577388723)) (node (lf 121510330785989) (lf 1071946880395362340) (lf 121510330785989) (lf 121510330785989)) (lf 2023543)) (node (node (lf 102814874558611) (lf 6198817663272125448220) (lf 102814874558611) (lf 102814874558611)) (node (lf 16980091067) (lf 9298086864632337252424) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066955) (lf 7453367392674450538516) (lf 122610245066955) (lf 122610245066955)) (lf 114852675792889672121417788)) (node (node (lf 128105521160329) (lf 7896134290838605381660) (lf 128105521160329) (lf 128105521160329)) (node (lf 116561924391109) (lf 84671925067802) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827037) (lf 129755526299716) (lf 1827037) (lf 1827037)) (lf 3490073))) (node (node (node (lf 11476787339) (lf 3473749) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 7379535391378320605224) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465225) (lf 17248993398) (lf 5436465225) (lf 5436465225)) (lf 13503521126143666798638)) (node (node (lf 117108257235091) (lf 3408255) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416622761) (lf 8855364995867386429492) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 1062960571861532746) (lf 1761367) (lf 1761367)) (lf 140204310192311)) (node (node (lf 33537051025429) (lf 6641584557038233780252) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341871) (lf 8855392031758801862734) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 135250265948186) (lf 6241869853) (lf 6241869853)) (lf 115457138711704186634747966)) (node (node (lf 102266259734699) (lf 9372026939125384740892) (lf 102266259734699) (lf 102266259734699)) (node (lf 128106595131529) (lf 882794047583322132) (lf 128106595131529) (lf 128106595131529)) (node (lf 1958121) (lf 135254024044626) (lf 1958121) (lf 1958121)) (lf 3260709))) (node (node (node (lf 13758603397) (lf 3260771) (lf 13758603397) (lf 13758603397)) (node (lf 93091568025198314593222676) (lf 8855392010868080934952) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948553) (lf 1157554859760517188) (lf 16174948553) (lf 16174948553)) (lf 62129722695729)) (node (node (lf 7822230220957885309060) (lf 7600815242275805528080) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103916399648939) (lf 9371927874227233570870) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901719) (lf 11409670186) (lf 8120901719) (lf 8120901719)) (lf 9445854497302812360920)) (node (node (lf 14966579343) (lf 8043564128240474112028) (lf 14966579343) (lf 14966579343)) (node (lf 499769) (lf 9372081014206750490710) (lf 499769) (lf 499769)) (node (lf 1826911) (lf 130852890460196) (lf 1826911) (lf 1826911)) (lf 1056893)) (node (node (lf 11611234469) (lf 7822230222052832739358) (lf 11611234469) (lf 11611234469)) (node (lf 119860593524939) (lf 1157532866709061658) (lf 119860593524939) (lf 119860593524939)) (node (lf 16712016073) (lf 137455463252086) (lf 16712016073) (lf 16712016073)) (lf 3162419)))) (node (node (node (node (lf 1122437) (lf 3195205) (lf 1122437) (lf 1122437)) (node (lf 131404458746027) (lf 7896161313535881281566) (lf 131404458746027) (lf 131404458746027)) (node (lf 15906480331) (lf 17248436274) (lf 15906480331) (lf 15906480331)) (lf 68727060930667)) (node (node (lf 1225023082331373585) (lf 3228021) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 9002839869819446395028) (lf 9298122878036193493036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610195) (lf 1157562559026380908) (lf 64327403610195) (lf 64327403610195)) (lf 1675407239156768820)) (node (node (lf 14563877001) (lf 9371765728147973521432) (lf 14563877001) (lf 14563877001)) (node (lf 4094124077) (lf 8043744288718243676218) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905995) (lf 97866467393556) (lf 52232909905995) (lf 52232909905995)) (lf 139654890217690)) (node (node (lf 98967590600869) (lf 8043618171436002656284) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105521) (lf 2105480) (lf 2105521) (lf 2105521)) (node (lf 17114587295) (lf 107764085456946) (lf 17114587295) (lf 17114587295)) (lf 3440913))) (node (node (node (lf 110512261177481) (lf 3457357) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703081) (lf 7822203205952626606120) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967755) (lf 15839010924) (lf 131405666967755) (lf 131405666967755)) (lf 138554573168844)) (node (node (lf 14161240211) (lf 3244411) (lf 14161240211) (lf 14161240211)) (node (lf 3825655833) (lf 7896161322331974303790) (lf 3825655833) (lf 3825655833)) (node (lf 117112149942421) (lf 13557104714) (lf 117112149942421) (lf 117112149942421)) (lf 1684415537923154006)) (node (node (lf 120409073885339) (lf 6715326497336932417564) (lf 120409073885339) (lf 120409073885339)) (node (lf 12684992669) (lf 8855419050058031251528) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356763) (lf 7453223280784909303834) (lf 138003676356763) (lf 138003676356763)) (lf 139105067245757)) (node (node (lf 1044936279962452104) (lf 7896161312436369653788) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 116561924366468) (lf 1319054) (lf 116561924366468) (lf 116561924366468)) (node (lf 1826977) (lf 137452107808836) (lf 1826977) (lf 1826977)) (lf 3293467))) (node (node (node (lf 13624500363) (lf 3391835) (lf 13624500363) (lf 13624500363)) (node (lf 102816619602099) (lf 7600959370658021179432) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965261) (lf 1157536166317735978) (lf 7583965261) (lf 7583965261)) (lf 16175194287)) (node (node (lf 99516339658901) (lf 3539327) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622825) (lf 9372080995515052818484) (lf 16711622825) (lf 16711622825)) (node (lf 7986667603) (lf 1098959682469265428) (lf 7986667603) (lf 7986667603)) (lf 66528440393833)) (node (node (lf 10478164998020239958042) (lf 7822176177757792567324) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819325087) (lf 9298140911126400680014) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 8560090975604278968346) (lf 6241755165) (lf 6241755165)) (lf 140204578889967)) (node (node (lf 1417261) (lf 7379454321087469649950) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 1062938032678469652) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 134155988795496) (lf 1908841) (lf 1908841)) (lf 3457321))) (node (node (node (lf 918820095555354756) (lf 3211625) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 103915996995749) (lf 9298122875837170237480) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728595) (lf 1157552661139882058) (lf 1728595) (lf 1728595)) (lf 111225898279994892218925104)) (node (node (lf 14429708441) (lf 9371864802941729341456) (lf 14429708441) (lf 14429708441)) (node (lf 105015911276715) (lf 7527172404258653405242) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385241) (lf 14094024786) (lf 5973385241) (lf 5973385241)) (lf 2056315)) (node (node (lf 270367) (lf 6862999529118679597084) (lf 270367) (lf 270367)) (node (lf 401441) (lf 9298276037806919712880) (lf 401441) (lf 401441)) (node (lf 6376087583) (lf 8781415881189735350308) (lf 6376087583) (lf 6376087583)) (lf 2105597)) (node (node (lf 15906218155) (lf 8043600158137004769310) (lf 15906218155) (lf 15906218155)) (node (lf 119860593516682) (lf 1044923634571608090) (lf 119860593516682) (lf 119860593516682)) (node (lf 136905372803241) (lf 9224281861844227407922) (lf 136905372803241) (lf 136905372803241)) (lf 3326259)))) (node (node (node (node (lf 1220741) (lf 3342661) (lf 1220741) (lf 1220741)) (node (lf 1071953480082866318) (lf 9298122870339612098590) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 130306960629957) (lf 13557309514) (lf 130306960629957) (lf 130306960629957)) (lf 68727060930637)) (node (node (lf 14026940559) (lf 3211639) (lf 14026940559) (lf 14026940559)) (node (lf 65424767508531) (lf 8043618181331607306286) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327135158293) (lf 90169484050468) (lf 64327135158293) (lf 64327135158293)) (lf 139104933028021)) (node (node (lf 50029859676187) (lf 9298059816646293913624) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074909) (lf 9298140900131284402234) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694811) (lf 127553281785876) (lf 67626072694811) (lf 67626072694811)) (lf 139654822838458)) (node (node (lf 1384489) (lf 9371783744745506291740) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 141301338144850) (lf 46734412161093) (lf 46734412161093)) (node (lf 778273) (lf 129754318340146) (lf 778273) (lf 778273)) (lf 3178773))) (node (node (node (lf 900812294115631236) (lf 3195219) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11879702673) (lf 9297942731852075089960) (lf 11879702673) (lf 11879702673)) (node (lf 122609439694991) (lf 15973228654) (lf 122609439694991) (lf 122609439694991)) (lf 1135039063399170220)) (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639541) (lf 8855419035764380090414) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771093) (lf 15973023854) (lf 134704738771093) (lf 134704738771093)) (lf 17114800375)) (node (node (lf 120409073868947) (lf 7600770212876601507868) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341815) (lf 9372081006510169096264) (lf 4228341815) (lf 4228341815)) (node (lf 138003407790235) (lf 97866870046746) (lf 138003407790235) (lf 138003407790235)) (lf 9445872513900345131196)) (node (node (lf 32438747504683) (lf 8855401011470265925660) (lf 32438747504683) (lf 32438747504683)) (node (lf 712783) (lf 127554154512488) (lf 712783) (lf 712783)) (node (lf 1810593) (lf 130855440597066) (lf 1810593) (lf 1810593)) (lf 3440925))) (node (node (node (lf 13758603403) (lf 3440993) (lf 13758603403) (lf 13758603403)) (node (lf 102266662445202) (lf 9371846801737359360040) (lf 102266662445202) (lf 102266662445202)) (node (lf 7583965201) (lf 1157562554597195818) (lf 7583965201) (lf 7583965201)) (lf 17114718415)) (node (node (lf 117110136316053) (lf 7822122127965194256400) (lf 117110136316053) (lf 117110136316053)) (node (lf 67624059232283) (lf 7822347328837284118582) (lf 67624059232283) (lf 67624059232283)) (node (lf 16577667287) (lf 945840593673273370) (lf 16577667287) (lf 16577667287)) (lf 113643749955258445950812216)) (node (node (lf 8117414157133615939732) (lf 9371702679952213475356) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17114325175) (lf 9371909876321398472788) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 9224443978236673507354) (lf 16980353243) (lf 16980353243)) (lf 140204578824383)) (node (node (lf 59926403964965) (lf 8043537107742221467678) (lf 59926403964965) (lf 59926403964965)) (node (lf 58829979623499) (lf 1125988427461771284) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500509225) (lf 134156257230956) (lf 66527500509225) (lf 66527500509225)) (lf 3244331))) (node (node (node (lf 918828892453732484) (lf 3211631) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 134702322573477) (lf 9372026945722454507560) (lf 134702322573477) (lf 134702322573477)) (node (lf 185823505580115) (lf 1157552661676752978) (lf 185823505580115) (lf 185823505580115)) (lf 132507057856721)) (node (node (lf 14429905055) (lf 9298239956233342550032) (lf 14429905055) (lf 14429905055)) (node (lf 138001528610971) (lf 9150485882748046737466) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384981) (lf 16375726196) (lf 14564384981) (lf 14564384981)) (lf 68727732002907)) (node (node (lf 1319071) (lf 6863008536317934354460) (lf 1319071) (lf 1319071)) (node (lf 1564857) (lf 17248092193) (lf 1564857) (lf 1564857)) (node (lf 8523604047) (lf 8560235096289913225252) (lf 8523604047) (lf 8523604047)) (lf 3252619)) (node (node (lf 12684992677) (lf 7822257243650597011486) (lf 12684992677) (lf 12684992677)) (node (lf 51132458688581) (lf 1157555956453589018) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449976939) (lf 8781713139655863271498) (lf 7449976939) (lf 7449976939)) (lf 3424567)))) (node (node (node (node (lf 13221666949) (lf 3457353) (lf 13221666949) (lf 13221666949)) (node (lf 3288719405) (lf 9298140884738121613342) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132676) (lf 14094180434) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13429788193594314408012)) (node (node (lf 1220755) (lf 3408249) (lf 1220755) (lf 1220755)) (node (lf 12416639155) (lf 9371783754641110941742) (lf 12416639155) (lf 12416639155)) (node (lf 102762974726248130400518164) (lf 10335879194) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 138555110105268)) (node (node (lf 1270064576834273307) (lf 9298122867041077215256) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8389107741) (lf 9372026955618059157562) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139091) (lf 135249863294996) (lf 138003542139091) (lf 138003542139091)) (lf 68727329366077)) (node (node (lf 97318121808009) (lf 9371846795140289593372) (lf 97318121808009) (lf 97318121808009)) (node (lf 178126521466949) (lf 134151224230004) (lf 178126521466949) (lf 178126521466949)) (node (lf 1056857) (lf 137450899849266) (lf 1056857) (lf 1056857)) (lf 3375385))) (node (node (node (lf 1269899) (lf 3342675) (lf 1269899) (lf 1269899)) (node (lf 11879653521) (lf 7822239234749645635624) (lf 11879653521) (lf 11879653521)) (node (lf 999913480378728590) (lf 17248977012) (lf 999913480378728590) (lf 999913480378728590)) (lf 62129856700463)) (node (node (lf 1243039680132481045) (lf 3506557) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12416639157) (lf 9372080992216517935150) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834406084) (lf 882798994580340778) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16712130743)) (node (node (lf 8043618172539944263818) (lf 8855148809891132719132) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228309039) (lf 9372026965513663807564) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029609626) (lf 127553684439066) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2089087)) (node (node (lf 1342130966160048171) (lf 9150566931048665137180) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 12101532535098593321028) (lf 9932382228) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2105553) (lf 127557442535506) (lf 2105553) (lf 2105553)) (lf 3490079))) (node (node (node (lf 13758505093) (lf 3539297) (lf 13758505093) (lf 13758505093)) (node (lf 64324987412517) (lf 8855364989270316662824) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448465) (lf 1157562555134066738) (lf 14027448465) (lf 14027448465)) (lf 1144046262788145326)) (node (node (lf 7822122132367603810436) (lf 9297861653864642740240) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 67623924949019) (lf 8855392018564662329398) (lf 67623924949019) (lf 67623924949019)) (node (lf 1108007568621101266) (lf 882795696448110628) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 136905775554777)) (node (node (lf 1288081174635479071) (lf 9297933718055750565916) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 516157) (lf 9298140915524447191126) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 111061680865316) (lf 14832803997) (lf 14832803997)) (lf 9445881521099197104318)) (node (node (lf 97318390292645) (lf 8043555122140730982430) (lf 97318390292645) (lf 97318390292645)) (node (lf 1486246157188972619) (lf 17248239642) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1621361843598065704) (lf 135255903092846) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3391789))) (node (node (node (lf 113811198828687) (lf 3408241) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702591025301) (lf 7379535393577343860780) (lf 134702591025301) (lf 134702591025301)) (node (lf 120410819158163) (lf 1157554862176436328) (lf 120410819158163) (lf 120410819158163)) (lf 9445818464106941382832)) (node (node (lf 117659959279768) (lf 7895909108658213191704) (lf 117659959279768) (lf 117659959279768)) (node (lf 138001260044443) (lf 9298077849736501100602) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564368585) (lf 1125997772907954226) (lf 14564368585) (lf 14564368585)) (lf 69827243630651)) (node (node (lf 1351717) (lf 8043600157037493141532) (lf 1351717) (lf 1351717)) (node (lf 1548473) (lf 141303082745889) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 111062083518506) (lf 14967070927) (lf 14967070927)) (lf 3416479)) (node (node (lf 8707709976289488486564) (lf 9150422816960100646942) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 11006910500) (lf 114912724082885) (lf 114912724082885)) (lf 8255299691) (lf 3375425))))) (node (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 97318524510351) (lf 8043699237328807100446) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980293) (lf 17248370730) (lf 13758980293) (lf 13758980293)) (lf 7181262891)) (node (node (lf 927837191354310794) (lf 3539313) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 6936804533563976614036) (lf 9371864818334892130348) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119861130453138) (lf 1157555961956515948) (lf 119861130453138) (lf 119861130453138)) (lf 66528305913909)) (node (node (lf 10330573028833030774804) (lf 6641584554839210524696) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 9224218816401005428890) (lf 9371873833230728282170) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1794139) (lf 9002749779680795328532) (lf 1794139) (lf 1794139)) (lf 140204713140443)) (node (node (lf 160532187643941) (lf 7527109337371195686940) (lf 160532187643941) (lf 160532187643941)) (node (lf 1515681) (lf 1114145) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 134151828045866) (lf 14967038111) (lf 14967038111)) (lf 3383707))) (node (node (node (lf 110512261111941) (lf 3293515) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288702993) (lf 6715398561528040243240) (lf 3288702993) (lf 3288702993)) (node (lf 7449731147) (lf 15570313320) (lf 7449731147) (lf 7449731147)) (lf 139104396091565)) (node (node (lf 1466515) (lf 3539321) (lf 1466515) (lf 1466515)) (node (lf 1107989974287311026) (lf 9371864819434403758126) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 134705007206611) (lf 11409621034) (lf 134705007206611) (lf 134705007206611)) (lf 69827109511255)) (node (node (lf 120407060603027) (lf 6346391615862070296604) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685058221) (lf 7896161336625625464904) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356819) (lf 9002920916466635718676) (lf 138003676356819) (lf 138003676356819)) (lf 114852675792886373586534460)) (node (node (lf 828759099802157192) (lf 8043708243428550230044) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 954875284611965060) (lf 84671925854234) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1827033) (lf 130855037943876) (lf 1827033) (lf 1827033)) (lf 3522841))) (node (node (node (lf 13624270987) (lf 3490133) (lf 13624270987) (lf 13624270987)) (node (lf 168228903354419) (lf 8043618178033072422952) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965263) (lf 16778535034) (lf 7583965263) (lf 7583965263)) (lf 13503584176538449985582)) (node (node (lf 99516339626131) (lf 3441023) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622745) (lf 8855392017465150701620) (lf 12416622745) (lf 12416622745)) (node (lf 5973401683) (lf 1126010966644834378) (lf 5973401683) (lf 5973401683)) (lf 16577650871)) (node (node (lf 51129237069845) (lf 6715371533333206204444) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341855) (lf 9150548944137946316878) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 137449289236506) (lf 8389369941) (lf 8389369941)) (lf 115457138711704186634616894)) (node (node (lf 95669055742090) (lf 9372080982320913285148) (lf 95669055742090) (lf 95669055742090)) (node (lf 1044953874766045380) (lf 945837291111456788) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 2023657) (lf 137453047332946) (lf 2023657) (lf 2023657)) (lf 3309861))) (node (node (node (lf 13758734469) (lf 3309923) (lf 13758734469) (lf 13758734469)) (node (lf 101716973740197) (lf 9298113868637915480104) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027399313) (lf 1126007669787672644) (lf 14027399313) (lf 14027399313)) (lf 111225898279995991999184944)) (node (node (lf 10671562899) (lf 9371765723749927010320) (lf 10671562899) (lf 10671562899)) (node (lf 138001394393267) (lf 9372026953419035902006) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973401625) (lf 11946541106) (lf 5973401625) (lf 5973401625)) (lf 9445854497302812229816)) (node (node (lf 14966841503) (lf 8855220867485170778140) (lf 14966841503) (lf 14966841503)) (node (lf 499761) (lf 9150666044325327929434) (lf 499761) (lf 499761)) (node (lf 6376087639) (lf 134151425392676) (lf 6376087639) (lf 6376087639)) (lf 1056889)) (node (node (lf 130303739125925) (lf 8043591150937750011934) (lf 130303739125925) (lf 130303739125925)) (node (lf 981897982156300426) (lf 909815645750247450) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16712016041) (lf 8707773023381373927466) (lf 16712016041) (lf 16712016041)) (lf 3195187)))) (node (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971407) (lf 8043735266125826129950) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323589) (lf 13153894433) (lf 130306155323589) (lf 130306155323589)) (lf 68726792478797)) (node (node (lf 1225023082331373585) (lf 3277173) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 9002857884217955877012) (lf 9372026947921477763116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51132995625029) (lf 1126030759531855982) (lf 51132995625029) (lf 51132995625029)) (lf 1675405039931916340)) (node (node (lf 7969822190145161560200) (lf 8043618169236979400728) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4094124061) (lf 9371909862027747311674) (lf 4094124061) (lf 4094124061)) (node (lf 67626341195859) (lf 107762072190996) (lf 67626341195859) (lf 67626341195859)) (lf 139654890217658)) (node (node (lf 94569275629700) (lf 8855274910680699322396) (lf 94569275629700) (lf 94569275629700)) (node (lf 2105505) (lf 107762945163332) (lf 2105505) (lf 2105505)) (node (lf 778333) (lf 111062620389426) (lf 778333) (lf 778333)) (lf 3457297))) (node (node (node (lf 110512261243017) (lf 3359055) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703057) (lf 7895990182247599030312) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 15838748780) (lf 114912858300559) (lf 114912858300559)) (lf 138554573168812)) (node (node (lf 14161436819) (lf 3277179) (lf 14161436819) (lf 14161436819)) (node (lf 8120639543) (lf 8855392014166615818286) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319253) (lf 14093975634) (lf 134704470319253) (lf 134704470319253)) (lf 1684415537923153974)) (node (node (lf 102815008776331) (lf 6862900449926877265948) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091053) (lf 9298239987019668127816) (lf 16980091053) (lf 16980091053)) (node (lf 138003407855819) (lf 7748371185964799000602) (lf 138003407855819) (lf 138003407855819)) (lf 139105067180253)) (node (node (lf 1044936280432255112) (lf 8043735265026314502172) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 5839118409) (lf 1163393) (lf 5839118409) (lf 5839118409)) (node (lf 1810649) (lf 115462277578826) (lf 1810649) (lf 1810649)) (lf 3326235))) (node (node (node (lf 11611021451) (lf 3318163) (lf 11611021451) (lf 11611021451)) (node (lf 102816485367955) (lf 7896107275837910876200) (lf 102816485367955) (lf 102816485367955)) (node (lf 5436448785) (lf 1157552658992398378) (lf 5436448785) (lf 5436448785)) (lf 140203907735759)) (node (node (lf 117108525703317) (lf 7895891089861657165840) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622809) (lf 8043618185729653817398) (lf 16711622809) (lf 16711622809)) (node (lf 12618104422856315822162) (lf 10335928346) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 66528440295513)) (node (node (lf 10478164998020239958036) (lf 7895963154052764991516) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 17114325179) (lf 9298239990318203011150) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 8707773014585280905242) (lf 8389369885) (lf 8389369885)) (lf 140204578889951)) (node (node (lf 26941055131685) (lf 7600815249972386922526) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 1071945231933227028) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 135255500439656) (lf 66528037642313) (lf 66528037642313)) (lf 3506473))) (node (node (node (lf 918828891648376964) (lf 3359083) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 103915996995733) (lf 9371909852132142661672) (lf 103915996995733) (lf 103915996995733)) (node (lf 50033618231379) (lf 1157554860163170378) (lf 50033618231379) (lf 50033618231379)) (lf 132507192107241)) (node (node (lf 14429905049) (lf 9298086833846011674640) (lf 14429905049) (lf 14429905049)) (node (lf 138001528610995) (lf 7896107285733515526202) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901705) (lf 15570419816) (lf 8120901705) (lf 8120901705)) (lf 69827377979499)) (node (node (lf 270365) (lf 7822230220953321111580) (lf 270365) (lf 270365)) (node (lf 1056817) (lf 9372063014101892137072) (lf 1056817) (lf 1056817)) (node (lf 6376054863) (lf 7748434241857140441124) (lf 6376054863) (lf 6376054863)) (lf 2105593)) (node (node (lf 11879686309) (lf 7379535385880762466334) (lf 11879686309) (lf 11879686309)) (node (lf 1679437) (lf 1062938033081122842) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 8560235103986494619698) (lf 132506789159081) (lf 132506789159081)) (lf 3391797)))) (node (node (node (node (lf 1351813) (lf 3211591) (lf 1351813) (lf 1351813)) (node (lf 1071961176731410574) (lf 9371909846634584522782) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832738501) (lf 13557047370) (lf 14832738501) (lf 14832738501)) (lf 68727060930605)) (node (node (lf 11879456905) (lf 3252619) (lf 11879456905) (lf 11879456905)) (node (lf 65425170161715) (lf 8855274920576303972398) (lf 65425170161715) (lf 65425170161715)) (node (lf 48933972254741) (lf 1163400) (lf 48933972254741) (lf 48933972254741)) (lf 136905641074869)) (node (node (lf 50031738724379) (lf 9371864807339775852568) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107765) (lf 9371927876426256826426) (lf 8389107765) (lf 8389107765)) (node (lf 67626072629275) (lf 129752305074196) (lf 67626072629275) (lf 67626072629275)) (lf 2072701)) (node (node (lf 57727649128485) (lf 7896107269240841109532) (lf 57727649128485) (lf 57727649128485)) (node (lf 1459212463857270853) (lf 141302814539880) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 761945) (lf 130853829984306) (lf 761945) (lf 761945)) (lf 3277077))) (node (node (node (lf 900812294652502148) (lf 3227987) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16174686383) (lf 9371729708147047514152) (lf 16174686383) (lf 16174686383)) (node (lf 131405532717199) (lf 15972966510) (lf 131405532717199) (lf 131405532717199)) (lf 1957999)) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825541145) (lf 9371927869829187059758) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206597) (lf 16375677044) (lf 134705007206597) (lf 134705007206597)) (lf 140204444672215)) (node (node (lf 6862900449933387776138) (lf 7822131141761518780444) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341807) (lf 9371873843126332932172) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675210) (lf 107762474844186) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445872513900345000124)) (node (node (lf 58827831877675) (lf 9298122869240100470812) (lf 58827831877675) (lf 58827831877675)) (node (lf 179226167328840) (lf 141302814589032) (lf 179226167328840) (lf 179226167328840)) (node (lf 1777873) (lf 134153975529546) (lf 1777873) (lf 1777873)) (lf 3473693))) (node (node (node (lf 13758734475) (lf 3473761) (lf 13758734475) (lf 13758734475)) (node (lf 102266796662930) (lf 9371864816135868874792) (lf 102266796662930) (lf 102266796662930)) (node (lf 14027448525) (lf 1157540564901183538) (lf 14027448525) (lf 14027448525)) (lf 17114718383)) (node (node (lf 117110136348821) (lf 7895909104260166680592) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576115755) (lf 9298086854736732602422) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804653068499) (lf 1044919785475604506) (lf 135804653068499) (lf 135804653068499)) (lf 113643749955258445145505848)) (node (node (lf 1302559) (lf 6862963500321660567580) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 9298239993616737894484) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 93469494558756) (lf 14832853149) (lf 14832853149)) (lf 140204578693311)) (node (node (lf 59927477723179) (lf 8855193846986918133790) (lf 59927477723179) (lf 59927477723179)) (node (lf 1486237360290627659) (lf 10335035418) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621361844068098120) (lf 135255768875116) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3260715))) (node (node (node (lf 87420906365067) (lf 3244399) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322573461) (lf 9372062974519473537064) (lf 134702322573461) (lf 134702322573461)) (node (lf 185823505596499) (lf 1157554860700041298) (lf 185823505596499) (lf 185823505596499)) (lf 132507057856689)) (node (node (lf 100066162573458) (lf 9372080975723843518480) (lf 100066162573458) (lf 100066162573458)) (node (lf 102816351084699) (lf 9298059835337991585850) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384969) (lf 16509943926) (lf 14564384969) (lf 14564384969)) (lf 68727732002875)) (node (node (lf 1319069) (lf 7379517370382741323804) (lf 1319069) (lf 1319069)) (node (lf 1564849) (lf 10805690497) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 8781596025174830497828) (lf 6375989279) (lf 6375989279)) (lf 3285391)) (node (node (lf 130304812884133) (lf 7896044219945569435678) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710789) (lf 1157560354500165658) (lf 59928551710789) (lf 59928551710789)) (lf 8255283307) (lf 3522871)))) (node (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (node (lf 3288719401) (lf 9371927861033094037534) (lf 3288719401) (lf 3288719401)) (node (lf 1695823) (lf 14093918290) (lf 1695823) (lf 1695823)) (lf 13429788193594314407980)) (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669491) (lf 7600959373956556062766) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307530437) (lf 11006967844) (lf 119311307530437) (lf 119311307530437)) (lf 136355885252788)) (node (node (lf 1270064576834289691) (lf 9371909843336049639448) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685107381) (lf 9372062984415078187066) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439131) (lf 137448886583316) (lf 121510733439131) (lf 121510733439131)) (lf 114852675792889672658419804)) (node (node (lf 101716168319113) (lf 8043699236229295472668) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111747322053) (lf 141303619846260) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056849) (lf 111063828348996) (lf 1056849) (lf 1056849)) (lf 3408153))) (node (node (node (lf 1400971) (lf 3375445) (lf 1400971) (lf 1400971)) (node (lf 16174686377) (lf 8855256902879259574312) (lf 16174686377) (lf 16174686377)) (node (lf 1071978771065200782) (lf 16509747233) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 69826438094895)) (node (node (lf 1243039680132513813) (lf 3539325) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416639145) (lf 9371765743541136310324) (lf 12416639145) (lf 12416639145)) (node (lf 8117540287063797563540) (lf 1044928581165973546) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905775308983)) (node (node (lf 8043618171440365453450) (lf 9150296715071022415900) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228309023) (lf 9372062994310682837068) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 129752707727386) (lf 6241869909) (lf 6241869909)) (lf 69827243729007)) (node (node (lf 1342130966965354539) (lf 9298140883638609985564) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 114912455598217) (lf 10805739540) (lf 114912455598217) (lf 114912455598217)) (node (lf 1712289) (lf 129756465823826) (lf 1712289) (lf 1712289)) (lf 3522847))) (node (node (node (lf 11611119761) (lf 3162467) (lf 11611119761) (lf 11611119761)) (node (lf 64324987412501) (lf 9298086847040151207976) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432137) (lf 909834887673495620) (lf 14027432137) (lf 14027432137)) (lf 1974385)) (node (node (lf 7822230220957885309074) (lf 6198817656675055681552) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 67623924883483) (lf 9298113876334496874550) (lf 67623924883483) (lf 67623924883483)) (node (lf 1777753) (lf 945846091231412260) (lf 1777753) (lf 1777753)) (lf 136905775554745)) (node (node (lf 10671579279) (lf 6862972507520915324956) (lf 10671579279) (lf 10671579279)) (node (lf 516153) (lf 9371927891819419615318) (lf 516153) (lf 516153)) (node (lf 16980353229) (lf 115459727441956) (lf 16980353229) (lf 16980353229)) (lf 9445881518900173848766)) (node (node (lf 11879686315) (lf 6862972508620426952734) (lf 11879686315) (lf 11879686315)) (node (lf 120410416455883) (lf 1157518573057687578) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712081641) (lf 137454926381166) (lf 16712081641) (lf 16712081641)) (lf 3457325))) (node (node (node (lf 783713206245908618) (lf 3441009) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 103915996881045) (lf 7527109346167288709164) (lf 103915996881045) (lf 103915996881045)) (node (lf 120410953375891) (lf 1157555961688080488) (lf 120410953375891) (lf 120410953375891)) (lf 9445818463007429755056)) (node (node (lf 117659959279762) (lf 8043483061248158040088) (lf 117659959279762) (lf 117659959279762)) (node (lf 7010609527555859234970) (lf 9371864826031473524794) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16711885013) (lf 1044950571801182290) (lf 16711885013) (lf 16711885013)) (lf 69827243499579)) (node (node (lf 29140078370853) (lf 8855256896282189807644) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548465) (lf 134151224172660) (lf 1548465) (lf 1548465)) (node (lf 17114587355) (lf 115460130095146) (lf 17114587355) (lf 17114587355)) (lf 3449251)) (node (node (lf 1433647) (lf 9297996769550045495326) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 17248321572) (lf 130306155323595) (lf 130306155323595)) (lf 7449960523) (lf 3408193))))) (node (node (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 131403519221931) (lf 8043708244528061857822) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306960629963) (lf 11945787425) (lf 130306960629963) (lf 130306960629963)) (lf 109412288176133265261412394)) (node (node (lf 1187857) (lf 3178869) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759972) (lf 8043708252224643252268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 1157559260491448428) (lf 1744981) (lf 1744981)) (lf 68727329169461)) (node (node (lf 10268876937) (lf 8855193843688383250456) (lf 10268876937) (lf 10268876937)) (node (lf 9224227823600260169882) (lf 8043735281518988918842) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398278219) (lf 9076536755975767752724) (lf 51133398278219) (lf 51133398278219)) (lf 139105067032763)) (node (node (lf 160532187676709) (lf 7600896313666168111132) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105529) (lf 1319048) (lf 2105529) (lf 2105529)) (node (lf 17114587343) (lf 135251339690026) (lf 17114587343) (lf 17114587343)) (lf 3375377))) (node (node (node (lf 92919001391241) (lf 3342667) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703085) (lf 6862972514117985091624) (lf 7583703085) (lf 7583703085)) (node (lf 61029271330891) (lf 17248878696) (lf 61029271330891) (lf 61029271330891)) (lf 132507057627309)) (node (node (lf 1728659) (lf 3187075) (lf 1728659) (lf 1728659)) (node (lf 3825655861) (lf 8855364992568851546158) (lf 3825655861) (lf 3825655861)) (node (lf 121510330785941) (lf 11946491954) (lf 121510330785941) (lf 121510330785941)) (lf 66528440148023)) (node (node (lf 102814874558603) (lf 6420178592157042720796) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685058205) (lf 9298113886230101524552) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066907) (lf 9003083046053221351444) (lf 122610245066907) (lf 122610245066907)) (lf 139105067245805)) (node (node (lf 1044936280432255140) (lf 8855364982673246896156) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 112163609419908) (lf 141297580097562) (lf 112163609419908) (lf 112163609419908)) (node (lf 1827025) (lf 134153572876356) (lf 1827025) (lf 1827025)) (lf 3244315))) (node (node (node (lf 11476885643) (lf 3539285) (lf 11476885643) (lf 11476885643)) (node (lf 168229171789875) (lf 8855274917277769089064) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465169) (lf 17249026170) (lf 5436465169) (lf 5436465169)) (lf 17114734831)) (node (node (lf 117108525670547) (lf 3473791) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622837) (lf 9150539922645040398388) (lf 16711622837) (lf 16711622837)) (node (lf 65426915254355) (lf 1126029658342506604) (lf 65426915254355) (lf 65426915254355)) (lf 1144050661371592886)) (node (node (lf 10478164982626875818004) (lf 6862945485923151052828) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12819325111) (lf 9298122896727891165262) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 7453250302382673575962) (lf 6241820701) (lf 6241820701)) (lf 115457138711704186097745982)) (node (node (lf 102266125508746) (lf 6420223629252828135454) (lf 102266125508746) (lf 102266125508746)) (node (lf 972891882211803272) (lf 1044923634168954900) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2023663) (lf 129757942218856) (lf 2023663) (lf 2023663)) (lf 3326245))) (node (node (node (lf 13758734493) (lf 3342691) (lf 13758734493) (lf 13758734493)) (node (lf 101716973740181) (lf 9371900844932887904296) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948497) (lf 1157562556342026308) (lf 16174948497) (lf 16174948497)) (lf 111225898279995991998988336)) (node (node (lf 12282175635) (lf 8043618164838932889616) (lf 12282175635) (lf 12282175635)) (node (lf 138001394393259) (lf 9372062982216054931510) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973385289) (lf 13154500676) (lf 5973385289) (lf 5973385289)) (lf 9445854497302006923448)) (node (node (lf 8191210140627843104910) (lf 9297942725255005323292) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 466993) (lf 9372026973210245202010) (lf 466993) (lf 466993)) (node (lf 6376087631) (lf 135250937036836) (lf 6376087631) (lf 6376087631)) (lf 1056881)) (node (node (lf 12684992683) (lf 6863008537417445982238) (lf 12684992683) (lf 12684992683)) (node (lf 113263389532298) (lf 1157536165243994138) (lf 113263389532298) (lf 113263389532298)) (node (lf 15638012073) (lf 8781559999676346351658) (lf 15638012073) (lf 15638012073)) (lf 3277107)))) (node (node (node (node (lf 11074084997) (lf 3260741) (lf 11074084997) (lf 11074084997)) (node (lf 855780697969082510) (lf 8855392005370522796062) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 14027432133) (lf 17248583748) (lf 14027432133) (lf 14027432133)) (lf 68726792478765)) (node (node (lf 1225023082331373585) (lf 3309941) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 9002857885867424645268) (lf 9372080991117006307372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135158341) (lf 1157562559160598638) (lf 64327135158341) (lf 64327135158341)) (lf 1675407238955171892)) (node (node (lf 1269787) (lf 7896107267041817853976) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 8855419042361449857082) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694859) (lf 111060607123476) (lf 67626072694859) (lf 67626072694859)) (lf 1144052860663316666)) (node (node (lf 98967322140804) (lf 9150422815860589019164) (lf 98967322140804) (lf 98967322140804)) (node (lf 9445588753034933305504) (lf 141300398620740) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778329) (lf 115460666966066) (lf 778329) (lf 778329)) (lf 3490065))) (node (node (node (lf 756688309946753156) (lf 3457359) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879702701) (lf 8043564134837543878696) (lf 11879702701) (lf 11879702701)) (node (lf 131405666967695) (lf 17248911468) (lf 131405666967695) (lf 131405666967695)) (lf 131957301805228)) (node (node (lf 1220629) (lf 3309947) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 9371900848231422787630) (lf 3825639465) (lf 3825639465)) (node (lf 134704738771141) (lf 15570370664) (lf 134704738771141) (lf 134704738771141)) (lf 1684412239320891446)) (node (node (lf 120407194820747) (lf 7379409283991684235292) (lf 120407194820747) (lf 120407194820747)) (node (lf 16980091037) (lf 9372026963314640552008) (lf 16980091037) (lf 16980091037)) (node (lf 120410684874907) (lf 8781388854094412939290) (lf 120410684874907) (lf 120410684874907)) (lf 139105067180221)) (node (node (lf 8560118009301034107016) (lf 8855392004271011168284) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 647241) (lf 2105486) (lf 647241) (lf 647241)) (node (lf 1810641) (lf 127556905664586) (lf 1810641) (lf 1810641)) (lf 3375389))) (node (node (node (lf 13758505099) (lf 3375457) (lf 13758505099) (lf 13758505099)) (node (lf 102266796671155) (lf 8855337967672552390696) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965257) (lf 1157554858015686698) (lf 7583965257) (lf 7583965257)) (lf 140203907735727)) (node (node (lf 99516071190661) (lf 5829873768000938803216) (lf 99516071190661) (lf 99516071190661)) (node (lf 1531963) (lf 9371846809433940754486) (lf 1531963) (lf 1531963)) (node (lf 135804250415315) (lf 765696608578125850) (lf 135804250415315) (lf 135804250415315)) (lf 66528440295481)) (node (node (lf 10537361557) (lf 8043537106642709839900) (lf 10537361557) (lf 10537361557)) (node (lf 12819292335) (lf 9372081009808703979598) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 8560235090792355086362) (lf 14832853205) (lf 14832853205)) (lf 140204578889919)) (node (node (lf 59926672416811) (lf 7822176178857304195102) (lf 59926672416811) (lf 59926672416811)) (node (lf 50033081294923) (lf 1157559254585868308) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642281) (lf 137454523727976) (lf 66528037642281) (lf 66528037642281)) (lf 3522857))) (node (node (node (lf 918828892453732490) (lf 3178861) (lf 918828892453732490) (lf 918828892453732490)) (node (lf 134702859460787) (lf 8855419032465845207080) (lf 134702859460787) (lf 134702859460787)) (node (lf 1522266157846528083) (lf 1157555959674814538) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 132507192107217)) (node (node (lf 12282224787) (lf 9298113855443775946768) (lf 12282224787) (lf 12282224787)) (node (lf 105015911211163) (lf 8043681238323460374586) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973286937) (lf 15838855276) (lf 5973286937) (lf 5973286937)) (lf 69827377979483)) (node (node (lf 270361) (lf 8043591149838238384156) (lf 270361) (lf 270361)) (node (lf 96718788214909369626001440) (lf 9372081028500401651824) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 7748515306650433257508) (lf 8523604055) (lf 8523604055)) (lf 2105585)) (node (node (lf 130304007577765) (lf 7527109338470707314718) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921925) (lf 1157554856941944858) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835670185) (lf 9224443991430813040690) (lf 136904835670185) (lf 136904835670185)) (lf 3424565)))) (node (node (node (node (lf 1613957) (lf 3293511) (lf 1613957) (lf 1613957)) (node (lf 1071961176664260750) (lf 8855419026968287068190) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15906480325) (lf 17248632906) (lf 15906480325) (lf 15906480325)) (lf 62129722466349)) (node (node (lf 14026940553) (lf 3277175) (lf 14026940553) (lf 14026940553)) (node (lf 1396149973103861810) (lf 9150422825756193669166) (lf 1396149973103861810) (lf 1396149973103861810)) (node (lf 64327135043605) (lf 93468018933802) (lf 64327135043605) (lf 64327135043605)) (lf 139104664330421)) (node (node (lf 50031738740763) (lf 7896134288639582126104) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094009373) (lf 9150666026733141884986) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357895706) (lf 130851816718356) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 68727732084845)) (node (node (lf 1333122668064800809) (lf 8043681221830785957916) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 178125984563269) (lf 141303082975340) (lf 178125984563269) (lf 178125984563269)) (node (lf 761937) (lf 134152364916786) (lf 761937) (lf 761937)) (lf 3293461))) (node (node (node (lf 900812294652559497) (lf 3277139) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879686313) (lf 7822230227550390878248) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491791) (lf 17248927854) (lf 131406606491791) (lf 131406606491791)) (lf 69826572574799)) (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639529) (lf 9150666020136072118318) (lf 8120639529) (lf 8120639529)) (node (lf 121510330671253) (lf 16509894774) (lf 121510330671253) (lf 121510330671253)) (lf 140204444672183)) (node (node (lf 8043492070650799079562) (lf 7895918118056491204636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228341791) (lf 9371900864724097204300) (lf 4228341791) (lf 4228341791)) (node (lf 8191345281055680184474) (lf 111061009776666) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445872513899808129212)) (node (node (lf 58827831894059) (lf 9371909845535072895004) (lf 58827831894059) (lf 58827831894059)) (node (lf 1646665) (lf 141303217242222) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 135253487173706) (lf 2105561) (lf 2105561)) (lf 3490077))) (node (node (node (lf 10537279621) (lf 3490145) (lf 10537279621) (lf 10537279621)) (node (lf 1482805) (lf 7822347321140702724136) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 1157552659529269298) (lf 14027448521) (lf 14027448521)) (lf 16040714415)) (node (node (lf 117110136283269) (lf 8043483056850111528976) (lf 117110136283269) (lf 117110136283269)) (node (lf 32439015923739) (lf 9371873831031705026614) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967038163) (lf 1098962981004148762) (lf 14967038163) (lf 14967038163)) (lf 113643749955257345633878072)) (node (node (lf 52231030431771) (lf 7895981168451274506268) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325167) (lf 9372026969911710318676) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 97867541135396) (lf 14832804045) (lf 14832804045)) (lf 9445881521099734106302)) (node (node (lf 11068532865974057410602) (lf 9297915704756752678942) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1486246156383649867) (lf 10805788698) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1621361844068098088) (lf 137454792163436) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3309867))) (node (node (node (lf 113810124972175) (lf 3285391) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716973625493) (lf 9372080988917983051816) (lf 101716973625493) (lf 101716973625493)) (node (lf 120410953392339) (lf 1157555960211685458) (lf 120410953392339) (lf 120410953392339)) (lf 9445818464107210014928)) (node (node (lf 117658348617874) (lf 5829873772398985314328) (lf 117658348617874) (lf 117658348617874)) (node (lf 138001260109995) (lf 9371846811632964010042) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711885015) (lf 16778379386) (lf 16711885015) (lf 16711885015)) (lf 68727731871803)) (node (node (lf 1319065) (lf 7822239228152575868956) (lf 1319065) (lf 1319065)) (node (lf 1564833) (lf 88520619204628) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 97867943788586) (lf 8523603999) (lf 8523603999)) (lf 3318163)) (node (node (lf 15906218149) (lf 8043618172535514284062) (lf 15906218149) (lf 15906218149)) (node (lf 59929625469003) (lf 1157562553523453978) (lf 59929625469003) (lf 59929625469003)) (lf 7315742795) (lf 3359035)))) (node (node (node (node (lf 84122371432581) (lf 3195211) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288719377) (lf 9298239963929923944478) (lf 3288719377) (lf 3288719377)) (node (lf 5436465227) (lf 17248698450) (lf 5436465227) (lf 5436465227)) (lf 13429734148749316948012)) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 12819292339) (lf 8855337970971087274030) (lf 12819292339) (lf 12819292339)) (node (lf 134704738771155) (lf 882795696045457444) (lf 134704738771155) (lf 134704738771155)) (lf 138554908508340)) (node (node (lf 87421711769747) (lf 9372026936926361485336) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107373) (lf 9372080998813587701818) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139083) (lf 9002776801278559600660) (lf 138003542139083) (lf 138003542139083)) (lf 114852675792889672658419772)) (node (node (lf 128104447385737) (lf 9371864809538799108124) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111478853765) (lf 135250735857782) (lf 117111478853765) (lf 117111478853765)) (node (lf 663585) (lf 115461874925636) (lf 663585) (lf 663585)) (lf 3424537))) (node (node (node (lf 1663115) (lf 3391829) (lf 1663115) (lf 1663115)) (node (lf 16174686353) (lf 9297978760649094119464) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 16510099574) (lf 1712209) (lf 1712209)) (lf 13503584177088541573198)) (node (node (lf 86321931657363) (lf 3359103) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416639129) (lf 8043618184630142189620) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406036) (lf 1071950178930245674) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114783959)) (node (node (lf 8043618172539877081226) (lf 9297870667660967264284) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341879) (lf 9372081008709192351820) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 130852219371546) (lf 6241869901) (lf 6241869901)) (lf 69826975227999)) (node (node (lf 1342130966965370923) (lf 9371927859933582409756) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 128107668906181) (lf 9933168660) (lf 128107668906181) (lf 128107668906181)) (node (lf 9445732885817342951584) (lf 130855977467986) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3178789))) (node (node (node (lf 13758734481) (lf 3195235) (lf 13758734481) (lf 13758734481)) (node (lf 64324987297813) (lf 9371873823335123632168) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948557) (lf 1157536168062566468) (lf 16174948557) (lf 16174948557)) (lf 62129856946281)) (node (node (lf 7822230218758660702340) (lf 6862900443329807499280) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94905178124558541550665770) (lf 9371900852629469298742) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973401685) (lf 1044925283033743396) (lf 5973401685) (lf 5973401685)) (lf 136905641238745)) (node (node (lf 12819095707) (lf 7822203199355556839452) (lf 12819095707) (lf 12819095707)) (node (lf 516145) (lf 9298239994716249522262) (lf 516145) (lf 516145)) (node (lf 14832738461) (lf 127554355527716) (lf 14832738461) (lf 14832738461)) (lf 2105473)) (node (node (lf 130304007577771) (lf 8043564129339985739806) (lf 130304007577771) (lf 130304007577771)) (node (lf 113813212455051) (lf 1157522971104264218) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175145161) (lf 135256305746036) (lf 16175145161) (lf 16175145161)) (lf 3506477))) (node (node (node (lf 927828394321764490) (lf 3457393) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 134702859460773) (lf 8043618180232095678508) (lf 134702859460773) (lf 134702859460773)) (node (lf 119861130461395) (lf 1157559260223012968) (lf 119861130461395) (lf 119861130461395)) (lf 2007157)) (node (node (lf 1253401) (lf 8855139800492854706200) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029098) (lf 8043708259921224646714) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564368537) (lf 1098993767329726546) (lf 14564368537) (lf 14564368537)) (lf 67627146502203)) (node (node (lf 1315079681447624741) (lf 9297978754052024352796) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1548449) (lf 137449759055994) (lf 1548449) (lf 1548449)) (node (lf 14967070879) (lf 127554758180906) (lf 14967070879) (lf 14967070879)) (lf 3482023)) (node (node (lf 61026184060971) (lf 9371783745845017919518) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027432139) (lf 1157552658589745188) (lf 14027432139) (lf 14027432139)) (lf 7449960491) (lf 3440961))))) (node (node (node (node (node (lf 9799024772) (lf 3178821) (lf 9799024772) (lf 9799024772)) (node (lf 105015105904783) (lf 9371873817837565493278) (lf 105015105904783) (lf 105015105904783)) (node (lf 14832738507) (lf 11946696754) (lf 14832738507) (lf 14832738507)) (lf 1941613)) (node (node (lf 149538950348817) (lf 3195253) (lf 149538950348817) (lf 149538950348817)) (node (lf 9002857885867424759956) (lf 7896161321232462676012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972369477) (lf 1126029660020228204) (lf 48933972369477) (lf 48933972369477)) (lf 1675407239156768852)) (node (node (lf 12416393353) (lf 9297915701458217795608) (lf 12416393353) (lf 12416393353)) (node (lf 4094124085) (lf 9371900854828492554298) (lf 4094124085) (lf 4094124085)) (node (lf 51133398278171) (lf 93468420816916) (lf 51133398278171) (lf 51133398278171)) (lf 140204578660539)) (node (node (lf 99517413531813) (lf 7822257242551085383708) (lf 99517413531813) (lf 99517413531813)) (node (lf 1450145) (lf 1114241) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 137450362978346) (lf 14966972575) (lf 14966972575)) (lf 3408145))) (node (node (node (lf 110511187435657) (lf 3391821) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288670225) (lf 7379481348182792060968) (lf 3288670225) (lf 3288670225)) (node (lf 12322920488879407095882) (lf 15838576673) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 139104127393965)) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (node (lf 3825655849) (lf 9150512897748741242926) (lf 3825655849) (lf 3825655849)) (node (lf 134704470319301) (lf 13154451524) (lf 134704470319301) (lf 134704470319301)) (lf 69826975031351)) (node (node (lf 120407060603019) (lf 6641539521041959993372) (lf 120407060603019) (lf 120407060603019)) (node (lf 16980091061) (lf 9298122893429356281928) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356811) (lf 90170288537626) (lf 138003676356811) (lf 138003676356811)) (lf 139105067245789)) (node (node (lf 1044931881915941000) (lf 9298086840443081441308) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 116561655931012) (lf 1163297) (lf 116561655931012) (lf 116561655931012)) (node (lf 2105567) (lf 135253084520516) (lf 2105567) (lf 2105567)) (lf 3277083))) (node (node (node (lf 13624369291) (lf 3424599) (lf 13624369291) (lf 13624369291)) (node (lf 168229171806259) (lf 9150422822457658785832) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436448841) (lf 1157522972178006058) (lf 5436448841) (lf 5436448841)) (lf 16175194319)) (node (node (lf 117110136283283) (lf 3506559) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416524441) (lf 9372026952319524274228) (lf 12416524441) (lf 12416524441)) (node (lf 6376054867) (lf 9933275156) (lf 6376054867) (lf 6376054867)) (lf 2039929)) (node (node (lf 85837127663781805736280084) (lf 7600815248872875294748) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325103) (lf 8855419053356566134862) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 8781415875692177211418) (lf 8389369933) (lf 8389369933)) (lf 115457138711701987074490430)) (node (node (lf 102266259726474) (lf 6862945487022662680606) (lf 102266259726474) (lf 102266259726474)) (node (lf 1044953874766045320) (lf 1157552657516003348) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16510730472) (lf 130857453863016) (lf 16510730472) (lf 16510730472)) (lf 3424553))) (node (node (node (lf 774704907479498884) (lf 3178857) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 134702591025331) (lf 8855401018067335692328) (lf 134702591025331) (lf 134702591025331)) (node (lf 8855378520966094717072) (lf 1157540566511796298) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 111225898279995991730552880)) (node (node (lf 14429659283) (lf 9298059812248247402512) (lf 14429659283) (lf 14429659283)) (node (lf 138001394393243) (lf 9372080996614564446262) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901717) (lf 13557153866) (lf 8120901717) (lf 8120901717)) (lf 9445854496202495295672)) (node (node (lf 1318945) (lf 9371729701549977747484) (lf 1318945) (lf 1318945)) (node (lf 1056825) (lf 9372081016405773746266) (lf 1056825) (lf 1056825)) (node (lf 8523604059) (lf 137449960325156) (lf 8523604059) (lf 8523604059)) (lf 2105599)) (node (node (lf 130304812884139) (lf 7822239229252087496734) (lf 130304812884139) (lf 130304812884139)) (node (lf 119860459298954) (lf 945840589646340122) (lf 119860459298954) (lf 119860459298954)) (node (lf 136905372803273) (lf 8781713122063677227050) (lf 136905372803273) (lf 136905372803273)) (lf 3309875)))) (node (node (node (node (lf 13221568645) (lf 3293509) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176731410602) (lf 8043744273325080887326) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 15906513101) (lf 13556596769) (lf 15906513101) (lf 15906513101)) (lf 59930564993069)) (node (node (lf 9731956873) (lf 3342709) (lf 9731956873) (lf 9731956873)) (node (lf 1499191) (lf 7822239238048180518958) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 1126035157578367094) (lf 46734814781461) (lf 46734814781461)) (lf 139104933028053)) (node (node (lf 32437673631771) (lf 8855337958876459368472) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074925) (lf 9150566947541339553850) (lf 4094074925) (lf 4094074925)) (node (lf 50033349713947) (lf 115458653700116) (lf 50033349713947) (lf 50033349713947)) (lf 138555311210682)) (node (node (lf 98967590576260) (lf 9297996768450533867548) (lf 98967590576260) (lf 98967590576260)) (node (lf 1613893) (lf 115459526557778) (lf 1613893) (lf 1613893)) (node (lf 778321) (lf 127555295051826) (lf 778321) (lf 778321)) (lf 3522833))) (node (node (node (lf 900803498022609028) (lf 3162451) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879702697) (lf 8855220874082240544808) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491851) (lf 15972810785) (lf 131406606491851) (lf 131406606491851)) (lf 138554371571884)) (node (node (lf 29139004497941) (lf 3375485) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639449) (lf 9298122879135705120814) (lf 3825639449) (lf 3825639449)) (node (lf 119311307415701) (lf 15838806124) (lf 119311307415701) (lf 119311307415701)) (lf 1684415537855774774)) (node (node (lf 120409073901723) (lf 7526983236581629083676) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 9372062992111659581512) (lf 1564735) (lf 1564735)) (node (lf 138003407855771) (lf 93468823470106) (lf 138003407855771) (lf 138003407855771)) (lf 9445872513900345131228)) (node (node (lf 1400875) (lf 9371900838335818137628) (lf 1400875) (lf 1400875)) (node (lf 712777) (lf 115459526606930) (lf 712777) (lf 712777)) (node (lf 2105565) (lf 129755928952906) (lf 2105565) (lf 2105565)) (lf 3391773))) (node (node (node (lf 11611119755) (lf 3408225) (lf 11611119755) (lf 11611119755)) (node (lf 100067639189650) (lf 9298059825442386935848) (lf 100067639189650) (lf 100067639189650)) (node (lf 5436416017) (lf 1157555957527330858) (lf 5436416017) (lf 5436416017)) (lf 132507191861423)) (node (node (lf 117108257235077) (lf 6862891436130552741904) (lf 117108257235077) (lf 117108257235077)) (node (lf 33539064487979) (lf 9371864823832450269238) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564384979) (lf 801725405597155354) (lf 14564384979) (lf 14564384979)) (lf 113643749955258445950943288)) (node (node (lf 12684861589) (lf 9297915703657241051164) (lf 12684861589) (lf 12684861589)) (node (lf 12819292319) (lf 9298122900026426048596) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 8781713113267584204826) (lf 14832853197) (lf 14832853197)) (lf 140204578824415)) (node (node (lf 33538124898341) (lf 7895963155152276619294) (lf 33538124898341) (lf 33538124898341)) (node (lf 58829174317131) (lf 1107974028952256532) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129453998121) (lf 130857722298476) (lf 62129453998121) (lf 62129453998121)) (lf 3162411))) (node (node (node (lf 918828892453683332) (lf 3244397) (lf 918828892453683332) (lf 918828892453683332)) (node (lf 99517816152213) (lf 9298239969427482083368) (lf 99517816152213) (lf 99517816152213)) (node (lf 185823237144659) (lf 1157562556744679498) (lf 185823237144659) (lf 185823237144659)) (lf 132507192107185)) (node (node (lf 14429708435) (lf 9298122862643030704144) (lf 14429708435) (lf 14429708435)) (node (lf 138001528610987) (lf 8855337977568157040698) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901657) (lf 15973073006) (lf 8120901657) (lf 8120901657)) (lf 69827377979451)) (node (node (lf 270353) (lf 9371756723147742019612) (lf 270353) (lf 270353)) (node (lf 1564861) (lf 9372081032898448162936) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 8781559996377811468324) (lf 6376054815) (lf 6376054815)) (lf 3187075)) (node (node (lf 15906250925) (lf 7600896314765679738910) (lf 15906250925) (lf 15906250925)) (node (lf 59928820162635) (lf 1071945232335880218) (lf 59928820162635) (lf 59928820162635)) (node (lf 1117024664621220008) (lf 9002920942854914785348) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3359031)))) (node (node (node (node (lf 11074183301) (lf 3424585) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 9150566932148176764958) (lf 1450033) (lf 1450033)) (node (lf 15906611405) (lf 14093533217) (lf 15906611405) (lf 15906611405)) (lf 68726792233005)) (node (node (lf 7674638256168252850312) (lf 3375481) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1396180759832100919) (lf 9297996778346138517550) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 102762974726248130400632852) (lf 9933226004) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 138555110105300)) (node (node (lf 1270046982769180699) (lf 7896161310237346398232) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8389107757) (lf 9298239979323086733370) (lf 8389107757) (lf 8389107757)) (node (lf 121510733439179) (lf 134150351650836) (lf 121510733439179) (lf 121510733439179)) (lf 68727329366109)) (node (node (lf 10920940896786848227364) (lf 8855337961075482624028) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 178126521434181) (lf 130852689346670) (lf 178126521434181) (lf 178126521434181)) (node (lf 729169) (lf 135251876560946) (lf 729169) (lf 729169)) (lf 3326229))) (node (node (node (lf 1171595) (lf 3293523) (lf 1171595) (lf 1171595)) (node (lf 16174686381) (lf 7379517376979811090472) (lf 16174686381) (lf 16174686381)) (node (lf 1071978771065200842) (lf 16375881844) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 69826572574767)) (node (node (lf 1243022086335823893) (lf 3473789) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8120639513) (lf 9298239972726016966702) (lf 8120639513) (lf 8120639513)) (node (lf 134704470204565) (lf 16778330234) (lf 134704470204565) (lf 134704470204565)) (lf 16712130775)) (node (node (lf 8043618172539944263826) (lf 8043492070646436053020) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 8523341883) (lf 9371927886321861476428) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029675162) (lf 115459056353306) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872510601273245884)) (node (node (lf 1342104577880981547) (lf 8855419025868775440412) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 7047028805) (lf 141303619895412) (lf 7047028805) (lf 7047028805)) (node (lf 1777825) (lf 137452510462026) (lf 1777825) (lf 1777825)) (lf 3359007))) (node (node (node (lf 11611021445) (lf 3514795) (lf 11611021445) (lf 11611021445)) (node (lf 29140480991253) (lf 7896134297435675148328) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948559) (lf 1157560356110778418) (lf 16174948559) (lf 16174948559)) (lf 140203773255855)) (node (node (lf 6641530511650192507012) (lf 8855139796094808195088) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 67623924949035) (lf 7896161326730020814902) (lf 67623924949035) (lf 67623924949035)) (node (lf 16577650899) (lf 11007016996) (lf 16577650899) (lf 16577650899)) (lf 136905775554793)) (node (node (lf 10551960982613844549658) (lf 8043555121041219354652) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 17114325151) (lf 9372081013107238862932) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 107763145932836) (lf 16980353237) (lf 16980353237)) (lf 9445881521099733975230)) (node (node (lf 11068532865974057410596) (lf 6862963501421172195358) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1486246157188956235) (lf 10335821850) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1621357445551554600) (lf 134156391448686) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3326251))) (node (node (node (lf 113811198713999) (lf 3375473) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702591025317) (lf 9371765739143089799212) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211795902611) (lf 1157560358258262098) (lf 118211795902611) (lf 118211795902611)) (lf 9445818464107209818288)) (node (node (lf 117659959230610) (lf 6862891440528599253016) (lf 117659959230610) (lf 117659959230610)) (node (lf 138001260109979) (lf 8043699252721969889338) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564384921) (lf 945853787812806706) (lf 14564384921) (lf 14564384921)) (lf 69827243630683)) (node (node (lf 1319057) (lf 7896026204447548293148) (lf 1319057) (lf 1319057)) (node (lf 2105535) (lf 141302814277665) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 107763548586026) (lf 14967070935) (lf 14967070935)) (lf 3350935)) (node (node (lf 15906349229) (lf 8855274911780210950174) (lf 15906349229) (lf 15906349229)) (node (lf 12249124504285802504266) (lf 11006148641) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 7315742763) (lf 3350935)))) (node (node (node (node (lf 92919001325701) (lf 3244363) (lf 92919001325701) (lf 92919001325701)) (node (lf 7583703087) (lf 9372026940224896368670) (lf 7583703087) (lf 7583703087)) (node (lf 61028331806795) (lf 15570108449) (lf 61028331806795) (lf 61028331806795)) (lf 13429788191944845393964)) (node (node (lf 14161191059) (lf 3473785) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322675) (lf 9150485876150976970798) (lf 135802505322675) (lf 135802505322675)) (node (lf 119311307530389) (lf 945846090828759076) (lf 119311307530389) (lf 119311307530389)) (lf 1135043461982617780)) (node (node (lf 87421711769739) (lf 9372080980121890029592) (lf 87421711769739) (lf 87421711769739)) (node (lf 12685107357) (lf 9371864833728054919240) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139035) (lf 9224173758960495902740) (lf 138003542139035) (lf 138003542139035)) (lf 114852675792889672658288700)) (node (node (lf 128104984289417) (lf 7822347314543632957468) (lf 128104984289417) (lf 128104984289417)) (node (lf 117111747289221) (lf 137449759113338) (lf 117111747289221) (lf 117111747289221)) (node (lf 106390194915959185433296928) (lf 127556503011396) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473689))) (node (node (node (lf 10403045515) (lf 3424597) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 9371765736944066543656) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 16509837430) (lf 5436465229) (lf 5436465229)) (lf 13503584177088541573166)) (node (node (lf 99516071190675) (lf 3383707) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711622839) (lf 9371864822732938641460) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834291348) (lf 1107978975949275178) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17114783927)) (node (node (lf 1286173) (lf 9371657643955939688476) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 7896161339924160348238) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 134150754304026) (lf 8389369947) (lf 8389369947)) (lf 69826975227967)) (node (node (lf 102816082665643) (lf 9298239962830412316700) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502109321) (lf 17248190484) (lf 119310502109321) (lf 119310502109321)) (node (lf 2900074) (lf 134154512400466) (lf 2900074) (lf 2900074)) (lf 3227941))) (node (node (node (lf 11611119749) (lf 3228003) (lf 11611119749) (lf 11611119749)) (node (lf 93091568025198314593337364) (lf 7896161319033439420456) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432081) (lf 1157552660737228868) (lf 14027432081) (lf 14027432081)) (lf 62129856913489)) (node (node (lf 7822230220957683957892) (lf 8043492064049366286352) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 94905178124558541550665754) (lf 9371909859828724056118) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401673) (lf 1071946880798015524) (lf 5973401673) (lf 5973401673)) (lf 136905641107641)) (node (node (lf 12819095695) (lf 7895990175650529263644) (lf 12819095695) (lf 12819095695)) (node (lf 516129) (lf 9372026971011221946454) (lf 516129) (lf 516129)) (node (lf 16980353181) (lf 129753378816036) (lf 16980353181) (lf 16980353181)) (lf 1056895)) (node (node (lf 103915460059301) (lf 6862999530218191224862) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410282221707) (lf 882794047985975322) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175145129) (lf 137455329034356) (lf 16175145129) (lf 16175145129)) (lf 3359023))) (node (node (node (lf 927837190414786698) (lf 3482023) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 134702859460757) (lf 7527172396562072010796) (lf 134702859460757) (lf 134702859460757)) (node (lf 117661972979858) (lf 1126027460996972648) (lf 117661972979858) (lf 117661972979858)) (lf 68727597867093)) (node (node (lf 10330573028833030774804) (lf 6862900447727854010392) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 9224227824150620029082) (lf 8855364999165921312826) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885001) (lf 84672327663636) (lf 16711885001) (lf 16711885001)) (lf 13946297033705294348346)) (node (node (lf 1315079681447624741) (lf 9371765730346996776988) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105533) (lf 17248141448) (lf 2105533) (lf 2105533)) (node (lf 14967038159) (lf 129753781469226) (lf 14967038159) (lf 14967038159)) (lf 3514795)) (node (node (lf 61027123585067) (lf 8043681222930297585694) (lf 61027123585067) (lf 61027123585067)) (node (lf 121509793849541) (lf 1157554857613033508) (lf 121509793849541) (lf 121509793849541)) (lf 8255266891) (lf 3473729))))))
set_option maxRecDepth 524288 in
private def p31270 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xad411487c90b2e1b5444d877b10f619a4228805d11c5165e2cb80ad0eda1da4314862b0ece1dac57285b507160e1427084e709d613bc56f8add159a242423b810b00423c5a3e4c597015a05f43b687690c5607243148df30ece1dac5728ae70b6a16bc1c2837f0cfa19fc3408add157612fc143828d08020e6c05582531cc217bc1668c4b18d2180c70045978ece1dac572817d147e0ad423487691be62b9c3ae8f2715ba3c7c2cb87c917022e4c2548e548f931d9c3b68ae304521dac57282b51be6181c3ae81970f8e1f243bd877d10f61e7c334859d089a11440818acd11c6009c48445978eba1da43b38ae70ed62b946f9846902fa28fc15a8f271e3e1db457182290c0e165c334887b0ef61f1c0cb4f278cfe139c2a186d5092e20f444c4f1f82fa1db43b4862907d618ac0e48df30ece1dac5728ae715ba3c7c5e384ab095231f462f86810f8b1f141cc4f1f8ece2b743b58ae507d61da4573876d0bde0ed41cd8f1f04aa1a04792c69918713c7e78f8c0c9e4716fc73f885a9e3f0e4c3e2c8111d0e06120bec76d0ed218a41f5862b03921dac0c887c50d2e1a6424284a704aa061c5fd817d0f861dd4407839918193c663e18e9b9096203a3e2c7670ed62b9478c8acd09d61db43b4862b15ce0e141bf8f1f1576061c14680ad187219fc56e80d101a62424791897e82ff2ff462f817f0f8a3a6c1cc4f238ed21d9c57383190a961dac57282b71e4305b4081879b0ef21ebc0a54f1f8ece1dac572876915ce3c763408c389e3317943b3876d0ed218ac3148f1d1be61dac5728ae7070a31f43408abb1d8202ac78c4f1d8ed61da42dc85b50d2e0e6c2f283c29e370e6c1e14f198eda1da41c483850c5618a40c381ad00463c5e02980069be71db43b48629082a1d9c3b68ae30ed62b942e58acd0b9237ca3d1c7810f453c560c381a49e270a0434c4f1182261bd45fa4f0f8a96052a786c151014e001a785c395100f16fc4038f09914a216a783c0a9000d3c1617b80a704a53c0e2fd85be9e0300fc09e413582b604d277fc0030002015409a4efd8fa21dc442f8ef49df702a477cc03f000d3bde12e81849deb180c2df4ef38eda1da43144ef18ece16142de4eef869204ac0b24eed8bd21b9a775c235030e068a4acceeb061a0c244ac4eeb92a60c5c4c74ee98ec613842b1859e824b0ddc2d381648243049409080069dcf00e40354ee58b3e1d0c766884c81870c940b980c302460542771c47f0a693b8601c8006827313e425e41378272001409b4ed788aa15e476d8ed70b7a0f6c76fc4f9075119ee3b684610cf53b763b6867a9db715342a783a88ff71fec1b64ed98cba190276bc45508713b3e767836c9dab1e0442c4ed38ef6226a511ca3f0682288a768c8b30fb120f6459883c90ab1dfc42a859e8fb71f6c43f88b69d9f1fe4766c8bf11793b2e45987ea9d9313fc3724ec7823620cc762c8930f493b0e2f686e68fdb052c13087b1113a1fb2760c18706460a1275fcbbb177e0e3275ec55b0e6d3aee6008c0307193ae66c482d51aed3ade43a87d29d6b0f54714ce2903753ace7488832915b212c4564eb186323ab23fac8bf0fe93abe17a81c68e8f1d7c3a34ead8ec2152c1b6814b0ff63aae45987ae9d531d943338ea786da21f443f87fe9d4b1d843b2861a9d4712a42404ea1916621e274fc89311513a7604e8006905722fc4154a47906e1a343ba888c90db22944364a458502063a520c85d0b7d1be62d785a70156029c29b46f38012001a378c7690ece1bc437986f90dfa2d9a37bc76d0ed6291c52085cb14891bc63b487670dee2c4c3788b1c8def1bdc3758b10902b212c40a4c4d820a03621e9c76d0ed20f641e985f507d618a462647d782a6046a3bbc7770fad3a6e3bb88109d3300340c54e97801e0e9274ac00f000d3a4e00b80069d23224c40f4e8f84b20612746c5f10b7d3a2e2f88e349d1312347334e878eee1f12742c3eb07313a0e3b687691cb93a0600a8403075139fe3b787bd030939f60c28e470f9d39ee2388e79873239de70a882e9ceb00640034e618eda1da47304e7381aa031c0034791914a1e42738c48504aa39b2737c6810cfe39b61228e5b08e139ae42588369cd3006c1d44e659cca16fa733c5bf08e239964308e6390ea20d2730c1e30c55397e04c80069cbb100431443df87be001a72dc83710961f9a71ac5bf1c6a091a72cc015000d395e052847e9cab1db43b585b90b6a0f142f74e5380360632728c4a70d2d393e43085be9c9b09647208e4b830a39263f08e47914a1ef2722ce411c8738d42df4e3b8ed61da41c2837f0d3238ec1414e4184b2091271fc5f51c4938f66fe881e9c771dac3b484ab0d2d38e612d8e378b7e091471ac8611c6721d43f24e019c0206ea718c3eb1c4938be3b5876904e21a62716ce1f07b138ae2df842310c6389c1ec4e298faa389e42588229c4b387c1eb4e23802a3832710c08f078d387e702881e9c3b382440e4e1b87e638661eb83991c2f206c70ac8a5100d384e01b808f00fd384605180069c1f0024706c037000d382e42e8e09914e204a703c7d1037537fe2df8dff037931d644987d098db2fc4636850f18e938163b88e0390be16fa700c5bf1bff1f446fec89310bd37ee3158c2c9bf31dac3b487670d8a37de12486989beb113411485cf0ccd37ce2dc85b50785) (ReplayFast.packedGroup 6 0x1d742da85af15ce2b8c57280c1159a113427585cb00c6049c029890902da0adc06a8a77044a184c334887b0ef61e7440b810315c20ee206ac767024e018c3b68ae30ed62b940608acd0b9605f43b48ae707120e141bf897f0d022aec4718acf0c2231e45c0828d03f2031c06a8eeb8076001a5c0c76d0ed6061c2f74ae1871e28fe05684be91c71d9c3b58ae500a6242415b816d01822b34275876d15c60174471822b0cc62e023e6c7810f9925fe3b380531e622422029c0630ece1dac5728ae100a63bac06880cb157625fc1588a3e9dd71d9c3b68ae30ed22b9c093817d00a632143088acf15c2018c2da85af097e12f400a80a51e2d014e570812700c603043b3876b15ca1da457385b50b5e0e141bf86811576034425f8287002a384402983a495c3049c03187670eda2b8c3b58ae501822b342e5817d0ed22b9c2da85af07160e141bf8a770c2631e464286811576034425f828d0216003c0bfc19d0315049e03187670eda2b8c3b58ae501822b342e584eb089a1da4573875d0b6a16bc1c5838506fe19f434c817f14ee089430983170cd221e443d87790ef622c444d87230daa152c29f82b712fe2b8448480d302a2030c08581270de505fe0bf876b0ed21db406086990bde19f4031817d0ece0e241c2837f1dd6061c0fc803b00123cc448480d11c220a0a798c7670eda2b8c3b58ae501822b342e584eb089a1d7415b86d511361dec51f816d0f1225fc02d88e30456023251fc7670eda2b8c3b58ae501822b342e584eb0ed22b9c3ae87c91e621844471805d159d05fe33e8063090a1d9c3b68ae30ed62b940608acd0b9613ac0be876915ce31e4309861114ee2b3c799805d11c63cc415a82b1147e2aec0c3817e9e671d9c3b68ae30ed22b9c0be876b15ca030456685cb18f21844567861314ee19f403184eb0b6a0e2c1c2837f096e017402988e31e621a6415a82b7147e24240c3810b05063a7605186f280c703040318015074d018e3b4876715ce1dac5728add0cfe1db457180c1159a172c0be85b90b5e0e141bf8f3f159e106401e8f3b190a184c53b805d00c6238c79982b5056228fc55d8ec1030e3a741464f3f8c220e446304f3d8142001a79dc76b0ed21a5a79cc03d000d3cc63b3876d15c61144115816f0ed62b943ae8f309e671da43b38ae70eda2b8c228822b02de1dac572875d0cfe139c798c6d51e5f226c3bd8789011103060be87670ed62b943b68ae30ed22b9c2dc85b507120e1406085c90b9a28fc7978b95079206b4309861114ee2b3c0c3839b15761a7c3408b9a9e5f1d9c3b68ae30ed62b9406085cd147e00a4471802b12123ccc7988f2e9e6b011c0034f2f8ece1db457184510ed62b94796c4ef02da2b7e04686638f121dec3ce8100818305f43b3876b15ca1db4571876915ce16e42da85af0cc6184c3088a77159e3ce479a8f2f083200f402e806511c625fc0b7822b0a960c645c087870ef21ebc0a4814b015a3cb425d84e109de2b7c48484770de6030279cc7670eda2b8c3b48ae70c222b3c3098a770ed62b942da838b070a0adc1588f3312122aec08580cd1e6f026478b4f358ece1dac5728add0ed22b9c33f8f350d2e2e6a79ac7670ed62b9456e84e70ed22b9c33f875d0daa226c3bd87890eda2b8c3318611159e184c53b8f31170301744718ad582de2e02331c17d0ece1dac572876d15c61da4573875d172a3cc4331887b0ef6226c7998ad515ba19fc27386d495ab1d9c3b58ae502fa2e54799876d15c63cc4331887b0ef61f1c56a84ef121200ac0ca8a3e9e670ad415b8a3f0056242256ac17d172a31e41e087670eda2b8c798866310f61dec44d879d16f21dac572876915ce1d742da85af0daa19f434084bf1576040406889088cc71d9c3b68ae30eba16e42d386690cc6110c228863315aa238c047843a9e6308a41158a3f0052238a060c17d0ece1db4571876915ce16d41c5838502162e5406780c10c2618440038a7700a62b3a797c17d0ece1db4571876915ce0e6c5678611172a0f0463c4f2d821a1d9c3b58ae50eda2b8c3b48ae70eba16d42d7838b06fe02b425f81510cfa25fc36a87c91136184c308877b14ee2b3c3c4805d11c637ce1158b8188a202320bec7670ed62b943b687690b6a16bc314817d1702139c27584ef15ba2b34484839b097212ec0688698970305f43b687690c52181c3b3876b15ca2b9c3ae85b50b5e169c5c080ad1be619f433f868115ba2aec25c80d101a61004484897f02da152c18c8f2d0ef21ebc45881470e42043429a8ae10a22144c6334f2d8ece1dac57282b702da1e6c07f4df3970202b430387670ed22b9c3ae8df312fe3c9e0b5854b0632398639188b90efe1ed40a54df3970202b46f986070ece1dac572875d1cc21b5444c88a10ef21dfc45887a11e4e2424795c16d02053ca611584510cd13c9e3b4876715ce1d7406580c915ba2aec2a18f1f86261c8a730c2b7056224240648aba970305f43b687690c5218ac3b38b811cc201944bf4e619be6181c3b3876b15ca1db4571876915ce1d742da838b070a152c18c87230f9222c41b282b5056e1de451f890910f2042c334802b089a2b325c0c7670ed62b943b48ae70b6a16bc33e867f097a2b723e4c3190a961b5439188990b2f22cc458417d8eda1da4314862b1be6181c3b3876b15ca2b8c3ae817d147e)) (q (ReplayFast.packedGroup 6 0x1db43b389090b96244a484c76d0ece24245964a8d94a62132541c79d113a21423bec77d0f1529de43b8a53917e1eda40cc0190751203e3f187d9914e2242063c0c71e751dd616c8e348ee311bc72d824281ab00e409240c78fb216e42da80c70786170c4ce84ab00ae1db43b485b50b4e0e141bb84d90546014c62080d50c5230b23b7c105013203da06ac76d0ed61d9c40c40c780ae1f643b88ef301aa12ac242800b05020344063803303220954471805b18c231cc5ff81830f7a1f0c3b78775105e203c528c46f075f0ebc1cb477180ae1db43b487eb02fa18a42da85b9078a1dc45ca47eb8b6a16e41e2876d0ed61da42f78f130fd51dc63b687690ece2cc43088b2c80b71db43b4876700b61dc45b6499d8ed61da4139869892df3c641cb49138ba229c2484c5cd14a123a659888998b962e4a40cc8190c222dac3528b5e90331dac3b4876716de1a945b047ed8ed61da434c80d30d2d1dc630a8a8c80b71db43b3805a810b1db43b585ef0ece2dac5388b2d0ba22e4a02dc6110c2e2a2a02bc76d0ed21d9c59c8b3d1de6016c02b80850c262a0c40c800701321dc23f5c389070a068a3ecc4b71e751dc63b8805b1de61d9c3b68b390ed22cf404286131506206402b876b070a0dfc003869901460a0a3b8c77100b63bcc3b3876d16721da459e80850c262a0c40c80571c211dc63b3805b070a0dfc1428abf0ed62cec3b48f1d167906b61e083a4810b3bcc6164057810a172402d8ef30ed61d9c59d8769167a1db459c875d0b6a0e2c1c28009002225bc5ca8b710216184c4898a8309de0adc02b86d511d2228c1158451011a03163c0878e810b1dac3b38b3b0eda2ce40628a530b9a02140048b92810b06b402d8ef3010a206400341ad814602643b5876716761db459c80c514a6173462a805b17fa0e141bf8bc705061f62062c05b1de6021440c83890ece1dac59d876d16720e140d68009000e1dc458f85cb018a028c62a40c5810a016c1c48385035a3bcc1bf80091032001c11f80c501320a0a062c05b1de60e240428385035a25bc3b5876716761db459c8771163e172c63e8b7717fa13ac0048819000e1da459e875d157e1a7c18982b104ae1b545e38899018a1de44ce87af1e1d1f6612b8abe8ee31d9c3b58b3b0eda2ce4014802b11d2244c331c16f04560896228808d09de0adc331408580b63bcc3b3876b16761da459e876d16720e241c28a830c2631e42e585cd163e294c0d6802900461db43b38b3911d211447798769167a2a0c3098b79062e089402d875d00d625bc046803b007a00e43c389090ef222c438e405b8026016c0c5876700b63bcc3b58b3b0ed22cf43b68b3907120e141bb81e10ee238bc04285ef076a17042e1820f05462a8c0298c2d0c1230d462086390d4a1dce1d98e0b0b7d021604287711c5e078412a876b0ece2cec3b68b3900b6294c2e68ef30ed22cf41bf8377189631e462a85f70d2e12143ec870b0e121dcc17d852f18e11f6662a8c4b0ece0dfc1bb8c8105fa0b5c57d477183c207243b5876716761db459c805b14a617347798769167a30e43ec8c4b18f217dc38a8c810ed21d9c38585bf059a217c3b88e068fb31d9c3b58b3b0ed22cf461c867f166a02140f0876d1672016c5298229056a3bcc1c4838506ee17042e1820f154630b438c87d9015a09bc06982a3133a014c0b583391d591f663b383770712083c551876d010a2ce42da85af070a0dfc25f8287097a02ac3ec863918691f663b385b90b4e2ccc711843a810b016c009818c80b705e43b3876b16761da459e876d16721d7402d8b1f089a172c0428a83030e2afc34080d5187102161128613062e075c3348ea10fb1016e0bc87670ed22cf43b68b3900b600a4474816f0456114404687870ef21f640428abf030e2a0c309831703ad02163b3805b0056244c01488e90ed62cec3b48b3d0d021faa02dc0130ece1dac59d8769167a16d42d7838b070a0dfc02d867d0d0219fc55f8b35030e02140698151097a0a1c01c82618156001a042c5b907160e24038806f006e025a02dc01302f21dac3b38b3b0ed22cf42dc85b507160e241c2808511d2025c01b805b133a01bc2a58319030e2afc1588261015a02bc53b426182d61fb202dcef30ece1da459e876d1672016c5418613172902160098ef30ece1da459e876d167216bc1c5837f010a09840c38a8300e201ac3098039190a0a040a842618eda1d9c59c8451045605bc0bc876b16761da459e85b507160e1455f831305621fac489810b015a09823f5c767002616bc1c5837f0fd602b4057899d02a22b3601c8f3c8fd71dac3b38b3b05621da459e83130eda2ce4228822b02de05e4130c2610fd602263bc878701112aee1408017031d29de085891290c3201c1cc485b90b616fa3b9c7690ece16fc43087730fca20d41228471059a1bd43858c8092ff16fc71e83d492df1dac3b38b3b0ed22cf41c2837f0cfa1a0433f8abf166a0a3405680d301a22674489816b0a960c640a584ef056e040c3d788b30f3521f63be887c92131ba43b38769167a16bc2d3837f06ee0c0429c8afb0dea2cda471c009000e20640c3804b809600c240cc38906fe00ec0fc417d971a0edc5c941278daa0ee444f887f103103563b587690d31030605980b112dd018e1c48385034a06ac006800680a71db43b587690ece) (ReplayFast.packedGroup 6 0x29d401488f2811b2ecc2e085b90b4e0e241bb808c820300943b487670ed62dbc2da85af070a0dfc14684bf15921a0c5ab408d8876084c3b48767169a013c55c86390ece1db432c8bb4809b2204013c8570f1900960128101009a17243b487670ed62dbc0278145123e009c01588f314ea05bc1158451056a02340bec78d10ae1f2c0ca41458ed21d9c3b58b6f09de0adc0b6867d004a1724367404d828a0094080804d0ed21dac3b6838506fe17bc0ce85c10d320a0c3b48767009e16e42d3838906ee384401e803b006e10dc1068b4d157218e45da4145801204063b487670ed62dbc33e838b070a01342da810b123e0adc01285c90eba13bc36a88a110ae1e843b487670ed62dbc48f84ef056e02260b68100804b1da43b3876b16de013c01288e90b6a00942dc83c6804b0dfc02685af071600940a8805b8072002479e40258ece1da42dc85b5004a016c1e4817d1661016e01287670ed21dac5b7804f0b7216d402d85cb07862cc202dc7690ece1dac5b7805b09de0adc3d789c280b700942dc85b5078601343b38769004a0514564867d0ed62dbc027875d0b7216bc598844d0b9613ac04480a5077229d411482b50daa226c44e887b0cd2181c471805b167a1064270c03d0de50ee63b38769123e007c0038037176502263b487670b6a16bc25d808916ad00963b38769138605ac33e876b16de013c3ae838f09c22cc422685cb09d61fac09383b906ca0ad415b881714ea247c44e80250f12023447947eb809e1da43b3876b11322dba270c7670ed2270c2dc85b5078e1da43b3876b16de138415a82b714ea00ac48f44e18ed21d9c3b58b6f009e138448f84ef0fd6173453a802911e608ac228816b15bd1fae3b487670ed62dbc270891f09de1ebe0b5867d0d9f1d7436a88a110ae1e8408044e189c205ac33e87690ece1dac5b7804f0eba009c01588f314ea08ac22885cd18e21ebc79786ce8f5f1da43b385b50b4e1a8426484d916c1049e22685cb09d6049a0a2c76b0ed2031e12a8698818300e47834089978e317c2478c70809b1ebc4ce87eb0016291471d87690ece031c4de80ad0ed616bc2d381450fda00f4060804d138614d451088f301122d9a3f5c7690ece16e42da87eb078e2cc40be8913896e00641d347eb8ed21dac48987ea943702fc06680068f5f031c0088f36828b1a6473986968113013c228822b02de1504088814501121eba4fec54b1cc126f601c80e69323026c74941478a960c64391814711721ed642b87b492cf197461648b1916226f44c88115127d22c645889fd02222c4a3ddc9670f760b6416d8c468f77314416a8c588f031e043dd496797b62fd416b8bdc923b3a9c33448b18226043c50d47b18ece1ec44b34843988a2f6460186f10fe70b6c0dd47b18ed21d9c55c8ab31e222a623d6c11317e91e7600580068f070124003477f8082001a3bdc03f1e791de615086c482af15a40ab463182da152c0578ace89c31dac3b48e50878b0db408087fd024b22743ce40e78022026c00340d58ffa0db2060c38b006e0352042c5af07160dfc08e8150809f1db43b3876b16d602140728007009e287c07680ef00a62d7c36286a51881013e3b3876d009e24743b58b6b056e13bc0b680c10ef21e6c08040c18ed21d9c3b68b6d06fe02140728007014216bc1c5809902a2270418c854b009e2474060867d014a05b43ae85a70f5e22c40a4871f02221ba429b8b6481831da43b3876d16da1dac5b585b50b5e0e2c1c2837f0132028c05280a1050e12f40a88ac716aa03043408bcc810b16e42da8389070a0212072c037175902160098009002a068c1e2808481a305b4081808d0f3a22743c440bd8efe210a027c0bd01961db43b3876916da1dac5b5875d0b7216bc1c580070c6200ec01b8039007a013c05681251382287c0b5854b06322b3c3d887b50ef61dfc41f88b901a22a2c5db872300a6031c30380eb08322d7c1c784b709c212645aa40d18ed21d9c3b68b6d0ed62dac33f868116aa034456340bd8eda1d9c3b48b6d0ed62dac3ae80e3017a039c07280a3014a028450f89c116be014c36284e10d4a0aac19d8bf318ee315c088810f1cde1b4445182970f021fca318c0cb0eda1d9c3b5876907160dfc1bb8007007600dc01c803d009e04944e08a1f0c622edc545805301d62d7c2b78783021e2c646fb82fa8f071da43b3876d16da0c642a5816b0eba0dfc1bb81490f5a1ed43c1877f0f6e22e40ab871f066a1ba41808b1895171da43b3876d16da0c642a5816b0eba16bc2d3833b151605243d687b50f061dfc3db88b902ae1c7c2b486e90a722d92545c33b0ece1dac3b68b6b05561da45b683190a961d742d785a706fe0ddc088810f16ca2c6429c82fb0dd208fc38f8295115e1fbe45f87ee8c631d9c3b6838b024a287c3b48b6d0ed62dac2da85af070a0dfc33e867f0d022d5456384bd050e18c407d82491632043c5ec46318ece1db41c58125143e11d45968b64819716d41c583850022002408540bd8b5e0e2c1bf80bd01420542027c7690ece1db45b6876b16d616bc1c5837f00720144027815100ae18c40638a8b0196185c5aa867f19092cb60888ba4963f215c3d04afb843e19a2573cc0d076e3092572c043000d2b8e634842318f52b8604d8ef8959f0c640a54abf813e11fa551c6811e3d244e25b86969213))) (q (q (ReplayFast.packedGroup 6 0x169c16682d7102e207c3f68c5718a613642648b590dde2d6a421c20d023a07ec32a86030b5e169c2998dff103f02a416680e502b6001c3d0807c8f6f21942df411d823a30523d0c055026504763b687670cb2106c10685c101ca0dfc1bb8603023a1e84421881f05fa029c03187b71dea218c42f884b1126208c3e883d50376238c616876d0ed61da430b861511d32da453785d11655238e07285b90b6a0f0c74a83c68f6f1edc700481f9086207c61648438eda1da4314862b07d6072444c481f8c061db43b485bf10c6217c425889310461f441ea81bb0c2e185458b47a18c061e8440bc6fb0dea008a3f6c0e5014e056c09e47a18f420f623dbc1c918f207445fe83d38026062a08ec0e50eda1da42dc85b51c3e0f541f5862919120fcc6328015074a0f1c047800700d2047403d41b5836a1e3c2d785a70a720dfc1bb830107a631bc5f286f10f5b0b6c6ff43d3988a180c3f68dfe836b16bc2d3853906fe0ddc18081fb036a31446248bdb0de2144c3d68c4f0f620f4c40f889310be313c7818c488f5b1db43b386590836387c1e941b583f60dfc1bb83010eda1da40da8c150c061edc314862b07d6019470f87ac8f6f06d42d785a70a720dfc1bb83010b72205c62287ed0f6e1ec421b88428f6f1db43b48c830f6e29f458686131621226e00a83a490871da43b38afd16061bb458048178c0607246228e010fdb0b6c5ec41b583f61db43b487670cb2106c0da862907d61f2c60a41b5836a30523e5c60312fd06d62e081fb0eda1d9c32c841b06fe0ddc180820d036a1f2c30187ec8f9716bc2d385390ed216e42da881707861f2c44d88e3108631a46358c5d076e29e430b8af290871bc44218e0091c71da402b8af90dda2bda421c76d0ed6210c2898b0d161e2bb430a85cb18f1210e4218bec913716d42dc83c318de32046448c6507e60edc57447cb8b5e169c29c81b111360b6c5f28bed17c20fcc3e58056913716d42dc83c318de32046448c6507e60edc53f481781ca16e42da8015074a388403541b586fe07242d785a70a720ddc18081b5102e3112421c3f317c106d61bf81c90b5e169c29c8377060206d42df885f11261f4442148998c063ad243dc5f71c01205e3788e008fdb0fac4bf47eb876e0e523e5ca7b0df62a023d6c3cb0b5e169c29c860307ae0f543db87ad0f6318ec31c804e8f5b1db43d886351526258c37d87ac8f6f2fc42898c8c8f5f108c1ea47a18c06387a3c7c389070a0dfc1bb8eba8f17144c2ff8e24841b16e42d384390eda1d9c1c48377041a1962081c16b01620acc08146cf8eca08a42e786688ccf003c1d344eb8af61d6a22dc29d04a60d24079444988b6153c2de43b98eca199a15ac6950aae1cca0d6c769058a1a4437141578156120a0a2c3190e41048e2c483570b861d6a070c00f0359036e070800301b50486279857f08aa16f2080c169087e03fe2cf8a8d02b1039e0b78549029502d60b583150295023604f84ab090102162cf8a8301fd008e04680e7016a01040428023004b002c72f4023811a039c05a8041004600940a28bcd000e00340804085815a0212073c08d016a01040118449010a001c04f82b4816b0214224808d006e1da43b3837f06ee039c1dc8006810b112404680370ed21d9c027838b0b5e0dfc275808f000e23cc05a816f0456114404589c30f0a05440908085024622fc0868b1d14422d9c3db833502ad13ae3b487670892023401b84eb138602d400344eb804a0e141bf87670ed216d401185af097e2d5c3b58b6f09d61a0c56482870716112404680371e1913ae0128b9a8893008c004801300221b3a1dcc09d05f62c7438587ba816b008c01287690ece16d42d7838506fe12fc5ab8145016a2b2470882868047023400a8037000e02640118145804a1da43b3876b16de0e141bf8bcd028a2d5c3418ac901460a1a011c0230ed21d9c1c585b5070a02b41dc83c10216247c0a28b57016213ac4e14145804a16d42d78144877300942da85af074e051605284bc804700943b487670ed62dbc027838b0b7216d42d7838506fe1ebc2248b5709ce0ee42e585cd166229d41e38029004600ac0a2800711e6247c0b7845101160adc3c5887f0f3e040c05680b301622b244e18287014e05421dcc7af07722f1c23bc0191cbd0ee63b3876908922d5c3b58b6f004a31f43418ac90f5e0e141bf80ad09220ee41438c7100360982224c7af089211dc3c783b90036001a3c7c44908ee1ebc73a447788ee02645e34477804a31f43b487670b6a16bc1c2837f015a12f405587a088931ebc01287690ece1dac5b7804f0b7216d42d785cb0b9a2cc453a83c707360e74014814500562cf400388f3123e11240b782b709de022c3c7878b100a21fc42c879f020602b425e847708f22d845b3853d1dd11ebe01b808c8f430a1c62a825b15911e360088eea8d9f009436743b9804a31f45fe87690ece0e141bf83b8856b2e340128b9b0ed21d9c2da85af172212e42468b56832f0ad40cb475d880600f4034408d811a2dfa367c101173513ae01287690ece0e2c2da85af070a0dfc056810b02a2247c01c80070152029c09c828716ae02cc564408d8ed21d9c3b58b6f009e02342e585cd166229d40a2802b0052247c479822582da08921e4c0b10a8a3c821dccbc7051a09745644145809e1da43b382290456) (ReplayFast.packedGroup 6 0x14c5d680cd0346135c3bc411d81ca1db43b486290c560f6c0df8082819f170c47180e500c6013c067811d0df218d40da411d8eda1da46fc81bf187218ac616865d0e2a04720dac8e301ca018c027876d0ed2008437c86ef0cba30b43148e8307b630341db8b20819f170c47180e500c6013c3b68769038e37e461c85b5019e18d432e81b505fa30b22dac8e301ca018c027876d0ed218dc08e8715185a18a41ed87a087172eb4029801f0346171461a40cd8b4e16bc29b81a3014631142e188e301ca018c2e2876d0ed21de436186a5049e1eb40df862b019a1ec4571804f186a108c31a8c6717ca144437840cd81ca001c1c585b5070a0fa403c86f301e6033408547b18b72169c21b87b1184a1db460e8bd9185a144432e8b468f631db43b48c6d19062d245a3861315091eb63b58c35184a1eb43dd881f019d1eb602786370de230742888bd88ef31d9c3b587788f430394041478f912621ca0d1c0a30345015e2fc873b00ad068e3c785c701ca001c1c483851c46002400981a31ca91e3e072876d0ece082c32c81c7083610cc1798c4517b230542ff85131c59032e2ff851307b1015e38080239c0a22a200fcbad003e039401180a102b6001c3d880a10d86032a011c0230b8617143b6876b0ece16bc2d3837f06ee0bfc29b8057051e1b142608c45184a30d46048c1d17b2144416c8473161a2c3c58988310b9618d4453881307651dd628889628def17c43db46f18eda1dac5948b630ba229b202bc37f06ee0bfc2d385af0a6e31143788c090eea2f62011c76b0ece008c02b84d70d89033e3b6876b0f41015e05486c302b6247a011c5c306fe0ddc17f80a5188a30946048bd905b20086072876b00c6238c37b86f90b9e1734578401f975a014c2da85a7070a0ddc151878f003e136423d85b50b4e13643b385af0a6e30d46208c45183a2f6439d84c90a222d6a00fc5c706ee0e141518023015203941c585b507120e140ad800701e6008400f810b1322068a010c76d0ed60e2c2da83850bde008408580191ca9008e1bb8385054603941c585b50b5e008c05280f7000e11fc067810b001a003c71d84be80470294072800706ee1eb41c282a3186a3104011807900ad008e1bf837705fe03943b587690ece31146048bd90e760b640118b1b1606108c60a83e908ea1a5c583867f18711eb61bb8385054603941bf81c705fe02a406547a5825e020a3c7c377175a014c072837f0416071c17f80a106ee0e1415180cb81ca032a029c78f00a6028c0dbc0e51489014e1c48377036e171410787670ed2014c385870901ca16e42d3837f05f614c421b8655175906de0298bad0ece1da438587090a0606dc61a838906ee083c16680e50f5a0bdc5ec8c410fda30542958c1d099211cc41988930f4a046c0a9807b011e2e223f6c5fd1c551eb61c48377041e16e42d3837f05f614c440b41b78ece1da438485030e160b343b68c410f5a14ac2198c1d0cb213240fd8473106a21d43e981bd036e17dc0e48dfa8f5b1d9c3b4870b0e12140c1668c150c0616fc301876d0ece218c42f884b1126208c3e883d9037a106c0fd865880a7014c3c746f9809e1db43b5811d0dde1bdc58a85d115dd04763b6876b0ed223a2065c0cb000d013e3b58767009e24243f685cf165d032e0ad8057819603ca029c7ad00a6015c08e8bad05420e241bb820f0df1207e2e685cf153d1eee3b48767146628c43768a2c8f432ad451785d1153904761c483770f5a083c0298057014e047407285b50b4e2eb40ad807b000e1e8426c87b1819603d23d0c52d1dfd1be605380e502b6207c03d447b8142056c07d42fd87b618a202bc7ad00a60dfc1bb82fd0712083c07287a117590156099805500f5014e029805706fe0ddc180805985421a9202bc7ad00b231141c48377041e17241bf830101ca1db43b587690ece16bc2d383850f76015c54b8a9515262a6437685cd1522289429b81a503560034052800680af1eec622860100ae0a3c71a8c0880af014c3d687bb00b231142e4837f06ee0c0408e876d0ed61da43b385af0b4e1b1461a86f900ae18dc58b86ed161a0f6c29b847b08ea238c1d08ae715dd015e2e4876b0ece16e42da804f1636015c32e85cb185a2bd420083c28df31ec43b6876715fe18dc58146a58146094a02cc0530b863092029c38906ee1eb41078bad023a014c622805906fe0ddc18080e50ece0e2c2d78c41186a2f6439d82db00ae0f6c5898511183a02ac241848104a609440788e7302a222c202cc0e507d20f9437c807f00b2001a029c3770f5a0dfc18080e50ed61d9c2da85a7070a0a8c3dd8c45188230d439d8b1b00a61a9458584d9014a29163798b8880af013c011876d0ed218a402b861118591eb63c785c5023a03945d6843307d2140c3d6852d188a310460e8601133b13244b1ce6508e5247e07280f50196001a3d6c4330eda1d9c32c81fb188a2f6430087ac91e718046ff4843801e384208ec11d0f1d207e0728007071616d41c2824f01e6033400e810a8f43056c3d0807a902f10dc32a47ed8ed61d9c4848a728c871cec32147a1814203943d08006836b1db43b58aa7154a172c54d411d836a04745d685b90b4e10dc1bb80e50712083c32ac15b010508364538870823b305408e865503f608342e28603188a210c3f68efd03791fb63b487670b6a)) (q (ReplayFast.packedGroup 6 0x1de623985050a12140c20e8bab174e1c3c38887790e261ce414886190d52198436587bc912711bc2428013110a0b34448c24503760954445c1c9031d22160098473079a0fcc1f585030b720ecc1da83a319c921fe36484910d1521c6009818e8f430fcc1cc40b78d921a1c30885d2809f16fc7358a410fb202dc234804f0f42349c264813a8f430bdc782828f0f410b7e05b8d5d05be363c43888751a7213243d2487585ee21ce053825090e309c41378dc91a221244437c5bf099221ae735846e85bf132416f8d390f4b399409d42df9b8a1e9473282de90d3006c0c742df899211bc239850905bd219e70e83d485bf308c60f86e91482380c7278e350fb231d47198293052206ec12281cd03a60b7c35286a911921d123d2ce650f4921961d983d5076a0fac1d247a5899211cc28182cd0b7233aa341ce7908dd0b7e12a84850d8e1a0c34d8dc8854b0fcc1ca40b7816e0a946c88a410b7e1f6473584c9027634ec17b8f05051e1de2152c0b70dd207443d2828f0b7e380c42d8e6b18ea213c72381b903763a94264813b10ca219c7918339054a0b7a433cc051e0a2f4a16fc30705be1fd43788193030121966c78f051a711e960e88a410b7e380c3ec8e6b18ea1e940dd485d8a1e0f623d6c18504830954128413b8a1e11ca05bc6e910ba37146158c27148216fc70187d90f2a39ac63a87ad05260a4443281b9037a0c240e582cd04820b5437887fb01aa34ec01c8ecd1d56049405084c908de11cc29d85030a12052409d8745029a1aa468986cb011202da432ce4f1c66216c72385bf1cd613242378473090a143c69d80a110ca091412a82571a26053400880de90cb09040d8818490c7199442fc87d104521763d681d11c06216c63a8e47037609040c2437f808e0dfa42cc16b13f91f263b087c88ecf05ac75641278ec6049a1e4c4e90791048e3b38122828f05ac0a3485782d63ac2081c4e90205116e051845a828b1d840a248538ec62a8a425c76515f51dae3b58eec8fef1dac76146d58ec61b52369c7630da505260b58148829705ac0a547438ebe1d0a3a2c75f0e891d063af8740810f05bc04346d18ec61b4238ec7610e3919a63b286688e3f1d8438f47238ec21c8a38dc7610e351c863b087208ccb1d9433247b990ae1ee23f4c7f70fd11eae3fb87aa8f2f1fdc3cb47a990961ea23cac84b0f2920b643f882c905321fc4144847913a211a41fc89d107d1fc644e87f0909322cc42448279166209a302c8bf0c09214643a888a8f4f21d43d3479390ea1e4a427c89310dd21364538868906f22944424835914a219a302c86b0c0916fe43185be8b3f21642cf482390a6167a40fc8510b3d2006427859e8fff21342cf436d90020db23b4c7ff06d9022e0b7808a82b305a40ac46cf889a1b3a275c76709d50ad63b482b4903b1dac764475d802a1d7240bc01b074d204e0b78df2900b1d94794480382e23bba3fec7691d791db61608ec0812f05dc04b415182e6054233cc76d0cf119de3b686768ceb1db433a47f98c060f5a3f6c7651be9042e0ba810a8e6f1da439b46e78ed61b9a3adc7670eb51b963b586e48dc71dac37146e18ed61b820b2c17102c91d663b387588eaf1d9c3ab47558ece1d5239ac7690e691cce3b487328e631da4398472f8ed21cba0dac03b0369030e2a980c28fcb01241f447df832a0db43fe87c7913a1f1a3e8c7130e1d1ef61b6859f1daa200a3d8c4b71031013e6ad8d551abe16fc431885f1096224c41b87d10f62013c0de47b197ee2fe43d6829305221ec40e681d30f770db43fc88bf0fbe08023d8c5bf10be224c3e88863109620dc0dd804f859a0b546938cd70992013c2dc47ad8b7e218c425883710ba229c4488e350f4b0b343d0c4c90ef31abc23987390e03140c38846f98e72140c28487110e8a0b3445e81bb117e074c378c7f906d91a961b688051005195675b87e48c87056c03e4637806e023c03545b98142056c78045b5807e19522d7c4c90a1a0f642d3ceb308e508562df8dfd10e50846108837304290e2e1f98e3e871317e4321438590ee22fc3ef437f8f4a0fa21bbc50f1c590bf62818e2c836f1c044568822836b07a40e241a38082020a08ec40307c903be36486ac81db21d444a40e590ea22aa067c2f304a503360e881ba80c717ec7154053811e01ea010c5bf1e121ef200fc05301ca1dac3b48767003e1c2c38482cd05ea0be42818bad18122f6401085c50b8630d403180cd0a56307400380cf048a095434c8c3904b639045df801717f5033e3b587690fce1fa442587f7106e219423884850d2e30e4746848d185a3a0c60640cd984a30d4166876d0ed216e42d38437182a17ec21183d9103a2084453887510e21e9c08d81530f4207ec0df86410c56259a031c5c5186a3024281876b0ece16bc2d380a50a6a307403186c5098203bc239811d106a30b443a80798be2393a031c2cd051e03b408e8e8b185900860db87670ed21c2c17a82f9181231043848503059a1dac1c4838506fe0ddc010852b183a13242398837109602643f38ebf048a095412d8f24804316bc2d380a50a69007e6228053003e2eb40d180cd0b860e2c0108c24809f140c239402185e61a9436185c3014e238c0728063038e17143b485b90b4e013c01086f90dde18d40da843700f2033c09e41b594b6173c59040cd803e) (ReplayFast.packedGroup 6 0x18741ca8399030a060429d83130d0a2a5a05bc021009e02dc57785c903a206bc55c8c0b1c06290463a8e91109e1f640dd81b914fe0b3419983ef15be1eb424187110e1e130439c87130d521abc30d82ab051e087c1298ea9059e36223d6c1af03a2380c63a81bb15be0b342978d330f5a3ae256fc0a915bd2ae60e885c11572380c63a8e9103762ba424085030ff20fac00a83a895df17046de4ae3814a1202541ca8309010e76571870a816f02dc0e88e0310b631d47488e47037606e40fd839d1b4632c45748ab90902140c1ec841b1c2633ba55cc4a9094e2ae2574c0a9015634f416a8d92952b146429185bc873b07447018c75037207ec0dd82cd14821f642df8815109e3a4405b8a7f073a367c6538a950a060f34388870f0e721c4c30d80a50906130435485cb07652a567018e9107b2106c7098ce4873b380c4278c751d2229fc1f581d103760b3400a801f074a0ea454a847509e6181c388870f0e9e0294240839d0942129c39b837d065a0cac2de846300e12a56701884f18ea3a4453f83eb113214642918a9509f20e7423c8e230c0e06bc57485bd0776324a574c38706fa05cc0bb81f900e12b9e2818899814a120a05bc04f1b3a013c44c81d11c0631d40dc81fb03760b3442d8837148221344278e911b72306460e8cab001e29fc1f583a507520ed41dd83bf090a02dc6df84b30b7a1d3c388870b0af22b8e38986590cb6186a56fc0ab1d7234ca567c70f0e6e2b1e1b7875a9573375c77b8d14956b0b546c74aa5894e2a5623f8a8380060ea2454cd3705aa363244cc04f1b7922562118a9a8fdb380c74887ae8f9f003c3bd473f8e26186a284c65d0bad1136248846e855b095c71982448403143c454404f8402013c6ab83f30b7e380c7138c750e7d013e1008a83009e07447018c7503760b342df8e6b1c4e108c264813b1529013e0e886071866013c6178da30b920fcc284844d03720ab442d444d87e61f543e78e9b1c4e391c4368399072a11341ea450987e607440dd88990faa1f3c74d8e271c8e21b41cc8395089b0f5c0c0861d090e122c22087ed0a12217a156c3331c8e3854436818503020e5430e8307055a086c2268ea88c7f197452085bf1c0608347138c75109e18fc1eb81bd0c321ce428182cd1129080654182011ac213242118a410b7e38247138ab307aa0ed455248858a1210941ec473f87aa0f5c20d85030a1e335c4428d26883b07fc39f863e8403074435084c9148216fc7018e091c4e39ac63a884f14fe06ec0dc83330b8e10742e48200883b290470483eb10d612141d08385876a2aca100c473156a0f5430e841d043e0ee41c28200956b2a941e683b507652ace21183b2954f0f5431c861c954b0fac44d4a7f83a229fa551c7b906d92a7e20d85b4905b20b441147018ff20b343804a9595360f64699850315292a6e1f9897e953313d43714a978fda1c7c2cb8878952b16e46724a838b822a0a549c50314d92a36082800b00652a2e2878d32950b09641214a838c662a06303804e94ff29b428183d694f707440c24a79811e00c2539c15f01051ff619387fc94db06ec30f82cd0fa1291600d8e6b1c4e143c3fc8471145f0fac24283a8945b006c0e48a2d0322062a516c3eb0c2a0e941da85d6944b006c1f583a9074a12141da80b693fb1b24345499185ce238a435c86b0b7d259e01f891f82b601ea484c2e304a123a67018e4f18ea38cc3bc48bf87e6143c71242e785ce22fa471c7110e1e1d44394838c917f0bc41c6427b84f6063a45ec2cd037522ce41b87e08827104c1d448ad84aa091216fc0a105bd22ae1f9848f073122a61ec8eb30275229e287813b1d661fe2452c1bb048306141668240913b087c06a48759cd61f0a438c49104b61dc23d2c48f0d051226405884f0c3d0b7e01c8e58809f0b7c02784c909121e9469d477985aa2242330c6c90a0b29043ec86ac8913122470f87f90a060f5420d8e0318ea2214676448987d629042df8e091cd611bc2398485079a0ecc1da83b707423682027c2df009e1de424485bf1cd6389c5208e09099204ec698850508de16fc735813b1c06213c52087d9090a198469f86c909221ab467f828f0df30274137824e8cc309c434e87130c3e0724438450582760fac1f98d3300260ea4242846d079a2192244c7790b7e39ac7138a410fb2382437484c9027611bc2398bd317ae142428286611a7e1b242448491091a1ab43548cff1a660a4c00b874510ea2192330c5bf1cd61de4264813b14821f6423784730a1214142428bd717a6393c7198e03109e31d47138e09113a0f5420e86610df21b1c36586cd0d2e1a6c2cf871304aa187c12181d305261a9237cc6e90d5a1aa414982910df1198633081cd0c3922761f983cd1a66004c4324101867e0402449c855118d21d6463841d10a91eee389865b0c311de62648e0318ea16fc7138a410fb21de43dd87f907aa140c20d888519c621d478286c9051e1ab2442c5b50b7207ec16681bc90eb338c678827110e91eee1f983eb0b7e39ac5208e0908de1eec24282f71cd236223ddc46f090a22123bcc4c91c9e38cc7018c750b7e39ac7138a411c12224c1ea841b0ef2091c12281bb037a0a4c148830f039a07ec2da8bab174e1eea3bcc5bf1c4e0f5473584730a06380c4278a410fb20b3416782d30b721de244ac7130e19)))) (q (q (q (ReplayFast.packedGroup 6 0x13140518d488f770b3c1528a41109a16fc027801b000e1eec0e4818f0316064401c8037110a291467d8cf70cba175413886c919f922166678cd304e219742ea86c919a91eee027801b000e0b3c1528039006e380c4278e9118ea06e4553885b106e2904426804f0f7633ec67b8a25163a09c467e47bb80360fac1d283b5075212147018a41109a16fc735878f148a11bc2388cd3079a1312167c2a51c06393c719878f1d22013c00d82cf0392063c12a83ef848a06c457a42cf809e0a9437483ef0036380c4278e9118ea06e455383eb074a0ed41d4848507ea07f40dd82d3059e3a947278e330ef2216c41b8a41109a21bc6a68be70cba28942e9861b0d9a1c7c30ec5970ff50fbe027801b07de3cf2262c65d0ba61a8c31e43ef854a013c7018c750036393c719877910b620dc520884d0b7e39ac4278e910dd200e401b8cd117422e8c66988850cba1eec0dd861d0c360b3c1f583f507de28941d4871f090a22e423784c510a91eee7278e331482213400d81c9145a063c31f825503620912380cadf03710a96027801305490e761f98ab8872712142818480854b013c1c982a51c9e38cc7018c75073a1de46c980ab000e00dc677467b86920bea1cec0c11a790e4e2e0804f00261c04152867b1c0631d40de82cd1c063a444278a410fb216fc74d839d0f760fcc1eb85030e221c3c39c87130c32029424184810982121435485cb07251f4e29780a9090519ee38082a5073a367c1f98e0318ea3a440de83d7059a140c33d87038ca61c42380c2a50e021c0a3d6c88b03751c0602780131c063a4463a884f0b7e3a6c0fd839d009e181c0d787d30f760fcc54d83d70836140c3d68a6d0ea207240c5818f0582030438080ab090212141db83928f77393c7198e0318ea013c3dd80ab000e00dc67247d39c063a4463a884f1c9e38cc0fd81af0fa61eec1f98a9b07ae106c2818a6d0f5a07243a8818f04fa030417d8b3b15c51f4e0558b068f77362406087791a651c06380870f06360bea380c3270e022bca3d6c6590f761c22381c1fb054a0e7433d47018f5a0a1a33dcd9f1536106c6758e1319590e7633d804f0e06380c520839d18ea3a444268653037206f451687008e0719ec027801b0c0e1a843818e03073a31d432981b9037a07241668a81031d1c0e00d8a9316b209c412a87d30e0606f23e9cd8f0fa638cc1228ceb1df62ad2549c4a7102e006c0c6869b05922072381c2cd156a14bc388467b83f60e76303804f1c063a4463a8b1310b620dc520884d00361a841ce81c90316063c0c8867b04aa19645ac8b4916b61b2459b86130ba90e76303804f1c063a4463a8b13109e1a840dd82cd073a2d245498b5b094e2d6434e870315c52d6e59a8cf09527216c41b8a41109a380c4278c75009e28945498e3e96b3129c13b881715c620743818696969333ac59ac0a51c452cb6191822d07190a9659682a51b792a06388870b0aa22bca152c2a5166a2a025a3c0371c212a060278a811c0631d40dc81c90026062c0ce8cb0967b1b242ec4b3b8d2a1c3a59cc48d0d192cde36486888cf7006c33d823b074a117476e4b358b822a02599c4d901e92bbe2468d16914f09a448442a5914e2bbc1524b31846e19da453c04f03f60a9459684c919de2cc46d183f31536229c20d85b51a792cc62648b2f1a7a229c1f580e119612cbe00d877a960f09c45834b2d8b820a9258bca9b19ca00e40ad8053194d0a965408b1705492ca608280dc854b16fc74d8d9d054a36e258bcb17009e2a047018e4f18ea38cc58c4b1d80362c1a58dc01b19f62c6c0518e22963735343bc8dea9633006c69b8ce91c46028c3bc8d8c962f013c00d8acc962b13242374b138036106c32883d507b20fac28183a90e221c2416683210aae06ec39b81c90d2a063a585cecf0e892c1e0c78251039222f2581c271049d19ee00d867b047608dc0c54b0184ee0632155ca45024f1f543f38778816f004c706404f816e380c74887af0556013c09383f3014a2c0464e4aff83722bd62118adf87aa185432042ab816e380c74887af009e02941554ac7894e2a0a155c3eb016e049c57f80e10556108c02780b71c063a441ec85030902129c250878f0c66181c350865d0c7a1ce457a8ac690cb02ac12942ab9c463372027c127016e013c2118a9b1ada380c2df8e910f1e205400a8adf1ae2197431e8cdb1c461dec0518d2b1ad60b5471a86a710c9049e58180a5016e2c0c7018e9103a2213c63a81b9154e0fcc0dd82cd14821f642df88150f1e18cc30386a108460f64281848109061c4438784c10e7216043ad8557156618f435486af06de0aac39b867d024d2b1e24084830e1e1c4425084a70e6e16045634ab5956a34e2581cb031c06074463a81bb009e22a605180a111512c0e05b8e031d2207444278c7503722a9c1f9804f1b3a013c7118ce88ccf0f043334b019c1e336257fce23192101c6038800100d92bee387870b06a213aa57cc71115eb1c24190873695e70c9c39b4af1857e1b8a574c0ab04a10a961db82a495bf0f541f580e1193d195632a8244952f1c4c34340b7816e013c6ad8a971aae0fcc70185bf014a3a4474d8ab987ae140c240848507312a5e0278d5b014a29fe7118cd68f5b027c25284808d0b129c1d440b78dd2074405b83f31c0616fc42d8e91109e3a6c72383d70c3e) (ReplayFast.packedGroup 6 0x94a1f1c40307c533de12b8cdd830a09140e482cd03892fce1a2818f17e6063266dc1c70e22081c105875a978f114c5968483178e120266cc48f08e133562f8885a99a72e842bc83e699a31c94387870b06aa194c2754ccf84e2063264fc2cd048932760bb8175001200ba646c17702e201f2644c5b702ee16ec0ba802d006a003c1e14c858e2a125412e868c9907095c640ce4b048931f612b824498f71b5c34c4c798ff2180c7144c77824a03521acc35906b63c82639c3190e3d31c60048b8498df004c0fa818e98db14442394c6b806600b4279846306091ebe2fd87ae98d308ac22883b898cf0adc7964c6589e61362630c33f02b1317e15d822f0355317615b86d081e302ac07882530692059426a8c5c81e302ac1a780f102ca31762be84829137144423841f38806226a0f8c1f303da0c0a0f5c1eb03e20c0a62cc48d18af11bc62ace77072d314e21983e498a3154439a4c4f8002062a625c1e1038607145c88c0c989317142e186749737156c5cd4c478af61c1c3ab4c4586aa0d2c57f481789fe13ec40b4c41869a0d1457f4c3986aa10925cdcb9b0e6a30d619081c49867338c2198d92985f006c1d483e7059e13e42bc854d08aa0c12616c0a11a612fde2bb8bf6983f078c31741ff8b0607fa606c01303c20f4c6068c1f031d30ae02281c4984f28b438f4c258a1a11c2611c1c50386062c0c78c1d0636308a60fc31b183d308e1a38c1f845e0c0a60ec18f0582062a5bbcb7713f93056006819b031930360f0801307a60b040c74c0b8b060592604c4610cf130162aa83049807077c1bd836f0382071402082128b0b01241f244258b0a10925ffc3b7072d2ff6264820097f714ac2414bf9838e0c740e14bf789e611220f3c1e717eb0b940e2406d83d206d40368b59063e04a4008815097e70aec5f64bf1838e070c5f6c235063a0c0a5f3c495072d2f9673b847097c316dc0bb85b102ea00b4007800b09750ad600d83270c420ad41d44bdd8c5618b4193855b0e652f6e22b864f046619e25ecc62f0c562f3622e8678978f13c45e1c57f060922a630088a8977f14ac1f34bb784e209325dac037011e002431b806917670ca40a84bad8d722bc25d3c6bb15e12e9627a86e49747029426b847e8fef0b243fb41498a96165c7558ed10e42052416d81d485630ac434086d0974310041f24b9b8656189c39a4a358a020b2c08545dd8bba3b724a0c01101ad200e2c188029207240c51a80b112812e5629583e7000a12025c9c41511352e4601d81c3068e0712596c54f0aaa120254ac66b0c59007e00f8b2c9323007c4c848e3803e238a2dec01f15290b9e00f82e68893007c2244121803e04821c6c01f1dad0c1600f85bc8607007c1c6428b86060dbc182428985160de41444b8d89920eca33ac6790cea08cc5c4c1dd03851a2655c868897032d7c50c4b7f8222263a479c2d711e52de6346847116ef39ac446487590ea11c25b8c2d71c6d2dbe2488e6696d715d41a18ee496d30d0c3a24a038aea0d0c3de4509948221342844871851e130443849d99336280c0878af693af0a1c0c741178bea045a491c92313b2044c4eb4b67811e00ba5b2c2f903892d8e00d818a837b0b6c0de4643807e190a5afcb11021e26ea5adc09f1d452d6601d806a8c6f002431b4b499c8e060a59dc50f08e12c7601c814d00dd2c6e02481c507ce0b3428186fe9633095458bc011029a026c06f4b13808e14b41f34b078092071257fc049038d047601e811c8ee712141cb46a38d461dca1e9c1e107a52bd6350874295e700641d24adf89520a1a55cc83710b52ad612e818287130be40da4215842a0e22553c28f15092a6e36486a8952706440e4818095170b343854a81891a21aa536c1e90076070a516c5971001015601f8054944b201c1cb496387d6121473448a985ae38d2445c50d08e5221628689628d571aac0768e4e8f77390c1214701808a0be40e346cd85e6071a365ca41109a176231fc87d1189186628187088bab00f420483e4898b0edc78544258cae1d6a20fc2bf0dc910760b78823103e1df4092808b06ca3caa1fac54d0a710fbe04e826f04a10b3e00d83a483ff0d4c0b241fd8a5e02a424041cd9c0631d4748878f0e01045e1528895039a045c6ce41cd854a380c3c78e9118ea2bfc1528e031d22045c0fd8423162e2a6c54583d88373161421b4117809e006c1528e031c9e31d47198117039a06e40e4818b033a07f458c85bf148a32620fec1b9014e006c0e4818b033a063c12a8e4f1c66380c3c78e9107de32920dcc5bf1cd6380c4278e9118ea006c0dd81b9154e0fac1d48485162a22a20e6c04f0036001c01c81cd03a700dc67441cd8b7e29140d8c0371995045e1528e03148221343c7884f1d223b14027801b059e1eec0fe81c9039a074c0c58191014207fc1fa865d145a175431f841d0c320f541eb87630d9a1b2c0d8853f084a107c3de816902d6045c5f343f59c9e38cc7018c75163507fe7018e91098a1eba0fec7bb000a0b3c152885b106e290442685bf0f2a380c4278e9118ea013c00d86e91d4a06ec0dc81ff03fa2a9c1f583f507520e9424283b5014213146dc865d0a1228942e9861b03221b34186871f031a22ec12a8e730d4a05ac05d8bc2898b006c1f583a5076a0ea42428a41109a16fc7358e030f1e29142378471079a)) (q (ReplayFast.packedGroup 6 0x258419889e90d6a285c2e680d1011602b4057878913c63b4c3e386d5032e19f40bc828c92c30acc1138768913f009c045489382ee05c446f81670b760e1c33b864b0c9e281404089dd088a0ccc5b987688c232404159817702e2043c46f82270616059c2dd83870ebe0cdc352836d1192009c045858f08a21d1450a86330ced03560b882b1021e05dc46f8901010e059c0b9837d0b62184406a835b05520adc15789e9142e278c71b8a1508a21ad4458873d0d421aec507856d0e86231c42a8b09108f1a4439b473d82e205cc08786b5116205dc46f8451061616dc1c18167035a1b945788b0914321c342e4867d191e1c7c45b88b910fa215439e8c688d6b16dc2d4838306ea1ad43face070dc90356158810f02e205cc06a833306620cdc4ee89e911621db62d483750ca61bc635f875a8c9f16ec1c3864d0ced0356158810f0c2205dc0b888df010e059c0b9837d0b7616c41c380d5043a08ac4ee8a150cee1c5c319864f0c9a27fc50288b10e22113c2b887350e8a2c2444940d58562043c308817702e2237c18580870b6e059c352836d1176009c36989ff0eda278c06a8a170fee19f43488b0905bb1c7c50c40d58562043c0b8876d13c624040bb88df02ce184418580d5024a0db401386d313fe1c5c50a86f10fea1a9445d837d0b620b7439b86950c26282a3b6c1670562043c308830b01aa049448080af1e55184e0588f2a85bb0ac4185810f010e05c40b9837d070e2c2450c81450e3e1a04309867d13c6248c3b68187047e07e40d782dc8e2f16ec1c385eb1db91b4e227808a8c2305c43b28763142a38dc50b42b1920205dc0b8816702e60df42d88175126e235419a82b113761cdc30886910d1e25b406d89ab060e0abc05984e916ea1c5c4a68e37136e08ac3694717844e1b4e63b8f2a8c2316c41be8173056226ec39b867d02e224dc19a817711aa24042dd838713720adc27786111dba26dc11584510da60c24183895712da1c5c4a685cd0daa227c3a0c77d01151c5e1c183871e291b4e0b9817711aa114411582b70ec6059c1b6802702e605dc04588d48d831c4439a46118b620df439a871109cf16a41ba85c31c0d0ac60b88173126e0cd4480830d108e26e415b84ef0fa21d840b9817711aa05c449b80870b52059c2dd838706ea321c1588757116215d427385c91dba26dc115865d1615139e0b88173126e15d43b0817711aa059c27389b70456114435287bd11461c5c36a44e782e205cc49b85750ec205dc46a81670b760e1c33b86330e8a230c46388c91da61a9436a821d0e2e258442a864f088a268a158c76102e605dc46a808702e2059c2dd86a105621724369889711463b343528223043a08ac4ab8961136e2cc432686330e8222c2158c6a1010e321c3b0817302ee23542db817102ce16ec2d883871dba31fc4db865d0456172c2e686110c261a944ca894d13b2255c46488a30e821b4427382b1116219f44d5896d0eda0e6c25c80ab04a61b040ab4847861a1d84389817102e624dc19a817711aa240404385b70706059c2dd8387108e1c344588c871ca23b7437286e718fe26dc350867d0cba08ac3a088c11192165c352871f055e150c4b68e558d2626aa728c0871c972e7c0bb8175193a17b4721c0090059211e38985a906ea211c3878756908f05c40ba86b50d6603e2043c5a906ea1ba4043881f8eae17143ac44cb903e211c2654e3d82ee05c446e822b13ed26360b8817313f204444c64b7f82e205cc5bf4e3b82ee05c446e8451088a27dc32589ee91ef05c40b9817511ee044447f4e359372043c50b4b09821e152c50c490182e205cc0ba8901021e23ea043c5b106fa1ba439a817702e2059c0b985bb070e05d4458875f1c5638a44fa88e51622262448585750a9638d4584822b044e2c345218edd0bd217ac5878aed09de113c411877d010d2c260b989890b620df437487351622152c18c817113ea15d41a18175121605dc472875f02ce16ec1c38b0906da1a9446487470d4238ec5868edd1c7a2c3c2f38aed089e13b43de4e3d82e626242d8837d0dd21cd4588854b0dd605c44fa857502ea242c0bb88e50ebe059c2778855089e11143514e3b82ce1a944418175121605dc47285b70706114463487bd0b9213bc3728b0e961305c44fa8575068605d4485817711ca1d7c2db838302ce0acc15482b7055e290c5658b0f157a38dc58684511c761b9470286a10d762c143a38b0909ba224a71dc5c90bda0ee4576888109da215271bc5bb070e17a476e4e3582e205cc71a88b08ed3022c3be87689c6b16c41be86e90e6a38ac714873b0c6616ec1c38677161a30a432e8c210b8630f2717c2a915472a8c0ac4e2b82e205cc37d86ef170138a60b881730dda2dfe5bf89fa884b14ac3f284250e213886264844c9c3f17ec16c851301961cec0db486788460e9c1d483b507d6219c5594e1d8aa605425d9c5531765382e1708251000a0712273c4e70cfe1b42703c5c10eb5381616286930dcd37f625684b3060937ee20083e6819b17dc0664df98416071a6fbcef704ba16fc6fac60d0d1937ce1f3845307d137ae392870e9ae3003c1d146478c8e115c33c42b58c5a0ad43174d6d8226091209ac003000204d26b5c2f3160d35362fe85be9a9309c434e4d2b801a1dfa67ec20704060c0a209c015082533ee05382510572) (ReplayFast.packedGroup 6 0x1ac43ab495b826e256c58749bb870616dc1be8adf02ae2e9c432498f826e05c40b98b8092e3078c0e0495b82e205cc71a48c5826e05c40b98acb13ca04444b8489784b2291c237486390b620dc346476782e205d400180f48e3f00f41f3413782e205cc09b8bd4842b17e410a471988660fa2368c38706ea1924107466584561992357c22b08a2218a33bc73b0d5d193e01e840907cd17760b980708b4f0fac1f343138b520dd440f42b1890a065e12a869c82fb169c1eb40d58a1a3892043c17102e604dc5ea85b7070605dc0b8816702e60df42d88175010e03540be8115022623d446682b112721d941158451032e0c4c31985dd11621c4419b87350e8a24f446088c51d9a14fc186859710fa1ffc38f83b909de19f42e486e712751776189817702e2194c328808117510c4e0b881750b520dd4189875b0d7a1afc07c4313810e1c44621419781aa05f408a817302e2044c2d483750ac6159c49a88b109ce05cc06a817d022604540b885651262159c32888b082fb05dc0b885bb070e065c46e817d08a2113c4fb85dd13d505f606a88f702fa2634277831302e205cc0cb892b0a8205dc46e808702ce16ec1c3864f1162159c42a859f118e1b4433b86330e8a0d7436046d181aa23dc0be898d09de059c0b88173032e24ac2a083130c9e22c42b387188c9f035447b817d131a13bc189817102e6065c495854102ee23740b385bb070e193c2cf87670cee1b423b3c5bb070e25840b881970626035447b817d131a13bc0b9892b0a82059c32787198b3e05dc46e86d19c7a1b06062808a8c9f03540b881970ac615944f989ef0c2719442d4837509cf1af43ad42258b861d6a0bec31302e2065c06a81730c9e05f411285630ace27cc30888b0862705c40cb81730b760e1c3b2875f13ee22c42738edc82fb05c40cb81731256035447b85b7070613a427184ed13e227cc4f586111162184c71e817d0dca1b9c70286bb0d1e277c4f28b7f062602bc157833d0ecd05f63098e3d02e2193c0bb88dd0b9217b44e382b302fa022a309c5bb070e184a327c17102ee23742dd838708a2113c4fb89eb0c27179c76e422581aa05c40b98197125615040b388550b3e22e43d180d502e205cc0cb892b0a8223dc04385b70706089433e85078dce170c371422582e205cc495837d0b6231cc4fd87370d1e1a444f889df055e184a0cbc37d0b620894360850702ee05cc06a8111119e0ac44c58451045605c411288b10ebe065c2b488f7010e059c5bf870d0a7e321c645865d18fe392c4c682b709de1ef442a871911421b52283c17702e6035408888cf0562262c228822b02e20894458875f032e15a447b80870b6e0e0c0b3837d0b6218cc3a288c5118e21f41dc85c90e221cd45bf853f10aa13bc4c686e70cfa23042cb88c702ce05cc29f871f10aa0c4c27489690d26261a158c5bb070e2652112c17301aa04442dd8387044a0ac44c5422581aa05c40ba89bb0c9e141c112898c8a0f05dc0b98111119e256c22887650ad223dc0b384ef0a0e27443ff450782e616dc0bb817106fa16ec2d8853f0a76141c4c789870e6e1704328808117622ebc2e584a707862602327c0d5022205cc4dd895b0ad223dc2d4837d0b620dd43ad87590c9e1a844c684ef0da214fc4c787370cfa317444b89d194a631824ddc19701aa15a408888f70b5205cc1be85b106ea194c3ad87590d42193c4c684ef0da214fc4c787370cfa317444b8a5302b11b4606a88f709de0adc0bb81730222233c22887650ad2059c1be85b110aa2284368867d13731cdc387464f82e205d4112c6b50c2203e20cbc17702e6035408888cf11ee05c41ae8343067e0cec458895b12e2193c35a898b044a263206ac0d50b760e1c0cb8b0d132b19dc4b0c5c11db9224e2ba8b68832f03540cb8b0f02ee2394115845102ea242c0bb8c6711c91fd611587f48f8f08ac15b83190f8e05543fac36d004e204a3e3c54b08a213bc2cf80c51025065e3e380d502ea242c0b9898902ee23940b889f5010e16dc1c1816706fa16c43fa819705660aa41578a4315962af471b86b5161a22c4228857511261cdc37187f716be1a84576854b09da2daa449c175121605cc4c4817113ea059c33e86930d222c145af854509d2309a3e3c0d502e205cc2dd83870eca1d7c58688b10563191433b419781aa211c3fa819702ea242c0b9898902ee23940b889f5010e16dc1c1816706da1fec0138b1f0e2e165c57687c71486040c58282b10dce179c56a8b0c8f8f035442387f5032e021c3e3484782e227d40b98343067622c435a8aca8feb05cc06a898902e227d41be85b106220c6455e884716bd1f1e0ba890b02e626240bb88e502e227d42db816706da1fec58f85970e2e2bb43fb82b1160a13a43094717804e1b4a158c67d0d1e2d7c2a5871e832f05dc47282270456290c71b8b0c81ab021c0bb817102ce05cc48082b1021e0c2c46f80d50b1a16642c984e909c613b42778a0b141e27fc50b81970c2222c416e86b30d4a089c11589d10e2e2852359c5b702e20acc15789d113c61a4c3fb42dd8b6e0e0c0b888c911761d0c35086e30cfa1a3c16e46118b6e16a41c183750d661fd20cbc17102e60cc419b89e90d6a22c206ac1710562043c0bb88df06162404043838302ce05cc1be80d513a2089c15986111162224c50a876508a2))) (q (q (ReplayFast.packedGroup 6 0x1a9415982b7129a256c2f4864682ab04dc2d4817102e60dd437486ef029722c4325875881cf22d40928088816b04dc05a810f02aa075c073817102e60cdc458833313ba0cc44f4817711be021c303814b0eae1144188817702e2237c22885a906ea199431986f0829716a42dd838706ea052a0ebc17702e204dc05a810f010e05cc3b287610eae2864310862300e105560bb8171026e02d408788df04561d5c043821d13ba06d436840e782e204dc05a810f061624040b3817306fa16c4073858d0b26138c27484ef09da283c505895b13fe184435988b10d4a0b743748e2b0d1e1cca073c171026e02d40878901010e181c0b980e705520adc15789e912b6278c35a88b10292263c584870d1c56051445c88af1d9a05542b68a0f0d7619ac39e875682ab05dc0b88137016a043c46f816710aa11443a187570d4219aa0a4c37d0b621a440a0c7110e65039e0b380b506161fec073817702e204dc087876911bd039e0bb8171026e02d408788df0616021c3038173089611444ec87570c4218944c78149124502d609b808702ee05c40b38173070e05d44fa890b11ca050405a815503ae256c3b184ef01ce37ac18988b106861fd458683590b9216643238afc8b33059c09b817113ea05dc47281751216075c4ad876309de05540a08173010e039c6f5831311620d0c3fa8b0d0aea02d430384450ed2088c53e8623131e152c42a88b90e45039e0ba890b03ae256c0bb88e501ce198c58640e782e227d409b85a902e616ec1c3837501ce0d0c19f88b11522052e32682250cf1039e0ba890b03ae256c277876302aa02d40a0817711ca021c303816702e616ec1c383590b9219e40a586a501ce22ec0388621131e15262a58722829705d448581d712b613bc3b180b5028205dc472817113ea04dc043860702ce05cc111821d14fa2a440a586250c9a263c57b88b10a961c8c225857514590d663b186070f921b5458888a30c461a941118a7c83af055405a814102ee23940ba8137010e181c2db838302ce211c0eb8b7b0dce172448e8b0d0ed6179c01a8b9883af04dc4238155028205dc4728171010e059c0b98deb062622c43af81d70fea2c320ebc17102e604dc0438deb0626285c4584155816a05040ba890b010e181c1b382b7055e256c55e81550d221a4c4c78b05016221620aac17512160adc4ad82a9118a16dc5d640b582ea242c2db867d016a0aa415b88c5175a256a05ac08706fa16c433e835916221ccc0bb88e50c6229f4111814102ea242c0b889f5026e181c2db85a90706059c1ba80b5015a050c05880af160a2af425f84bd051a0a1c4dd80ab02f221944ad84830e22075c3b184ef0d863b443ad87fb0c66194c3228155067e1abc55840b582ee23943188a7d044605040ba890b026e059c2a485990b2613bc05a895b0f6a211c1b6454982ee23943188a7d044605d448585490b2a03422a4c17512160504790435982ee23943188a7d044605d4485854b0a92256c27782b70bba02b41ac88568bbb15244ad867f160a1a0455e85dd02ee23943188a7d044619f40a080870c0e16dc1c1837d0b620a3425f81790736075c57687170fb9152633e817711ca18c453e82230a922c343b0814102ea242c09b85b70706059c37388470ed6179c5218aed05661c5c1b645dd82ee1774318c67d028205dc4728175121616dc1c1837d0296263c2a580e706ca089c1158a43161a1dac4ad868109de2af40c3828d015a3c82073c14b131e05dc47280870a922c343128af708961d040bb88e5010e052c4c78549161a189457b814102ea242c1c1837d0f66039c31880ad157a07d414645498ec205dc4728175121605c44fa8137010e181c2db838302ce1f1c228895b0dce17244028311913e22020a5c14102ee23940ba890b010e188c3138b0d15ee08ac228854906221ecc0a580ad01622c1450a80af157928562d885b7097a12fc0bb88e502ea242c4dd836198ce256a188c17711ca1df44094141826e021c1b08363062a0c440a0831914fa2af45888623161a05dc472845102ea242c04386070b6e022c068802709d213bc4408b0512b619a42e48e04940b1c8c2258a2c923b08ac228891c93a305cc0bb88d5131204dc04382230456255c3118756936f1884714485f88a2217c40248278896200441383f6935705c40b98137010e37ac4d580b30222150447b867d02ea1a3c34880db13e2277c27480b1055e2812059c137135623dc0438deb0cfa181c0b8817302ea274445889b70d1e1a4406d898712d214ec27482af016628165e88511092e21143d18f2a936f05c40b9892b068615a40bb88cf0b6e0e0c0ba8b7f1c5214fc38d88af116e3b3443e87430e8a1a8431986e50b922014502898a9357021c6f5867d026e181c2db838302ee05c40b981750226045446689d111621bec2b38337135624f4186871d115e22dc766887d0e861d1435086330dca17244028a05127126ae0b8817502e623d4347869101b624cc49380b317a1097e0b88173026e021c6f589d1116224dc19a89010cfa059c1688e2b05b21a3c34889ab12da0abc05987fb1d96097a3abc17102e626dc0878a148cd705c40b981370b520dd43ab866b1161285e4fd866b8b6e0e0c372817702ea021c3358a058bd2179c01a8b9f173a1cec5cb49fb8b760e1c36b89e58b8a19e24e8c5a906ea) (ReplayFast.packedGroup 6 0x1a54115895312d20c3c0aa40af810e04dc05a80e7015e04440b9853d130614ec4c380b31316023447b860702ee05cc467845104560adc27785b70b62022c3c48027024a22047958805015a172c25f839b1301039e0bb8173016a04dc0578111119e02cc4c58451045615a404688f709de1d8c0b38148816705cc05a8137015e04442b4808d11ee13bc3b1808702ce089c07389450166167c42a80c50f4622e40c3814b12a5061e113817311ee0adc277860707060df43118b7f10a625a40c3828d015a3caa0a5c17702e6233c111808a816702d409b80af022205cc073894502ee233c04688f7056e1d8c0438171089611142278983130a260431285eb12a602cc11188b106860abc0a040e7810e04dc05a8111044e05dc0b988cf0ad2023447b82b709de1d8c2d4817102ce0dd4112844b088a260c4c2862116fe039c37486ed0295039e088817302ee233c0b388f70ad2089c112844b130618845bf862512b2181c0738720844f05cc29f853d16fe18844c14225844e05220a0c17702e6233c30381670b2a112c4c186250c4225645bf86a511761c82057c08d026e02d447b82b709de021c2db817702e205cc2d888dd125615040578141089611444f689f70c4a248c18a83c91e42105451f89f0815f05c405789c702ee237404680b5026e021c2d48375044a112c2288e3b13da27dc3ac86210e1d089647b817102ee237411381731256150427787630c0e16a40b383750d82220c2cf856513de08744fb80b30c96089210ec5cd100902be0b8817711ba04dc04381730b760e1c0578e3d0446087449189db0c4a27b422581410bbe193433c40af816a05c40b9892b0a8205dc46e808d026e23dc15b84ef0ec6021c3038167015e22c42b381d713d6097c15781410896114422289ed13ee27bc312862117b6248c5bf89db062a1c841a0861c828304dc05a817102e622c415785671256150404688f709de1d8c043860702ce0df42d88855117205140a08b7e855f0df42d886e90e6638a212fc17102ee23740b385c90bd6097a0ebc44f029102be05a817102e624ac2a0817711ba023409b88f709de1d8c043860702ce02bc0eb85c90bbe097e42f89f683af05c40bb88dd02ce16ec1c381d713ee19e471d814883af059c0d6c45102931b042cf40af82e202d404386070b520dd42c785650ac627bc4f980af016627dc273817102ee2374319810386221992059c5bb070e192c33c40af82e2163c30385c9015e19a42ef89f6815f05c40bb88dd11021c5c2f289ea811b02d409b80870c0e16dc1c1817702e202cc088811311ba27e404680af0fee1b9c3b589eb0b9227dc71e88050e2e2202057c08d016a04dc059811102e2044c4fc8541010e181c0b985bb070e19f46f58313135622c45bf85671c520c6439188af1d9a02bc1ae8e3d0e8a17a43198678815f19f40598137016a044c088817113f226ac5bf83190a82021c3038723116e21f44578ecd02e637ac18988b11c52159c046817711ba16dc1c180af06b61d0c35086e50b9217a40a4866913ed02be33e80b3026e02d4089811102e227e44d58b7f0632150404386070e4622ec45c81731bd60c4c458875f011a059c35280af067a2312057c17102ee23742db83830e2e27ac2f686b90dc9023605a8137016604440b8811313f205d447f8541010e181c0b989c7035a19f46f58313135622c45bf8e2906321c8c5cf88b5024a040c4f8869313be02bc5e8808d17c106b609b80b50166044c0b8811113f216dc1c185068293114422789f70bce27aa059c0b5026e06b40598149070616dc2e186e6835b05c40b9898d022a24ea0a4c0b50b6e0e0c05986e2816b04dc2db838302ee05cc05a898911aa0524113822b129a1d5c0d6895b0ed617a44fd86e4835b02d40a4817306ca05d447d84ef011202d40a489d1131e05cc0bb88d50446255c0438137131208ac3ab86251336151c1b186070f36165c16e872082ab13bc15b83c48293075c0b980b5131204dc0b88937066a05d447d816706fa16c40a486e905a21ccc18988b10ebe15d412f895b056e2a8a0a4c1d702aa05cc05a898902e224dc19a817711aa021c2db838302ce022c01381490616256c37182af035a37ac4b68b7d060e0db2185c17302ee02d446a815502ea319c47d414982e605dc05a88d502aa022c013817511f60d840eb8173016a26240b88937066a059c157830b06da0c1c4b686b102910c2e0b9813702e21d7c35888b0855f05d40b980b511f60aa4157897912da1ad40a441d782aa05cc05a8989026e05c449b833502ee23540eb858b05ba0c2c458808b0f0a0d647668af486b30b740b980b51312263c186876102e224dc19a817511f6021c30385b70706059c3c380270b2e0db438e82b70cfa1b8c4ad430b82e602d44c781d702e2162c4c4830d0ec2055449b833502ea23ec0bb88d502ce38bc4bc86b512b60adc3b441d7931e075c16ec6e90b520dd40b88173026e263c05a89890dde207c45841d782e602d44c4830d0ec205540b88937066a05d447d8137010e181c2db838302ce1c8445788b911763b3435282a9056e0abc4bc895b12da1ad445885750e86215435084e91caa1b8a0aac173016a26240b88937066a05d447d817711aa04dc043860702ce0e1c2cd85950896114422289d90eae268c3128621131e25640aa87211176)) (q (ReplayFast.packedGroup 6 0x1c8e67685f319e91c8627884ba8abb019c035855d02a1105e20b83048e3b053406c4717854203da386c45308311bee0b9817700cd1bc6300885a897f13c425f46ed8e2a17cc43146d58a1e04ec1d883d8866f05a419b461f8e2a1bfa2a0c1850c3e213c3df450985423c12271c50909c61502368c34d003d030e061806e8d9b17f43db46c19c9e38b473183b108e51aee16a80cc863f04a418f46b5868a0c0a1e2c3fd07890c7e18f81508d671c1419087328d5f0b5472246a385aa0912348c5f111291a3e1f48df317851a060ba817301ad19fe11880968c4f072431381c483cb00ec0f2466b8aa21cba0fbc1f703de0c0a332c1c9059a2c1a331cbe5072d17467238e15106e060c1cb85d10d151936459868c8c97143c16a8e6c8c63143c1eb4627859a3902311c3310fbd185e41788391c8e184e3f48cf68c2317d440388aa8b97172c673460f8156093a305c2f5036917b62a6855507cd17962878cd88bbb180c1ec45cb8a8e33b22d3c01101b9167e01e842907fa0f922cdc4cf08fd166617a8ae88b2b14ac5df8593978e0fa22c7c5f5117d15a617988728a8f17d41f988608a7f142429f8541873220444068e8710a237d40c2453f8c1e182c0c284990d19142672787b710c22144743868d0c2e0612283c485174513be04f878c89cf140c71f44e38c1e182c0c28b39093321443e04451876e2892225c50d0bfe386a222c50d0bfe399a212c2d7019b074473e80cc87c7391c7198cdc8793091473687e70a063a6c74283e683cb07945fa43c5880e0c121b6c537010d0d9612c836385b214447364361807a14ac5df864f080e2be21aec3e507d20fac2818e7a86b7399c43083598a06169a1a1c13f039201ba19bc75f14050cd62fd8866828305040e043338eca217a189c04119b50c462f88508854b180c15241cd8bea0732187c42515fd01b601d806c86170d1c6064307985e0f9210fc08711c5013e2fa804e82cf114c0b341038456040a05ac21f01690b762008cd2835300245b341478ec2051a0d3c1a90702069a168c01116390abe01e83e2851b011436641458a96051209bc0a3026d02361a5808c84bf13ec7024227808237e2112c04516c9088e055847e843b0d2c62341d787d60f920c4c1e30312063c0008003001a070c62f824e835b01241f341878656155c39a416788aa0e920aac4a708fe052e00183a682930b8467e410388a2040a0a0c1c300820014082876f100603ca09bc2a1049d04562a8873281cf004c0fa818a816b18e41dc40b381120a5c3f78798815f0fe41d2845507c90236383857b0eb1021e0b88173026e039c45880b5015e0454089808d010e159449885630c2624d2046c6e90625021e09b80b5015e044c08a817102e6021c07388b1066224a4199876d1249021e0b88173026e023405a80af022605d408a88f5056e13bc0bb88cd0ec6021c30385b702ce16ec0a4814b12460c24059853f0a7a14ec49e892f126618840a08938816722ec303817102ce05cc2cf8721016624f20a5c17302ee05c446681670296167c2258451125e189449c414b82e205cc0aa4149811a04dc05a80af022605c40ba8173022a23d415b8177119a1d8c04381670296248c0a481558a7e14f449e8627125d052609b817302e202d4057811502ce02343b1811302ee23340ba88f5056e052c49184ef010e181c1c18387029224f4059882310fa188c49c822b10be08743de85c912420c1c78a892682970c2411186a48293023409b80b5015e044c0b8817502e6045447a82b709de05dc4668763010e181c0b3830d0e421a9445c822b0446215449c89230896189449740e7811a04dc05a80af022605c40ba8173022a23d415b84ef02ee23343b180870c0e059c37d8567066e039c49e853f061a1c8445c88bb10aa1a942258451044624bc49c86251245039e0578337016a023409b811302e205d40b9811511ea0adc0bb88cd0ec6021c30385b702ce16ec073853d0a7624bc49986210c4e24e44918309028324742e485cb1e3624b2073c087026e02d40578113022a02cc2b3808d02e205d40b988f5056e13bc3b181670b3e1e8c0b8817502e6022447a40b382e605dc0b888cd089611444978621127102be0468763016a04dc043860702ee05c40b3817311ee13bc057867d1bd602cc088854111ba0c4c458856701ce113c0eb814110aa0d8c11188b90e46248c3118b7e81cf02d40b88173026e021c0578deb0166044418988b10ace05dc46e85410cfa023447b84ef0ec6181c0b380e70896209c42a83cd07a222843518c5c81cf02d409b80b3022205c44f58173010e02bc6f583131162159c2a0867d011a23dc15b84ef0ec6181c2db85bb13da039c1c781410c422dfc3e485c9078505060b8817711ba059c4fb8e3d0359039e0b88137010e02bc6f580b5016604442a0867d011a23dc15b84ef01ce27c41cd8c630a26193c62d40e781623cac24c883d0f3502ce0b88173026e021c0578deb062622c405a892b0ad205dc467867d011a23dc15b84ef0ec6181c0b380b301ce262c0a083630446254c3128623130628145bf414182e6059c0bb88cf02e224ac2b480e713160d0c0a4844b028226dc4c140e7845606b2059c17102e624ac09b8087015e37ac18988b1068602d40bb88cf11ee02343b181670a7e14f429d822716fe260c4c3898b0c4e) (q (ReplayFast.packedGroup 6 0x16fc37e895999b220bc70a834307310f26247825707910d0e1f58003000a095c0c283430175242e1b287cc87a3123412c83c992f2263a1b2c3d106ca028c00283c91216123c1d785fd0c0637b46f489e3086633e21e4c3c907a20d940018959157a17f43018db706ca00144f18ddb086633d255ec8e91acd0f261e882d506ca2af430189591b6e123c12b83c8957b0d943fd8db7130225621e8c3651b0e0f441b280051ace310c62543d186ca028c6cc836512b2123c12b897907a236dc4c7c811107200141ac49298be2376a1b2c92906ca1444051898f091e33644178e15072e0edc5488a478b82363a4c7c3650f0d24a61b28511148e1e1a1b2c3651252180455e492986ca19f44c78af10bfe17e42f989d7091e0d8c12a8aed000a268c4fb89e3086624a24ebc92f13ae2532578c365157b0b642888abc95db35fc6378d52931f028c1b282d90a220434002898f125e2af42ff85f911aa24b45018a738416089c2198bf914e60bfa1b2c51106ca180474486010a22000c4ab8cd9131e1e7c6b1436586ca360c246836304b624ba1b2c511021a028c1b28aed091a0d8c12d8e890be61e144e3894c95db0d940028d63186e312a494c92919ad268e4d18dae86cb263c1b2895693ef27dc6b04adf83d2285a56acacb08e12af655e8e668daf1b5c34b4acb890a039255ec485032f393c072ce3301ca09140cb86fe938f00144c581e3138d2ac60ce80e6954718044c043af90b621ac70a83ae8403132421182008eab31143aa4a919b3217e46c94a7d8e4a18a21e8c48f107220443db8cd907a20e6253dc29f176d030e327840903ea030c63740978472025a275c7251bd61c2c5ec837309d5291e7328cd8948709c46374a3f8386080c5ec4a198bfe1eda4c2c725130927ae34c8c1513d5285e204862e942b07a40da864f0812283e382862e86af0d5c3ad4a0b8a1e17ec7334a05800a33440e349858d3a1a642f6898485631edc49d82b112f1280e04c8cc693ff07a4204862c81db17e407649fb891e354c6b085fd1cce26042878d5893f3028469349f79862262c6e748f78e4a23dc6f549e3891e0f941f483eb0a06278a4facdcf1afe27bc69d49f38e4a1a724f8c003125e24b43e689ef8bfa23a24f6c0a117d523364668de293d713ec37249e99b6236bc2fe89a31af1278e73c8cd893bf373c37d8d8093bb02846a549db814234d24ecc0a11a81275e3c289571316078c55d8bba8df7000c002898b03c61bea4e8c535010d271e1ba837d05fe07124ddc6650f6d26de6ea85f91b9d26ae001898b03c60df41c189d6914316dc2d884b91141268e608898b1ab1176612a85d90d35266e1f5862c86cb12341b2498f84ae123c1b1498d83ea18da4c5c003000a078c61147f5891a31543fa436d86ea16c41be82ff06d926262878db6930f346c2ff8d0c930b13ec25d4983814636324c0c48f127525e60028e870fd23372332ce870fd20614332824492db028469e405785b6015a4b4c1090065256e04c8cc892b3026468d49578132345a212c2590849150612a854092a735846ac85f11275253604c8d008c3721b430d49458146362a49dc00506b524de5e78c4a8f0f028c3c349319822312c6bc492f8132341a496c0991a2924ae04c8d188cef026468240ed9c9e03b433b49299752312a493c0991a2109ee0ef827a924b02846654923814234e2456c8ad0d3924860508d2e923b02846a248c98bee23a23c0c0a11a8d1d1e3a381590f022322485c0a30132347a480c6d70d3523fe44d879f90661e7c41c48fb8a260f5a0c3c69b030e1a6247bc70911eb0d2c3ad48e59896078437d48e384fa063a46fc69d0d2e20a61628ba48f3f31d43f48778832f1c4c0cb468b88360fac2c243c9800a0f221fbc83713f90ade28785f51c35050e24a825b048a1f9c3f087951d3620dc05c80bb072e0e64345814309da111c15b808907ee20a43cf48dd814a35ea46ac0991a19233e18d8286919b17f46f848c58be23b6220bc40f082d22fe2fd87b6904f17d441348238bea208a459c08f0ab922c6298864e915717ec3018de6914714c41f348a182ea0df40b98383050a036a08bc469022d209e2fb8826913f3b1c2384895800a3a6c735835987320d64238488382f61b1c30d87130d3d17964068e630bc921ce248847090cf0bbc0e3485f87d618da0d1c20b034521662fa87fa90af02846944853814a026468747cd81321f32427c0991a39211e30186ae834700140e381a3059a1f5a41ec41b0105209e2f88de4904717c46d8481f891e28923d1c5f70f45200e30187fb8a1e16fc7168e6b076204ea3fbc20b14d91fd62468b3a8fbb17d41f984c48c3f12542e8402180423bda011c5f30046187a1bfc227041610cc1bf41d78866075a3e6c0a119fd06560ca87cd11051f462468bfe8f93096c35147c78bee06ea29fc49504ba14fa3dfc3eb09891ef612b81828a831c4c2a045d98d8e17623dac5030fa21a32309ce870c251ece2fb81d105aa38023d1c02104ae29ea3cdc5f70d5d1e6616a81ba8f1302646814787813234223c2c0991a251db604c8d2489c7123412c84e28ed7028469647698be2344a3b1c25b01711d6616c85f31c891d5e17a81c48cc7143c331474183f2157239ec5a10b5a10da30ac1c90c6d175e0f4863683030edc7238e15106a06043f586150bad) (ReplayFast.packedGroup 6 0x80403c80050286123c4f188951a9a028c61942018402028c0a1848f00f2362c2f2839714160edc5238d9287a7000c00281e3131618644d581c303160e1c32487250bbe2f62100c0a300f235d4051807907a636420a1c78700f3050c1008079091e147415b864b0cca1472325c00512611476325851d0cf614740a1820100f2123c0018dad062627bc6da85c51b61147610080790006143c301851c8cf7192c2e48143040205e403c848f000619ec264846f0b8227a43cf464b8286080403c848f0c9617143518d791416277a351c143040205e403c848f075e268c2fd89f68c97080403c864b1b0a13243d28d7f07d607d4670863719450d9600183648d0718a432287088a3b1e7c66c41438a3a050c332c2010006232228ec0790286123c28e864b0cca36141898d7c8ccb17144c085f11b010d9600288e48287199403c83cb05aa050c0d78201091e02b40868003000a278c44a87e71a9a091412a818d0d060d946e289f5062617146e9436586ca0014234838f0d462614354cdc906263772351c5c5130a375a341c19d196210cc64946658c9614746bf8079091e35f41db8397101a398c66c85030c9d147632585c31b0a001403c836513c6106c100848f000613243d2846f180233841f58831086210ac1f38e09194614745c6819d060a0ed44b4464b800a000c47282008c3326ac302c1e306871c9431542018c0a08041a18079091e354c1d786031ab11816100834300f2123c302831313f617146b2460580f2123c44a82010686354c6a686651ab90d0e03c82570c0a123c1a183b7072e20442f287e90d4635e21a1c07904ae1864302848f0c9613243d2846f105e1e441a1464b8cf6192c6be85c31b0919ee6d686778b8636d230cc48f0f861f043ca8e6b1c6602ec6b68cd88c0b01e412b848f112a263c3e187e70f2e091405d811312b1080603c848f0c320c4c30282011ab2357450586658b82358230cc605040201e42478d591aca17942e18397076e3572302c20106ca01e4247800513c628541e58d5f19ae10cc4a943d3942a0d92100c78100f1075e3f38cf682f717ec100407982f6132403c88d502761fec418882f1c1238540eb8927076e1fac1e78b8c83af01e446a87fb0bf61704496417b80f2242c46a80c78bf61fea03cc23f021a0d9400180c700f21a8426483d302f6075c49782d5124e0edc18988c9090a1e1439286650d3a1a5c147827d04ee1b945d2881d0a022bac33d80f886270edc0f0c4c918ad075e1e980c70006170449789ef125905ee03c84c9018e24bc0bd85fd125a255c24681d682f72a044ab4079818e01e44a689f10c66242a063c17b07a6031c35080050b8e280c10581e1038505ee1e9836502f6031c26486a1000600142e0892d0be2393c7198e63140611cc28183e908620c4c166824504aa07840c743d380f225320ebc0050d06075c501417b8f0a06bc03c860502f50f462428c5682f70d9406384c900f208fc002817b091a1a0c1f583e7129a078c50781c4818f01e406383d10ced031e11f80c70f0a170c3568927129a0edc188819107a5031e0d78607018e181633e89d6818f031c4a643d1800a026449b417b8f12031e04c89aa80f301e406387850f6624ba03cc17b0d4201e42e38a03000a082c21981c307ca0ac602e807e80f30d94456817b0992031c00285c10f0a24b42f880790f6e24ec1588e6312f21214393847314060954281869b1be60fa42f086dd08620c1464e8b8482f7031c456890b1256170c4938785076e335432e85f1062221b40bd87b6818f0d941e8860509921db439280c7090a1a7434b82550d8e24bc16a82450fc61f9c3ec8e6b0d5211cc39c8618818f0d943928005131e1a0c74383eb07ca18a431782370392191c0c285db018d1db63b6848d12ad1db630284c907a200144c788950d063a1c1f583e50eda096444b81850e7f1c4c39f476d909e256c6a684330ed918161e88365125e0b5430289570e4a242c2fe8e4f075e38cc407490b92561ab62e2892c8c0b123472087e9131d0f4630383cb06ca06bc1e886ad0d4213244568725140a0ac4166890b06ca1ba449385c7076e18cc30288af18ae1214245869d0d2e1c6c162881d174a2c9a485c3650e4a242c242869d0d2e09542ed82450c561f840e48e7e92170d94392898f0d0625e41f582550c52176c34c48ad87a2255a356c3d112ae24ac1b28725000a17142e186ad124e0edc45684850d3a09540c281c9147e280a456c365131e0e5c4bc880d04aa398c34c84710d621862407c48511591cfe0e4862e8d5b0d943e187c1112a38cc242869d0d2e09543588a8b0489199634e869704aa1b1c121880f0d5905ee33282b102f61cfa42bc1c908971c94317436586ca112c3d6c0a11a85112e0518365089630b237ec48f075d112e37e844b05ae1804485836500061edc48e87770fd2091412a82570f5a215a48ec48f08891bf64858aa308971bf4485848f06ca294448e890b091e0d9405180050142271c225885717c6312a4e3c44510ae271c4ee4a518dfa242c247836514a22476222891c94a3242c3c0c257091e25e441c881114a11bf637e8abd06ca001448589e3014226042fc87810866333255ec0051216278c1b280a3130217e42f980a1157a10cc6654abd8ed6271c6a746fd9216123c12b898f112a1e5c74387e9048a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x209e0438bf08fc7021c5f6430b810e0c2a183c087060d007e043801e8ee3021c4c845bd810e16f2173c08705cd112604384488243021c090438d810e0e323b3c0871de10c1604383048607021c181475d876e0e5c70b83d88e3308dc604417d8bfe14340be46c38542094a356c0430e311a4e00d818b1ca60b3c1d386250bde170c27d8693058a1b8a340c1ed0476062a325c04305b918160048ee08b9b028c46645bb82b611ec07a82bd857a042a2dbc3ad12fd16c6007877e8b5310045d08001074912e60078ae487b72fec295800507d10f4e12a8868873f209c35643878846032a087c003021d05fe006817e8707010c6294375801603621b6c1e3031505de17a825282eb0bd443241719c8e2ad2088c48f18ad021e1c181110706021c0ba817702e20dd41c38001175230f4646807b06da10cc20d81fb1862085462182f5061d0e1e04380a302ea1dfc5d441118222021a1c1c087014627721bec5fb10b9021e0438c0686db05d42d4817702e216ec0208c8d00f6082c21b417593ae05d44e38c71000d05d65d4817702e20e1c1ba804300f6262c03e411181461dc2043c087014a08fc1c1817106ea05d408880f482e710041d2411181e6135c151410f873e1202043cc1906da25ac043823f0b6e0e0c0b9837d0b7616c41c381750222000c050809900f212f414385c50b8619e437383db0922096c0878ac515862f7c5f78be90b9a19741d4890313da0f4c0d243db8b6216dc25e8003070616ec1c38bc117960e9c1d483b5078e2f1464481a503220c445e483d3935610044d1411186da021c11f811107a60f6c00c84b887b70e0c1be838706ea3afa1e9c36d0222192c3408bba86db30dc043c08701421dc404380a1131d021e4b585c3184208fc1b6896b02ea05c404380f307b6170c2e28003070605dc1c38b85005a06440d28099000a08fc0bb8171070e0dd46188ba9062201ec61483d3041d0f6e001817702ea0ed40178b84810f25ac0b88175010e0014438408792d6228411f836d070605dc2dd838702ea021c007802d005e06441da83c1034a171433c83db0c0a30a4618831118410f6e11f817702e61d744d1408792d622842db817702e216ec2e183c71752323403d85c503f6106c14785a90b7610dc3618767074a0f6c2008087059a091c3f1820d185230844628c3092d708fc4b548a191421dc4450898f82e205d443880f2914308fc45085c312d716dc2d4838302e20dd40ba84d9054603e2450c177000605d42dd85b7078600bc5c78079171521c636180f48ee316dc2d48171131d1a06340848504aa05c40ba80f301ea0a3c2608770822305c40ba80f310e203d2087c17102e625ac4f08111021e39b225cc5b70b6212e40b9817501b2005c450436d8b520db24eec17102ea0a8407949d7806e2ea24e8c3eb18f1271e05289c6934716a41be85b106ea268a4e3c5a906fa16c41ba80a30142268e17d89d0931f05d4599498b8866083a25ac4af096a0c124c4c2c9046a06aa4c0c5550979205e40b86e492d309c434d49618e621cdc28c85571245256e3728ba509f611fa424c5570e1113de27b84fd08fd18fe1e183c7001e0ea22cecce7084633ba2c8c4f10aae0c121a7c34f01ed145619387328773028c07b43699002212428a435f8b3a0da41af85910c6a0ee431f874492b31c9434c4957823e05924a9c00504a125360048eea927707640cc818a903f09c440f4799807a0092251c4a309011ad615c86b48cab0b5432a87988da30ae43ab86d11d5d1f6e3928deb0e1615ec2a6853483ab124455a8ef701761a34110831703aa1f6c0a249379ada11c2102c209040924b626a8482924f249c6e18d370a2636aa493c9270a22143469a49279312350a491c0ab09011fb62f687ec923b01240e1490b8a9e14e2472c0ab09ae233615080fa915b22ac6ce8da50922342a455c8ab15de343a455c495091e36fa451c299058603ca44ac9610cb1213e2ac8150903f2fcc128481d8d3a1a5c27f82c50dc9203e31686290656155c39947f3894e11fa2c9c59307cd1fb6278868e8327064c0c147c18a9a13c42bb83048f131e241d3479f85720afc34c47918bf61fb2318c13b1d6618c23c4c3a917ee12023c3c3a7074a13c4602478588060e9230cc22d0c311e06140818c8edb10cc1ae41018ae60402199c16f0665015600180548d5b1ab446647398ec23c9a393c6010fe509ee00b827a8d5b17d445541bd8c0206f205ac44301691a8e02388a28cf7002453c439d8bea0e72332c88d1bed192e0ba817301b22eea30cc13d06a6084a2f2ca930c6d08161028302863b0c7417d45df8e4a1c2228ec03b18950d66005877e856f0b340d9c0410389050e41c881106b101e603c82b70366050c2478923062627620d9c5c1036601e44ed82b700f225b44ec83c989920e462fd84230b7e21ac40a8ab3072225fa15bc5c30b8a06cc03c87cd1246276c4b683b70bf6207a0d9c079036608060518c2c836700140a189e3091e22540d980791a9a25b42198924836706cc03c8003000a239449041b38286123c03c89f904ae263c1e48e870fd206141228921036624ea0a1c7cd00f3080403c851d0286123c15b89448a3b08040a1848f127617c405180050286278c03c8c32840301e4100848f0f0d080628e820100f20ebc30189448187000c00280c28a3b) (ReplayFast.packedGroup 6 0xb14303867d0dd213ac385831f02da0c0c32386b513ee19e41a4863301622d3c5a88a8715522c8c48b89a9167e2b5c50483190432152c15940b1912620ec05889b3136a264c47c895512be26844bb8935062e0864159c44105520cda058c16b0162243448d8919122a1d7c38d8a0f117105b610b823b046608f430e889302da2a2448c8a6913660acc18a80b11e4105b63b0871b116a22dc45d883f0efa125c46588f912aa252c4af816d062e0acc35283411369232e058890d0da6232a30ecb4f16ce2d445438a5f1552245c4d48761062e0acc1a0861d02891d6e16285df1bd60d2c18d83030ce619bc398c6b10dca168c47b427f93e609cc13f873108961c94315845d0d2e1d6c2a783050dba140427a86d9157e13ac3858825114b102429a48938a8a150c4d9483b892e20ec05e8ecd11721c6c508889316c10bee33c83730cea0bea412c1310252004406c44eb8e4a18ac10e864509d51d6e4f9827f0e4a18ac34b82c50bbe37ac1a583030cde1ac43ad473188961c94315845d0d2e27cc16285a30e62177c3a98b650ce60c0a398c5a308961c94315845d0d2e27cc16285290af61c2c2ed86e513ca0dcc11986c594da0bea326c64d0489166605588250eee206c72385f703a2229212fc2a109ae183c0ab82230d8a170c12f417582ea1b442cc41c5808a0bcc146873103892df6133826d0605169e13984ab0b4d2dee29583e095ef100476f817295e710045d082dd15e526ae39382db13551cfe57b873f10e92bce40c8af308aa12d243ac8751ded034e5c9841518de07d407383bb077e18fc0148071064a034c42740c3807a004c0618006861706d41858a6c8537099c14d824e96f30bbc18142b18416010415881c296eb118c1d24693833a0f043494b738022004c141495385ea254c75747198e4a0e9422587190c512da60828b6896d70014000898a889f113c400497592ea26a435389ae96d300040174b6782de05ac4684b658e961d3c37283810cf12d7e19f85749677086c0454b0b8ebe2c2a2b6c56b0ada2972165c50105961b92519c6450eb5288e511833d067228ca344c2590d111c163828c50932b119411e8994967316042ef4b3390163a443d74b3182420e921fcc3f906091e161db8be682230edc088439b823a1e14740845507351b1643286c50b8a0232593c4a709012c7e3258043120610ac5d0498985022aec3c089890d3509ae1358908928305344a04b1d8086165255ccab913f92bde248825d16f109be04e801904de2bda035c069176601aa207c1f5081e112a588c45508c601f2587c42b07c9043e25383a1021e0e9a586c0a51c1d2c2608280f292d717fc4b5467f807a0c1a22cc4590cfd2c16139824e960709bc09b4afd891a0c4a57bc871049d2bd62bb853895e318045b8415180e218bc773815089a302ac043447b88f603cc268810a95df054c26080fa8d6b0c6c35a4aed8af2114c1824827845e0e041b9882695d700f42ca439b92060e6c29383e6958b10540704665892211c44178e6b1c8e1992561c2f50573094415c825293ff29b44ff8bdb0ba91336240847f0a2e13341824abd893e166a55ac52d0b2519fe03b867e954711641824a938c9e17542bc8409002a05cc0b383a909f23b6c18246cb8d921b2a15cc2b915fe2c1c620801e9517092457d4781802e1e0253cc04506db078c1b681c50386063c60e822f13ed047e08f80e901b129de200838294a301447494a4789aa0c121e1c00b020a0f0a4f4c0490b290f0e019802d08c60f0a142c1050016120423f80dd01b213541928553050a0b0446648e58a063862409c2f9044d1fb604880688e8f14ac24046c382ae1fb449140f181461b0c07888e48e63029c1288cfb003d18ee0228f050da215a22f4c0a11e69173e11d85e913c90a5e1538296810b05b42a280b10109065636785cf032915d62ba863b0e8d02d605a833f13d113b6175871106a2094a19dc33b0ae60562044c2a909da0222145c2ff05160d1c0e1441d8e620cac61a436b89422a0a1b3c5c50d3a1a5c13b86e4809b31a40268812810f021c58140d1883a0d9c1b580d0945b12ac55f454986321522507c57108822152505c16b0a9628b40a245eb847617ac6044a058dba0c12501c09913f7004470644cb88d6158c26540ff8ae603fa44ec1350ef50ca600480370c6e0ca403446e78eca2272269c4d30905069e37381a7035608d455d49f786360d1c18149f5974237ec1c6817293e30e341f3430788060c1a4f7c455060927b66eb82591b2527a653b815893bf277c65249e182b603ca4efccb304b2326a4eec58309b1275e2c180f2938f10541d4496f92de06121a7c34f02c926ae3ea87a90231268e2b28427887e0f342134991813e00642548788857b03d407d84fd0579263e0ad80f48d87239426b86c3025e055a2afc57d0b06055a196c099020a03d20a8c55f065a05424c5c4a70f1125ae2868e2c8f131e2423f481f86360c0a043c087103d1e260438788840b021c1024787810e1e1a25ac0870969164604385908fdb021c3f6468f810e1a3a2c9c0870b251b4604386d08f83021c3e046b5810e1ad220bc087082d1476043851c8b2b021c2ca43c5810e0f120fbc08703ed240e0438dfc8293021c0a441eb810e07aa0f8c08703e123360438c6a918b021c67e48a1810e2fda438c08717e5)) (q (ReplayFast.packedGroup 6 0x17042f08159047605bc38585df01b20194098843d08be05a407483490606085c044812514c629d45278a3d129e241c3af84e50552296c2b88084824b0c5c2a48948811322d445b812510fa19a45268905011228ea0b7c5c90c0e1ba409182190b020c1421e845f00ca05a60b4858b02de21e42cb871b14b615cc4ea416f82de15cc470880514b105be4e9884b138905a60b489471492238452c8a5514b6152c272833282d305bc0b48a6f146202d44ea416f939a05bc514416982d20c5c14a88af09ca294c4e48c61144d08ae05f87250d2e17843928697017e1b7436b862913e60b142e08159047608ac1fd83050a4e177c1f48123000a03ea115c72513e61a5c16280bf0b82172431480b10c0e19f4374816d045610f422f8249043205a41418a57139e292c52f8a690ae6092a141c2830ad615bc4e5428385060cdc52d83ab149d0a0e4e68a2914aa05be05a8a6082d305a40b788da849308ac21e80bf0b8205b439289f30d2e0b1436b81590b9218a405886070cfa1ba438580d900ca288c141856d068209243b082a30d4e250c51b831f14710a8e1dc8a648507295c5358a4b14be29a4533835f0ae2092e2728294845702fc2e0816d04561c9431486d7047627cc34b82c502b21b742e480b10c0e19f437483050ac215ec385806501b2288c1a082b3015a092c52b89cf145602d4533424b84921ce44a886a71285092653a86a7147908ae39289f30d2e0b1405885df049237aa0b6c0bf0e4a18a40918e5702d905665458afb068a0a8a06cc347003d02fe392862913e61a5c05f82cb10520564115840913e61c9434b82c501620364124c34b03ed08ae4f987250d2e02fc41482cb0456092412580f684571c9431480b113e61a5c05f8829058a056437285a30b561c3c20482230a6a3c141a881f681b327cc05883230e4a1a5c16281f516e601941418abf01b2026c17d415993e61c9434b82c5016218a405f88290dca16ac2d1870b0bbe08ac0ac42f192e61a9c4cc422b8e4a1c2c4f980b10d2e0b140f782e682b310241598abf0a6902fe392862913e602c41918697058a1b6419c831506061d3438585df05e2153c05f8ba30a6902fe4f987250d2e0b1405886290db20c5478a832306061d3438580650bbe153c576834913ee1ad419786a10c0e19f437485610aee0d0414b822b0632137405f816b0a8a0d9c0ac8a2116da1d9422180fe82b31d7c3a188c70f722154221815914390d9e5698b4d08821d0a18cc4dd062e22bc7668a530e8605643b0893f143e0d9c503422b86460b14181832f0cfa08ac18b88af1d9a294c3a18159142508ae5578a1116c22d7c5a241958456065210dc3170e7222dc4af88d313261df410d86d2852f0c8c1628303065e0f7c15384410e8626bc5568b5716aa0c6414b87f102d61b9a220c8c30fe20a5a1efcadd13ce2a3c5af8ad086830d041dc87431182231c2cb87b9062e28f44ea833b14b50ee65358a7514ba29c44a884dd0ec20d9e2218a0a868329944e68a2916be295219cc3fb080a0c14293874b0bbd0cde26e8294863f139450543178a861c6a14ac7610a860a5218ac1ef01610bee387870b0af614d42d585ad0a9e1b94314874905ef08dc33c42b3864607d40fb82eb05050a5640085970e3509fe0b784df089d08ee2d0854f11ed08ce1538339052908661aa801e832b0a9c0ca418b8e4a08dc17383030e1e1c2c3a887530e9a147c0c585b30ce21b920c5ca050cf105b6392870b0bbe153c2be812f0a6904c62a78577060904a62ef8deb0ea6207a058c7250c561a5c2ed844b0252177c2a789f30e4a1c2c315845d0d2e0b1405886e5060a1ae435b857d0262092c07d4131889604a42ef854f01621c94315845d060a1a5c4f982c50dca279411983730a521c2c18d86c4817f269c4e1893d12ca25f419e85748163112c09485df13e61c94385831b0c56117434b82c50a0213d40588005049604c413f82fa81631c942d1844b0252177c2a7870b016211a405f82f7114902fe3928697089604a42ef89f30e160c6c05882c516e6168c2a7831b08d218ac22e82c5017e0a0c0c5823b05ce0f7c29a40bf8b46153c05f88a48253112c392862b08ba1a5c4f981290a9e15ec18286dd0db213aa094c44b0e4a18ac22e82c51bd60c6c1a583030ce619bc09486b111ed04a62d18b64817f14a409483050a020362058c7250c561a5c2ed80b10e1e1c2c35884ea81631c9434b862b0bb602c4260844b08ba27cc0b682b30a020b2c05f86b10d72177c2a78218856702c40b682b306920d1426080f8856727cc139831b0e4a1a5c31585db058a0c0c337823305661cc42ef42b3904a1b120b6c9f30e4a1a5c31580b10982112c22e875b0a9e05b4124824b056613041dc42b38a02086607d857d060905b622589f30e4a1a5c315875b0636176c05884c1058a0a0c0b68501043209fe33783030d6a0d2407c423d8ec2282a10cc45d0cf208ec073416d8896153c4f9831b0e4a1a5c31585db08ba0b1418286e506ce14a42e782188163112c392862b08ba1a5c4f982c50eb6153c0588aed0b7a0c142be85db0dca2794119823d02d9086662782fa82db020467440b188961c94315845d0d2e27cc36e80b106f60c6c33c86450e1502c64f987250d2e18ac13f875b0e4a1a5c36c84f509fe140436e84db0896153c315845d13e6) (ReplayFast.packedGroup 6 0xfa646f855b0aa22b1a1efc4a108250ee6387805d0e110eae57c805d159d0e6e1d488a1074d0dd61dd830486cf0d7c2508b7b13de0e920c5c01503150d7e1ff83f886af15dc2bf83e086ab010c587435188160eec74b434983c621a21a0c41109421464541433f892a218a19ec3050b7a24b219dcba309ae121447284828637094c18d824e8437148410d4339880a0fec1824329811e0ca219bc04308022bdc6fd83a91db62c7c25e43339202150436b432f87321f14405825518ea22f4574432184e6094218fc6210ff90c76394869886330e9c4c083a4840f010c1c186ad0866153c2da808302c214da101c0a31585007e1018207003e27dc0d94315862a03ca18bc48f12dd0c5660580f685f7121422842f189f6088a164c28f0fb203ba162c10506e903f607e8716856b0b840208b8906050ace02486c281af06441414073820a2da4019823900e606941b882c112ae035a154c00b16510a8e2fa87a107e6122214bc0ab12c20c9c484429589921dd2141c12f0785087624683ae82170b0c50d810a811b02342e2821c84970474215824a836310241c1406780ce01a40e489d0807300e40d842658d921aaa081c1030606099414c824e84ff37cc1f38405060908c61188d5704d7000c00280af03e6100c08e89f10497001474081f3023a09262f684f9047710c418242339d02100c23c81ac846301e40528d5a80ef01dc5ac422b88060e0a114c42f0609036e49b80ba80cb019406d421b8a2e0c1210cc6990d3a13ec20f4217845a08c42ae4211806e071c0f288c483df0c1425d840b03bb19b431441a785ae1c54326411f8002047a045c4dd011506563ed802681670aa4059418b807a0e6a069cac501a505b616481a681ab17fc06a416b814216ea0b4c2b510d10596248887482b3028c45141478bfe16ba0a2c09b128104c604f85a6825f027c55e40cf814e033a094c0a1131d049600d86808247003449d4103813a09aa07fc3210e0903ee2a886b281d316241ab40d9808228fa04bcb93082a07d407385eb0c5900a62318029012d034627a8304818b180c6db40bf842208c45c88212817b2284230862c816b08e4181408180fa10d404040b1891e21ba044c5650111022e29d84ca8113109c29e882c810b16f42414081885a0c12013c7250d2e02c401382370102176c323408193e602c401382370e4a1a5c1628323060602f435a83490696177c0c58089010211942ed89e50dca20a42d585a3010a0aca044c0b10e4a1a5c01382370bce20742e28c08810327cc3928697017e022439289f301620c8c34b82c5004e08dc181808b017e02f41a585df031619e405a85ad0b4a3c5435b8080817f1c9434b85db004d02f6392870b0e9a1d442ed80b58cf216cc372408b86aa0d1c38540898b8a20a416580f88103021404080f8810b2afc2ea8534804f1c9434b80bf0c521b74013816f082d020651a80310002000c03f80fb0afa0d240978164804f27cc3928697058a02c401380ad056501762c088f4804f02fc2e087250dae0204013804d8bbe160447b402781021c9434b89f3058a02c41918629017e1b7436b81250112036402e85c102b217842f180850b92181c33e86e9026215dc3838065087a136423481fd004e022c10c80b50a8a013407480bd092e211442080c510fa048c4788b3b156d02f627484e5122102d65928b5315b60654476404d82d619f42a280b5045205a444080bd092e1394550804d11cd02d650e8b2b156e2db419f84e50ebe03fa045c6070a96051445788b5116e294c3f7883f10fa022c09180b5092e16342728a9d18c2280205acb41141a0cec56c408b8c0e03a41a48303042e0774334831d047e022c555823315b1022e24b84e909ca243a013c67d016a03a41a48303042e009c4d289bf1382265c46b89ad11fa15c4272854301a1009e3348877110221e476680270b2e022c18b81030431022e04588d08207270c4be833d0ae218d43a240b58cfa040c05a821911b226fc0268964816b1c6c18b858b135a267c4ae80b51265040e45788b714a621f40818123845219a2081c9a512f60cec49c40818e4a1a5c4f982c5016218a405f86d7024a036402e85c102b21724303867d0dd2040c091843d0b4a0fec47b870700ca02040a38975062e22dc43e812905ce085c33489c112f61a9c4d841478e4a18a405f86d7024a02c402e85c102460fec2d288f70206181c33e8147021a04a629a80a51dc5020639286290d2e02fc36e86d7024a0224058805d0b8205b40408cf282471c9434b89f3058a02c431480bf0dba1b5c092808901b2017408185c102b217842f180850c0e19f437483050ac2048c094857b00ca07dc0f7832f04560a5c18c821a84571ce43b08975062e150c10d88b70b2e0bc443e86cf04fe235a094c7250c521a5c05f86dd0dae04944f982c501620c140f7812882471704091857d0bbd040e4f987250d2e0b1405880d9017e1b5c2e081590bc218a436e81250112178c042860702060862026c639009908665908ad311d606545a54103817e1c9434b85e102062cac1d58b5c82071c9434b80bf0bc2181c08188e7075623ba081c103155e0eac55041038c72040a0b7c70f0af61c2a0b4c4430cd104962e0823a8113114c57687670bbd02163928697017e1b7436b85c90c5227cc0588323058a181c33e86e90456))) (q (q (ReplayFast.packedGroup 6 0x341b645af8b5e095c2dd4429801a23a21a3c1991d31020e0fd841b01050a2e024891d160e0d1c214828a89a300342684499893232122eec9bd1a0d176e12b82ae8bb31fa43e445cf84ae34322ddc25b1ac516be68082591a2d132e3c4825509950f4e30185ff1b0d06ee3f387d505ae06ec12281c907a516a6009808686cf126c1b343e789360f9a044c43f0111024e05180928a9f153c5ca432f8c060cba035c01500d5045620081148adf097430f421786f6085a08fc005023d079e02081e6885702942b74297852e10aa2a6c09b0e3911762a6845c80cb01943c043ff880218ba1b5c3ff06d5169e04c8b088b4317fc47d4599813a2c12190c09d06410a36248873e838b17fc2fd8dda819f033c0e2834d0519165e6ab838b1abd146e054851b094516360058ae080d30ea442780688b17027c3ce44439c1e32e20eec72503b9059e0b3844281071f5c04145898a1e0a4a15bc1c9056d15fe7078cba8af70be42dc4333807e3a52108c4850922009c6f741a1891a1f12016c33300820414047802d104e0684108433383ca0104047855d03b608440838332842307945bc82108ac701040bb453d8a06018a26fc1050289111e00880c086d33a6c7358399072e11bc23885630a7a137c22383688aeb011417c87010c3208922b9c2f919a21c022b8c41514da07a4324862c86fb108c1be456f801e0d441a0878909360cf215ec2bd08fd15b610288670605116e38585510e6d040e1478aee81270024082845b0126040a2b5c48f091a348a06dc25701b50f6e1ed8b7b099e135419c40618ef6018444e40af802a02ba2b3c0a11d290ac621982b10705079e0f38303118a2e221a1cb7d0cde0d0a2b2c0a50b291586338843a871b02745614143891e184c0a14337813e27a2124c0111e71075e3e181d683e7010c5798336815f02bc08ec1f3002a100c08e838d0e3d02be01e81f31d0204740578248811b023432c454f8a562dec11486511091150e05289e88a77010410581c289d7143414944e58a7635020c9cd350a8613942a484eb0a96349c69881930bea180c6978d3d0b8a350469d87cd04ae25e441c8b151c4212140138d3e832701e46998003000a1ba442d8e4f1c8e38cc69e85c51a822f4c43781930f9a121469f825719ee009c0c28d2f03a234ea2a5c4e91a6d152627280050a8634d469388bf1d0e1fa42a48d3119ee1f322a4c8bf1d0e108c6988c990f9a249469782570f9606141f586148a8b12dc01344eb89d634e22a1c23f040213922a0c3b5171914ee2e28d3c8a73005420a87188a6f12ac013433d814a0cf2130c01504c113e628184850eb913ae69a85c30b8213e46a08d3d1a6e17ec275886f1a6612143338c988a0300544e344ff8082384200fc041033e007c57444f989f200ec64c80a50de513e669a84f90b8234f469784230f960fac0708c9889f334d42e085c309d234cc69e84eb9a820f2469b44e9814a13966658e0f193111ae20a8636872317ec1c843b18a1a17fc2df8e2d1cd60ec444543cd876e13141e68b8c8723108c1c883af08d638b219ac195059a0cd226ecb330fd5136e1f984230f9506de2ff81b70bb90a4e733848505250f5e30987b682ef0f5c0bb44d9884625aa0e6c42303990fa6435897f07d612146b843c1881a0e92019c3c100650f1e7318ad4866b009c2428e0310c231d41f5885703750cce0d0802c861b179433d42a387e617d4199848505461f14389825518f50a4e71883a8852302643bf419384b213243648a410f6e393c33086891c8a21bc3ec8e871cc60a44149830d090a2a6c0c98473066a159c58543a3814a0fa211cc5ff110901ce04e8e1116121dbc03984f313b901ce11c807281ab0354517844480e72c243b7858300e50556055801909522d6c11184cf09aa14e42d68b2d0aa60e8c62683c6821f129c0878155074215dc48544cd8846051a1f4c4a70fe62c9c1f48af48997121455c44bd8bfe12f2154c485055112f62648884892f00ec74e43939c4a0e4c430432f83a20fcc19743d785ea1b44128432f8b320cbc1eb84850a06248a1f7c485004d07fe07981ff01ed0c667318b14857704143b78b0913ae277463285b30f0d060e3db885b144a3a1c41a84850bb2060a15ac48d10dd01961408abb122600ac032426f84de0fba084c00f004a026425b83a900a23132019c00f151a00cc084831880cb12dc0328e68803f007c0e3419f82920ba415a40938126067c016423996d22a3411c82bb034912262be832c850b0294254828488f302943c4426196d6098223ac60f10e22ba213ac27518291196264866088c714642514375877e0dd2230cd7f1a7618ec6ea445d88ea1c82068c57701a1115e20a8bb4869f0d3c07a444f83ea2a520b4c1e302d110ae397866b0942248a214c37b0425104e2668521090108a61f0842904510cae22b84610b5104862538aa502420e82157c2d90489045672e8dfb022a18b2035c03d09420abc254832b08262dd4035432b893612843478156855f14b40ab8b31055d08ee215823a822b0cac08a444380f6161c21b444189f213cc11144358b42168c25e41a784b6069a1b5c51706d50f9e250821b060a0f9c1ab8005090510b61f283e70852086a205c69b08161a5a213c00f1df5107e05582b88827126c10d440b864e1cd2202c869183a233a1fcc0131e71) (ReplayFast.packedGroup 6 0xa76301845a84d318b4051817f114e0d1a129c6930b8d0946316801b114e0d1c175875109da0944129870b1db60d341348535086a15e41d4831f0cb109a676d8351066614a421c83750cb218841d242638c5a229c104834683ff0bd40ef844f0ca6254c0e0826303b207fa0efc26903be382a0ffc1ff06050826175829e8313087c29a85a50af222520bfc2eb0539048e1388189001a048c316818f03be061c18184fb05d229ec372413d83c60034091862d02fe063c1348bdd068e04f4174820912e11ad61798c2a853b028c14e825289f716ac27d87351a9119e60518ae48c5b098c60a45778c06006c275429f853e094a2b5c00d1df10d1e18181f1068d0496175870e812f004c04b81248097004c0ce804b02fd0f7e70e86b487830f7c29185bd06ea0f022a9c30303d60d1a1afc3a9074e0efc1af43c78a220f1a299c2e70ad5145673581bb8c0206ea208c41109660ea2244c74f03dd0fd600d898a85db125422841c78002000c2ca415d8a560dda096c799004a0ddc26b815d025a0cb20aec3771746135c24483f4826701141028132827b19e45e685ad0a2a307a099c1c70e42070a064c04502ba0bb409e81330aa60324299857701f112c603c83f888b7393c3db8e330eee22421d5c60111fd09ee57c8581075509d613d827508b60814177875112e2113a0ffc751089d050604c810503fe050222dc27b024609d4181416d8f020a0439280270d3212c44f5816c889f116c3884125882a07d40738c1d0c5a04940d54097889e025a206c037081a1fb2032c4b700ca2622227c415089d0bde17b8c0906f61cca395c77b1a691c0e02d8d348afb15f438147299c4e39ac3fc8963184900ce0ce80328e4f23a469a472183b20bb41814173958a05ca016c58d0059101600d84048d8b064c362405f8142017a2a6c0110a990b1604c82c483ab09740ea433b814a0cea016c01100591c0e2bb832c8aaf0f2c281850f03260be4381870087cf096c157432b8242155c20080010752203c19583e6819b095416680cc8e3f0b6c08d42f79cba0cac17b417386a205ca38ecaa70edd1b9e2ff87fa8ceb01e42704173882a05ca31fc0450acd05ce01d81e90cea18b209cc351001e05cc57b840105ee1b9c31f872b02710c5e12b83168e371214351c1c912dd079650a86a3080e14c40f282f9137115863168a950ac11a9604f86a48e330294575471783920b346404151809211da014c02902a1091e05284e082070b642888c6d0206091a382c0990491137e12a84de8de300544c546e786a21c9417b46dd84b621fa17ec2fd0099050e0248142855b393c16a82ac8daf029458e427984f22562146c50305191b562fb82408da7072450b456b804e1c940b7890287ff07447474211890a009c2b582111a410bde1ff82f71cb91b4620a87b08d9f217c3fc46cd83a221ea362c5491aa11ae67138e6b0da91ade0478e428933126477b424183a2090235ac84f12451a5e06a8d6686ef02941bb424b84962c7231cc4910ec515a6007898a80ab010470880ab05e615a40ad8cfb02660c94462805487030dc41c0401f8566148428b823b0c72007a098c131014a1a5c194894d19211ace289806287fb0ff41aa46b1814a2b92355c0a5129908ce11989e88d4f01140548ab48d4b012473a455782421a9a23dc049024237ec16e840108f6145c11d849b077a0e82118c0151dd504c611881310aad0e061c08299049d02fe32781e9081229b405f806c846308c46b0405f809238441798d6b02b6017c09942318d4a08c46ad86ab018e3562355c0a10a9108c611886a59aae335c19480410d491a9e5d082dd08770454195843a8d4b3a5464d43298aae02942ab81310652355a098c0791ab503ae2cc8a2d01d604c200ec01d00f5166e24e859a8aaf1a5c66b404d8906120402683b90aae12fa0dbc73b0a2606da34bce0f19350186296806116251a3e2648e4f0b7e398c40a83cd08e5040e081811a849f2df412743298d2e0294194868f1c1e337a34bc3291ae602bc6b78d690c061a5c00185890ed51a5e1948d73015e35bc6b486030d1e1a5c696850f001e0a4a34bc33319bd1a3e1948ca08bb3140c269437789ae120a194c32914fe028c6aa41b785b606da194cd5306520ddc2748c9b047e1a3c2ec8d008d1f029474a8b6b050917660528e9516d617646b143778652326c2138cd68653356c6a98c9b0652003c05783770a921dec66b4377884617f41bb4329815e3562034c00f0ef610545018037011e0ca40344689802a1dea1b3c401177e2e541f380010b4a0d9a340c4a71d01186e37887150c3519ce02385668bb31764366466b9596226a334c003000a07cc4fa4237846e29f2330c4851d0104862008b6b06d60482323c49b010918e624e82670dbe1a6a07dc0fb036910b619c842c8c6b1004007835107ce0ea223dc049022a0cac33a4073801601ca07dc4090c9e07a407d862e8543127c209412182422e820acc0a7026e0a840ad815904e611ea035c40300d63a0211dc04304760ce41f241018202046a30fc49104b62ae230ec2550691186637d8d2a8bdb17ec2fa8dce8bd7074439340c58c020312120ce030f6e31d474382410f8d0cfe12e833e87c7216c1f18e4e8bcf383c65a45e59b5e17ec6e745e3838a36c42fc8db68bc336a42fc8da28b7726dc2f9892886db)) (q (ReplayFast.packedGroup 6 0x22e03b802d019217b40458da301d236f42df86b91a7a01142b38cb081d311a45d184a9017d022e6e785ed005a0fcc0458dbd0fba371c3fd8d3d044a072415189ed0342375a045cdcf07e617b419d4077805a032403b84230bf60f2c0bc80e90b7e389c42e81b30a9101de03b86a10b8605e421185fb079629042df8e091c4e06cc2a4837d07b225fc6ce8c17183636e41f683b708a2022c1d941b3814214f41a640c9819207140d98da319de01041eb84771a2906ce6ed81c5005a08846de8cef00820f5c68a84450ff606cc2428b191a7908862e18ba305f6371a064c02d038a03243db87e91d0e16fc71383cb02f20df42a4804519ee136468d804507c6137c65b40c9838a0324074c0e9132200641488ce88193108c0648da91b86170c5d1837709f23732064c07702f20f2c2df8e27070e1524022820d07c6137c65540778a7a0dda016c02d00ee364c06482211b1200641488ce28443362c6cb84ef07923632064c02d1b2601dc6c584231b2e17ec68480c91b1208846c68bfd19c608047114221814a32942d88ce2819302c46c680a5129a3292016c077019200b4673804101bf0094654402d80ee00b441180c91b5e36d42f18d0d01be36ac1108b151c4212140138db2844320e4309814d8082339a0a0c42b1951037e06480770d5632a2064c077005a178c2f685fb01be345401685fb0132032206fcdd901be36f40a0814d1b45037e67780410c2620e458a8e2101bd05362158cb0828303746de848f19de2c54020861681bf0fbc6eb402d805a037c6d381411a3200641488cf2828300b412b87b71d0e1fa40c28245056e33ca06fcdd900ee050468c8db502f232d467980df090a13bc6e087fb029a15220a0c257187630fc3db87bb1d0e1fa465a87bd030a09146798009011e088415381c906120cc45ac87bf0fbd00b603b802d055200640a0829119dd050600c8141064b0a4467341418846006414885bf102a050467889911226150467441418f6e1fa47438259150a06141f1828f039201140a08c9285530aa416ecd1504ae06ce3db8e87030a07243f48245059a06cc67742a982f203a44ce8503016a13242df88151c4e108c266837d156615241da83e9192615ec65b40e981d20836687825707c6052e0208ce881d302940bc803b0de200be2d783e2805b01dc016802f1b4634540588dbd01bb0294064c94d196100be2df8e27005e02fe01d83e304ae214c4a68c96816b1edc7438d0d04ae06140e487b70fd2091416681b319cd00be0bc899d0a0600bc1e484cd06fa33946d4857b0a9100be68680b11b3500b603b802d005e13bc6de402f816a026405f803b07c6095401784ef013236ec65582a90a8d02fe653835919c902d62df8a41041a389c0f48a6d03f600bc21186410cb6266c3d7402f89de36aa016c5bf102a01dc0178db11b46267425e83cd19de376c658802d1b8d00be03b84690f6e1fa4437899d017e1214281800b0132041416280dd04aa0c943dd8245051e0b342d3876f01d227742c185ab09e61c44466802f124e032416080b4817f32a41e48ca680ef052c03b8d97017e054416e83471b190b760bc8d091b26365c02482330d020b746cc8d95051210746c8873b04ba1c543aa8ac8868f132443784850b7e39ac2398ce3194a140c007835f08621f9205fc14b1b1202fc6848d9700ee02c46c682d1848e329205fc14b009202fa0a5c07705a2052c02483d7125639d468c414b82a2052c1a389ba8297054402485bf07ae20540a5800f192d052e4ce886f0a0612143f28783083615040a5434b804a32d2168c07700920d2c1f18257192e0b441238d0e85a301241f182571a16325c16880791c1d0d2e1a58049140606f41b3c24719250d2e02481b500f2092216ec04917420b741b3812108f610ea1a3c17904ae16bc3408d0e85a301241eb8cc680ef01dc6c98a910be228546c840bf804a329203bc07700da16ec2a1828a80db29b456f84090c9e17542a8806d017e023c22c428b9b7a17c46dd41bd804a32aa03bc077037a0c340a182d0837b285454981bc80ef01dc14582d1860209ac118428b80f2138411d4077802228540f48a6d081217541688077051506f62f0814303790c363b48d148603368c2f88da084ff34f42f88d3a847732bc2f88cb0837b34542fc8d1a836b0094653414f836a29b41708204829b05341624067811e002401b851305b6019a06fc7b71d0e218451283eb076a0c32068c011162e034406f413f891a010c3b640d1829e0c02033c067027e04644d587a70392208436740cb8d5a0e0c0d8859f0a42145c1e2849d08fe03442054091808608ec28b827e8107144c16d80cb010606f2040ce0f006e146c0ad82bd09aa133c182809101010a1e12a828683d7004c0cd81eb11c6154a13bc5df069637aa0f8c00d033607c20fac2d9078d06ae392802718de039c0fa81ab068e18bc2aa827d04ee066425d85530b461d442ef870b05ce14d21a3c725004e07d4207862b093a19142de85de83571c9463780e703ea18ac13b866f0355059e047803702ce384a0f8c1f111c60d1a1a6c2f90b7215d20cdc19b16010c9e12d81c9160e0b3471c860d0c990a1e24286ec8383006c0f18349080a30740e08287064e300c324862a80530d3400980e703ea10540148b92869b07d42358096863f029405b429f85ae) (q (ReplayFast.packedGroup 6 0x4146bb85c51b4e044c6cd8ce5008606d2089c4c90c0616fc7358ca719ca04ec0058ae11a6504160da804119c903662e080d9020a01e40898afd195a002c3bf8cea822701e42e28cb500161dfc679410580f233c41ac8cb281b301e406c8d8319e232cc0058ae51df236cc4018d3e81b301e42e285c1091a03646e58d7d10de180c073cdad195a002c5728cea81b3171457e8d8515fa0edc24685c5144a180c6da813f19e503262e285c1115a03646d28da71a1636746cf80c91c42355c417825d07ed036606c8dc11b72343c6df86c9076e1e145128809101a21344288b3d0ba627f434381910c1209746dd80e71ab5036606c86a900f204146568e0f19d5041603c8785101a398c58a80e98bce33ca06ccd171a2234643e88319101903264568da51b4e342c6ce8d9f0d9238842648831105e21ac3ec883701de2a6c4fe86dd0d0e329c14782551b121bac0068c15049a36a40c7818d018f0bac3f140bf84ba2ddc710407f80920e0c21986ad041614ec383865900fe18944ca40bb805a04c203bc02d00ee328c03b8caf005a01dc05d8015159a1ecc64c40bb994602ec65787a30f66325c2238c98817732c46578cab194e08ec37b81d109c63a1c65981850302170c656407b8f661e8c67f407780f6016c004802d02f202fc0718037011e02ec03b8166817f280c02d81790f32032408480bf01b215246bd87b31b7501ee016817900f6031c071ccc719da1e8c67040c782f200b403d8799020a032467480c701b30e7c2df8e2719de339c1be8cca819302640828009025a030426b83770a460d3a063c54d090a172c672407d813e104c15084a500fa0c1205fcdcf1a7a36043cd8dd680fb086c269407b806e023c05d80c700fa247c03d8e1302c21cf421b8453176901f60478037001201dc05f807d02b6190c31b867b16221cf420c40c7811e00dc08286b7035201f403d8e1308aa058421b407d845e01f205fc22d00fb023c01b820f06de0d4c0fc807d0c6e1cf438640bb811e00dc0048ae50176016c03b807b01c61adc06385c3017d031e1bd82350ab902fe0d283790e8102ee01b802480ef085c107836f0e8100b60178ca5005a00bc6c980771b1602ec6c6863f018e34c205dc00f014a1dfc671402d805e32940178d8900ee362c6c9802d0176170c6c784dd07d6175c67140bb805a00bc6c980771b1636441f984dd0b86363a03bc02f194a01dc02480c880ef00bc6c480771b1a02d603c84e1194901de168802f805e01dc6d8806d00ee00bc6d880491b9e02fc05a82331b7a036468a825703ae1e540c58dd703ca12443328d3d064e02ec0898e4c81b300bc05f80771b62054405acda3016a34542a181431b7902fe2dd802f05ba01dc0178db1016b01240128cb0805f01dc0168179005e02d430380bf01b2170c6d681831a1a05046d585391b660a240a6849104ae1ba430981d71072223c3ca8873089a1a3405d8503098e130c389823d0e1210f4210865f0372312456040d9805a170c6cd81791b5a0edc06c8dab01d234341088317072e0724408880d044a1e5c3f48e6301b6064a074c3b701d236cc12c848d18b217442608ca90fc21c72074c3b7004e12141cb880d1cc611c4673850304ee079c36d827881b336b41db8ce7008203a4686825701b236cc24a856f12de1f8431340d98e4a009c38d80d881d3162c65440bf80da02d60168077017e36bc2f880b5029a071205ac5c31b3636bc2f88dad016a0edc1888ca919ce064408286b6817f00bc05f85f100921ba40d780e91b4208cc1458173061a184c0eb8839111e1e540c581e51ba209fc24881d51c92036a0b9c0ad0be201240d940e98092150c1458143036502fe01685c3017e01240a883d7192e03261358e94817f00bc02480bf0442032205fc7b700920cdc2ca80bf12f2095c685402f80ee00b401785e31b6e170c3db85bf0f561fa4735817301d236ac0e28005008a040c69a41c587ae34340c1c019064903a63db87e901d20abc69a804507c505ce6d68d9b076e11442428ce700820f8c12a825704b234346d981830d3632a40c886d9078500be036802e81bb009465b408b804a3262017c5bb00ee037401785bf1c9e39ac0b9808b0c7e32a2045cdab1b6e34d4493808b05b219aa0b9c20d00920f8c0e2804907c6095c12a81730ce6325a0e2c179038a277a106c04902f20f8c12c820d0b5e00641488cf0841b095c12a8e4f02e6083467f81f51a3505ce02487b1096e2e6c34e402f805e393c71981731a6a01141f180e984ae03a20b9cdb70bb603a64c88d0c805f05e402486810d4a00ba06ec5bb00ee03a406e81730546011411042a38f6e1fa41518db71b5e34d40458dad03020aba151c04904430f8c12b81a104b2095c0bc81b3030232cc0e2c0250b5d06ce65780251a2506860d08d108303095442d886d1482213432e83b708a206042e98485110506866568db900f21e720b9c1730d4e02a43028ca882e703740b980bf809205e41f180bf13be162c2d740bf8b7e205402480bf145a068426083b7098a1a2c1d941a18b1632b205fc469017d05ce6db8d351c9e32a471985db0076162c68640dd9b360124064c3d7036a342a045cdb71b5e1d646d94077819201dc04580dd1b4605cc65840dd81ba36f40748dc7076e06841c48d3c83431fd46eb8027090a198a074c5c30059) (ReplayFast.packedGroup 6 0x34a082c0e7012e037411f803b07960d2430c825519ea327c0ca8275038103ce07986031afa186467540f3803633ac30c8d7d05561dec69c40e7812e032406e85c50076006c31980e7003603cc0828d3b0226180c28e8d7e8227132409d8ced10663b14735850f024e2ff46bf841b0223068c3bf41058ef633b2079c01b0bea26742c4850d01e633d466581170c7e3382079c77b1a86045c28e8d2e812f032401d801b012e32bc2fa8589192603a63bd8c9881cf374c2fa858919e61dec2724097812e00ea06ec0dd0076032407380e904de3292074c5c10b8a32b465a8cb3192e1244710886f105e180c2fa8837194632bc30e89fc81cf006c65280df8146021a06ec5c101ba180c2fa80df01ce36446bf862d03be07fc102827112a5039e2e080dd01be180c07382691ae9039e2e080dd01be0f2c37d861919c600ec1378a4304a1037e2ff85f507a636640738dd481bb00ec06480dd01bd039e091813c81bf006c07484eb1b31037601d80c901be0374014851d01ce03a600d858900723842073cd91022e35d206fc01b04de16246988ae119c5037601d80c90c66006c2c4805b09c903260648d5b01ba14746bd40dd8192356c01d80dd00361dec67440dd9a6e006c06e8d8d05aa232414e8dab1b7607cc67440dd83a60362064c03b019203746bd8ce9140636ac3018d0f01be34dc15689831c45037e01f80a101cd03760a580c91b5600ec06e8dc314321fa467480df1306039e74a8caa81bf00ec11382cd08ee31f468740dd80760374674853b044e072416684771906343a06ecd8d130605da064c1051a1e04fc674803b0192363402180d9908632aa064c7a3195636ec6748089801e07ca01dc0d90b8a02246d3803b01920374002800319ca06d470880a11b1234cc16a80df133a1fec28186ad1b35037e30185f70c02366c6d08da90d5a009c4c285031ce103760448ce50112383c6534089807603642e0863300f2022430080dd099216fc05884bd10de2054735848b090e11cc281850b01be0edc2628b8d07d6106c21f89a307c220ac6078c130ffd037e0738d1081bb171430085c11b960edc78583eb19e60e0c6da850d0d81022606c803b01be03242e285c10112372c67584c90706010c1f587a50341022603c83b701d20784247824901d218cc5de8bb9198e022421980430bee0d7424280dc81d301e42e28cf3196a10cc02189e30f3a3462044c3b70992393c2df886b1cc6205474d848708e60ecc044839481bf00ec06c85c50b82037c0628db71bc21a3c6e640df81b217142e080df1b6a36b42648079022234344fd8ce681bf036406f850f0076180c2e285c101d2064c2df86fd102a26f468883cd1a3103a606c80df0a1e140c01d86030192170407480f305022aec3c081131a761f7469c4113846a1dc4163814481e703cc3ee86fd1a2503ce6e286111a2103a606485c50b8205b40d540df8076180c36080d8807700ec06c80df00f203a467084330086278c683879d194503a606c85c50b8201fc67984c919d6324c0248111004a331a06fc03b1aee014e03f8ce48077036406485c5007605040298da71aee366c26480cf1a66143c09d88331d8a3394105822700820b3417a811b1b52054c41e814680a7032406c803b0282170402980df01d235f40678d3881d3037c07484c9076e1f7407984bd1b0e033c6a140f38dd203cc23040e98b8a18cc6c280cf09c9037e2e285c101be044c1db80e8822704346be82f50b1e06546e240e9821a01e42c780e91b0a35fc26480f387a2009a074c56305ea065467640df80f21b9c6c3858f1baa0e040a7405381b201e4064803b028217146da8d79019e34d40298db7008a36bc1c08ce7033e089a029c0790ac6339a022c5f3052900ee06c85c50b82014c079803b1b6a36b469a8d790626123c686804501bd00ee06c85c500a603cc06485c10c6603a401d84c91b9613943ee80451ba6044c22285731bc1044e247834b1a3103a66c28d7d062612f42428d87004e1f746bf403b81e600ec247846f105e38545ff8112807703cc28e803b0b8a03a40a681930aae0e242398e631c9e17d40d940e980f212f4074414d9a36280c67a41138b8a170469c811305f2089c67540f39a6635dc6cd85c51b4e339410587011b522a7c0a340538b8a036406485c101e6369c6bb8d9b0992143c09d88331d8a3394653820b044e0104166811b02a6014a079c07901e635e44a68ca881e7143c0798113076e1fec2ff8de109920532089c1131b9503ce03c80f3076e32b44a68d7c81e7163c28780f31ba613243fd814d88e620c44178e091c2a2e341e7839481e7143c03c810d004e06543928485059a227c736815304aa1a6410c82cb01e505062e285c11b12363c6cb8d751b160edc26484bd1b320504698858f0276364441780271c2a1dca0a0c2f9044e338a089c4bd1b9903760d9802701ba346a06cc0d9022604fe6bd807f19d104b66dd85f31b8501fe105822700fe081a089cd9d01b217046dc8ce907060fac26285f7036236ea06ccd9d0b8236e40648dab19d203646bd853b0082089c1668cab004a343c08984971b19044e0e487dd1b76078c6418d5a81b317046dc8dab0c0633a46558009159a34dc03387dd1b860cd46dd40c9819203640568ce91956214c7074105815a32ac005885315ca33a206cc0c901b2))))) (q (q (q (ReplayFast.packedGroup 6 0x16f424040bf814a166a01dc03b017e180c0638ca9019200aa06ec64708fd03562e28db48193180c0528e0f19cd031e01d80c7005602fc2fb8601007603246ea81b10c0233d2064c747163a16545fd84f10a9e0f741ed8cec818f00ec062c0a5005502fe01d802b00e733842348ca311ba383a032c24b02390116234802a807700ec03280451b01019601d85fd00ca36f40398da300f2383c2fe8cee80e717f403285f71b9e180c6d886011bb6003c1a884010752038409c84b50a4e0d5c196858707c101962fe8cef0bfa180c6d886010dae376a022c5fb0bf217f46bc8ce11b0e1b5c2fe85fb1af233842f88d7f1af6022433a8d768077328c2fe8cb0805700ec0578045005633b40158ce70b8a00ec064802b19e617d42648e4f1926398c09d8039924a00e474a402b80ca011401d802b195236bc00780731a6a02fc3bf8d790f6617dc1208d8a817f251446a87b304ae35e404bc2270e2e14ea039c10d13b60cca015c045019200ec2e28633005601cc272803f0ace32d2039c8591ba500ae032802b008a032426480730c0617d42ff8d7f1baa155c020822705ea36442398617036501ce06484c9005616fc735813b007601cc00787cf032603546a14073899216fc735813b002a03a2032c02b008a032401d85c51aca357c66b84c900ca35642fa8e4f1cc604ec6938c9b13f20cca032c02b19ae01146af85c51aca032403f86ad1aa6140c2fb899c808b00ac01d806519ae29dc064802b0b8a01946b28cd70b82011401d8d5900e6340404b80270966031422b8c9a812f335c6ae8d6309223884437882f0c0620dc6a986dd044e0bd46aa40738056019406485c51aca13242e08d5d008a00ec00c85451ac61b2403980c7012e02fc24284b508da1d3c4178709106e2a5a04bcd5919ae143c04b40738a8a356428180bf00e6031e1a88c9a817f00646ac8cd707520fac71286030522354a039c5031aba35946b186c90032132466b8485096a12bc3e0846d0a5215e437088331cc6349c5a18ec51d22393c1e787f90222354a032c03b082a00ec064804500ca171406380bf01ba00ac05785c11b5a32a41a88db30d92132440c8485096a15f43418713112e1a1c6c58887059201ca06ec5c501cd02fe2e280650076037405f80e79b6a10041c18cf281bb34342008383198d02fe06480c700ca00ec2e080d308020e0c67580bf19e1034e6d68db3017f124405f40c780ca011401d8545004e12cc39284ad018a07bc24485df0a4e32a422b8ce680cb00ec064802b00ca0112062c545004e12cc39284ad03de122429485de812f1dec0c940658b8a15c40328603194601a46704065802a10541d48485079621bc2c48cf30d12064a022c03b015e032401d85c5008a003c65a84c9195208e465b4045819217140228065196a32dc2ff8c93052a03a2032c045019200ec2e2863300ca37842ff858919e613944ec833280cb0324022802b00761a5c26480d519ea1dec493829308e60f4c7358291008213fc68d81d71b31011601580c9007617146ac8db5195236dc26480450c7e34d4636883919ce0a443bf80411a1a184c4a240459b6e35e406282951a6a1dec673402b812e034c654809701a600ec01580c90b8a36d46db80451b5e36dc00d8ce70c3235e406282950e5501160228d3513b632a42b58ce680a332bc2f98cb6805700ec33f80e7012e00ec00d80c90b8a17046da84c900a200ac58a84731c4212142818db3074e0ea4013881d03360efc1dd8daf0ab6205c18280dd0e9e14740f58d8b0e2235e41b982e7119234d2015c0510192171404b8db5099200ec2e08dad01ce20e473187e900ca36cc0638d8b01de09541228243059a0a3c0158b6301e607640f68d791b5e17dc72740f384fa006c0cd83030ea21c2c3928daf1c9e17dc28e8d78805709f400d819b03320c0c10f87510e161a541d383a907360efc224802b02c603e2077c03b0b82171400d80e7012e03246da8dad099201440328db30336205c7318e530d361a6418e819909661c941818daf0ea2393c2fb8d79040a04cc1778188818f00ec2e085c50036039c04b80c91b6a36b4264805100ca36cc0cd88171cc6021c5218271199e00146d7831d0332393c2b685f71af10196417883710621f6424886dd01de27f46c5828f04aa18b47298869018e0932028c0c90b8a025c6da84c90b8236b4073803b003634340328db300a220c43ec80ef051e235415d40519a1a006c58a84850752235474a80510589039e04b80d31951037658a848504de25a46868e211b65034e33f803a813706ec2868728812f171401d80c9012e039c04d80d30c06361430c8cf281a7006c069877b19e5034e00d85891a81026e2e0803b0192037404b80e701e60f2c00d84c901a6026c082861902260aac08b89271a86145423941178036399458a84850752009c69f861f19fe1f3452882c48227006c2c48d2e820b039c06e803b0192006c665813b0c620aac41c83eb19c21fa40b486e90209026e2e080f30226019404d856b19e21194437828f090a159c3b7811f0b4d044e00d81130ef6331a089c01b14f2045c30f8b2f09920d4400d8cf1033607c41b98113090a2c5473581bb0a6633d2089c3a9004e0fac0be8cf481a700ec04b80e70036180c069811314f2045e3bd8ce0822734bc30c8cca81a700ec04b80e7021a) (ReplayFast.packedGroup 6 0x12c4672400b820e338c66b803d0016339454981130b8a01da089c1131925041e0518106807300a4015803b005233a42df8e2719ce33bc1be8038822700a401585c7007600a46748667090a170c089411d9c8e046e01d885a822721bc6794105807a002a080c48f01c503c601d85be801700ec0148ce900f21bf4003800b1925038e01d835a817b096c376409586061e7c127404b95320bc4371402986ce00a466580a90c0a324a014cce7012a338c01480eb198e012c672803b006233d42898bab19261e2c2df8e2d092e0fc43d48e9b075a33841cb82db1bfe124c080404b812a338c01480ab0ad2324a014c03119ea339c67880290a26012a056c03b092a38b41d68a248097018c2e08cee805300ec04a8ce3021a339c0258cf3006233d467585bf1c063a6c74f885b106e02b40148cc702aa33941db86cb01ae324a014c03b10b6391c3c583eb0f0a00a467240ad80760b34574886504aa0a3c59b86ef04c900a601d80ad0a26008c37f8ced0e2618bc01481c91dee335a04ac03b006233d416c80bd198e025471c8cf0812b339c0188cf5009633cc04a85c119d60b64289810d01c60e8c67240e380760edc7278acb144902f601d8ce7006233d416c8513017a33c42558196817b00ec16c85131c06008c7228e9f19da335c3c586ff002e0fac389829f183e338204acce719de167470f404b814a324c2e1804b19ca00ec675850708a1024e01d82ec80972534007898b19e233840498cd70f12121404a804b19d902564c88cc7001e00c467a81a719c611d412a86ec812733840188cf5001e262c678804b19da10940788ce28097003c31a83510b8a339c3c48cef0936128403185d9060900c60188cd7192602940258ce50856003c4c5809319e6097c67182850b8a00bc07140938062012c6728c930856003c052898b0126339c676804f129a3382049c0a50a5605743a38bfb06d6100c24d822904f5012e0528c9300961384673404b80760f2c0258ba306ee121428185c3020a1d74675408f8d3209543518342809700ec05285bf1d36389c1ce8ced009633c42318027093a0e4c242833d07d6114453e867119d5012e01d803119ae16fc74d80a51c4e0e746768c930c0a332c4a68ce1071e211c671817f011e07dc025848508a20e5c67583ad0b82024c17e404b80760f2c0528c93090211fc28185190a46133c7168305082e106c2ce8095017a19b423340318076324c00680a506ce339c0188ce5009612140fe84811996140c1c58ced04d2009c6718cf1092a23a466384ef19c100c601d836719ce0294649800d07ea1e24678849b09420cf41dd83a507d6117c0188191033a33ac0898cf30b6e1b2a089cc93001a02943c484a109360cf41dd83a507d610ac676836719ce139c1bb404b9926003405280070076324c51283b5076e012c675410789c2324a082c5c50b3903e666b82b102610376052833d099e0372064c3bd05ed02360df85850fca189404640518142278201dc0c900a203e401d85f31b6d00ee01d80511b5e03e601d80c90bfe17d46ea408f86e2028c14c8107062900ee01d811301f20db404780c9020a00ec08980f906da023c0288ce6822f13a40154113822600ec02080510bfe339a089c0c90076010467a41058bfe33d207cc0510192044c6544051819203e40288105048e04b2082c0c901f216ec2348105007503e601d830b00da023c07c400b8016331a082c07f0e450146064805081f327fc2ea840903d210bc2b040e78802126c1d040e1847e00ba047c0f90192178c01d8041041603e4070891f011e045a070c03b041603e408b803b044e0384064804104162fe417f815f068a169c01d811b020a03e408e85ff01ce356208ec03b0192046c08280e71acd046e07c80e1019236642ff8d8a820b03e4064898681f3038401d8041019203e41bf8a7281f303e40708105007503e62fc80e1007603240168d6681c300ec07080f902360ac4658411b8146383a08bc0c90076045c2ff85f514da331208bc0c90076330c2f98a6d1981044e2ff8cb681f3028c01d894d01f217fc65440f9819232dc051894d0075038601d80e10c6601b431980f8822337ec200828c81f303242dd40ef923a052458340e18c66178c064c03b0a3a00ec06480ef0fca038407c8aff0cae30e402c80ba81df0384064803b0e0e2bfc077820b040602ea07cc0e1019200ec17a8707017619443f240ef819200ec0708c4500922c1c57f822d042603bc3a4830f02210386064803b009203843ab80bb019200ec2a1802a81c3032401d80e1071a03e40828337005504160168d6081f300ec064838d01f218cc2f8802d1abd0386064803b0092041429581c7177e05d43f28df30e22101c0ed8361017610cc217830501c2127436f869b08fa0b0c16088cd1925041606480f900760414088826b1585044601d802b0175041608280bb00fe335c6748ce5198e050c671410580922b0c077828b00f20c0207cc03b142a0322079c02b005903a61588c9281c30b945bc40c98192147401d40c9807603a407080c90c1600b46ac40e18bf603240708d60812f096404b40e9807603a4355802a81df05d401540e9807603a417a8227192503a664d8ca50076324c65485f5195e00ac29d81c9044e0b347268cb3004e12ac64b80e784ae025a070c60b0059032641185e4818f)) (q (ReplayFast.packedGroup 6 0x26f4281852f025201140a88045015a343a02dc05b195504a64de82df0a5e009c28f84bb09fa1174094800a80bb009c3e9849d00b9058e16f805b194d05360a68db8821f04ac0228027090a057202ec7251bd6177c2c086bd00ba105c341410d8056171a00cc10d0f9a0ccc3bd8019192d039605280b7007102a60ce86810336058c37484a70152043c4508ae28153039413080a90ad23292072c19d07d61a040b184a7002a030427480130a2603920cec0150d0903962d080e51041066e05287f283330294596416382c62dac0528e95196d058e59a803081cb0b64072414181460e02092c3eb001618dc65540ef9b3a004c0788e27137a34dc3c58387024636f43fb800a81ab01240de40ab87d60512053c12b0089027e0788e9b0b9235dc3c28afd076e341c6bd816303220a0c651409d83b603ba02cc701041600b2022ccb3008a019c6df404580b201146eb4059814e36fc04e8cb30112029c6df805900f2002c021879d02ea345a02ccda5014e36fc04e800b19660164044c11f0025016600780a7013a043402c8d63013e360c021808908ee38446e8807b1b29029e0338cb2813b33c469f80a10139016605380131966003402c8dbf0d62002a02cccb3001a029c00980591b4a01e479c40a7996633c405380ab07d62632055c0a7084601646d280d5103638543f58ab11b91029e02c8da50d22374202cc0590036027c6c18155159a34fa033c0a50265016665980670c66365402c8dbf014e0a5c00d80ab0f12126c453862d078204942a940a78156098c12940599b2a32cc02c80a71a7d0166659862d00ce066400984230282377402c817f05c6154a0ccc01b0cf2002a033c19b1b7e002c033801303321ac2033c199033636fc0058ddf013e360c6598efb00ce34fa0cdc00b0336369403c80b68337027c6c1819b002615dc6ef419b8016377c0cd8043013e360c00d8e110bd2365469f86610755066e6d2807915ca06660068cb2807700ec1f140b1807602c20cbc03b03e9064e01d82ac831f00ec700418d80761ae20c4c03b0569060e01d861a830300ec2c4417d807614120bac03b0df905ce01d8a2482db00ec55c416980760a520b1c03b0d95058601d865482bf00ec54041278076049a072c03b01c9057601d83ae82ab00ec474415180763a220a7c03b1c31053601d84c4829700ec5b74145807621820a0c03b17f904e601d87ba826f00ec72241218076399a08ac03b1c59042601d886a81fb00ec58d40e78076393a06bc03b1c05035601d83d481a700ec37f40c9807618f204fccf1013e36fc5868cb2813f14746b1809f008a00b204fc0a3013d02e603f800a813f002c04ece0f1965021e00480490d6a24745838b91042e0b844598212806700ec1eb402186560484200836b00860d543258115060a032407340138026051c6cd4013802604f46d54013828e366c01080131b6500860a38d9b0066362c0108d59013e32a2010c1471b36006c04380331b16008446a8eeb1af1021e01d80331b16216c41b87b70fd2096c5b784910d1a09142818713059a1bd43878db6806702746ac8033010d027604e8d0d017205046d640b980760274686823f0b9203546d980d3092209746da87b710d61e5c26080b9128a03f206ac1470026366a019c03301aa366a019c013027a00ca06ac0d71b560c7c0054033806632a2009cca90076003c00980d51ab205146c5800b1a560ccc3938d788027001406a8d59126205140098d8a81ab035404fc05b013d029e053814c81ab251409c409f807634d411f813d1b5604246d9812d1af200b404f8d0d092221bc06a412d80761aba084c1371af2042469a823f001e04b435d8daf0016104422b4137847e03ca04fc0e1028e366c015809f026d008601d867d1c9e1edc4288e870296008412c8e451b362dc41668db707fe36bc28084850f6a399a0a5c03b1ab2052c69a84291951004e01d80131c0631d47278e330ef21c0a0a6c3330015052e654803b021a08744ed8d9b0666339a0a3c14301ae36aa0a1c0a50271008609c8143007636cc68680211b66343424a8147073200ec0e483eb067e14fc389862f1b5d051e01d8806827700ec3db412b8076087206bc0790271027604e8138810f00ec6d680a301ae006c09d80871c2236ac6d98e4f1cc6052c6da8b0300b234340a3844d1a6a130409585cc829700ec6d584651c420a3c37c8d0c81af028c06b8db3010e003465440d78076366c6d6814b1b56097c6da85bf076e32a474d8be70d96035c686414b9b3636b424681498076114209dc03b0146006c0438db304be04ea0a3cdb300761edc3f4801b0a3a35e43e48d8b168e002a0a0c147090a123c0a08d9a828f00ec4378676828b003c11f8945010d050e04f80791b5502f624a80bc8283199c654413f803611d41438788827b2cd400541379952003c77540cd826e033402c413b88ea132c6da4139995204ce707800a8247048c6d5412d8b9e362a091c3f31b75047e01d87fa822700ec437400b805200ec674800b19ce00e4672811319e212344378cf30b8a0e4467741138076044c67a8107004e12140148ce900720ebc6724113805233a400583b119cd041e676803b007233940058ce707e625fc1d68f0a8073002c01c8c92801700ec00581130002011c0248ccb19c223a40838ce28227002c0148ce9060e) (ReplayFast.packedGroup 6 0x147402940198032066c02a4053805a00240294069823e032202ac0cf005a002400980c90016059c373803280a702240644041801600ee0618caa805b01a402a8caa8033015402280190a3a356c01d8d8d00a600b201dc0550032010400080d900aa002401d80410002049c4938033002600646ce80ef018a22ac0a7403b819e006402a8d8d0076015400c851d005a356a020c0070082002a01dc01900aa14746ad803b0089014e04b8ce88033014c00c851d0012004c08f8d2680a70064022812b00f2014c6ab40798256014c66b87cf1935016604e8d10803305e4004801300321ba402c811f00f1016600c863b00b2002a070c63b00b103564de8d0a8193152408b8d3c803300cc022800b00820024009850d02a2032404b82270a7607240b280d505e600646c440d5822e036c0b481550b8a32d2064c04102f2002400980c1005a033c06d8155023e3262062c0550012048c0f481248177006c0034055801602ec02980bb0186329c02a8991192d015605d80c3194e02a40228c9b00aa14ec0e480bd823a3bda05dc0550b82002c02a853b0012004c06181e9195a1f74657409d937a34e204cc3f3012b030c657408781da1304573806280ab0024009806f010e015427486b30066059c005405580aa002a043c049017501c639d80c880df002c02fc0c31961014e0058041018a001c00d8ca6809302dc005403b812e002a004c0a50011007e02280e71c66214400f8d131a760f9c6c8401f803e33fc68487591a01007e00f80bd190a355200fcd3307ce3622004c51d009200242b28033003e03e4074800b07fa00b4159841f0a06086c16680ff05d2008c022849d1cae13d434f8b7d04ce0272011c023195d002604c805f003e00ec6c68049024e035407082e105d200240ed8303031a2df415f81868013017c01d8d8d01c20b8404a80490386014c1f58585035a3874037807100121162029c05f00a636740a6805f007636342e080871955035602f80531b3a00ec6c6851d1ab6343c00f8dbb0092049c0198045115a12646428715039222344448e9b1d3e0e641f580fc812b017c01d80cf1b1900ee02f80951a1e14746ad82570075025602f80d48007000c04a40c78006031a09fc003027d032e00180ca8103000c040419b800616a2068c00301a1065600182088207000c081419380060af20c6c003049d0136001804c8303000c14d41778006110a0b8c0030afd059e001856282c3000c379415580063a52099c00308c5049e00181768227000c18d408580060212083c003097103ee00184a281ef000c27b40f580062422079c00312b502de00180b6818b000c69540c38006383a05cc00317f50266001878c811b000c07b406d800603d200fc06d0006023407d80490b26148400f802d0006166c216401f803e03ea046c0c319ae04c429d8433011a089a03fc0030b561204241849f097d017e02480b900be01fc17082e901c61234022800307020c0c0018381013a002a045c08b19fd01fe28e8099018a11a4070802d00fe338a070c0030571017e06280b900a6036c02f8ce48173147405c40db82c634ca00bc017192d031600180c50f06003400d8ca7000603143c1800d00923a4c0ba8c96818b08fc05cc469013202e4016409988d20262060c0e1026102ce4de8c968077012401d40a58012000c79c40a3800604ca00fc01f0015028600183f88137016c0ca407b802a103203cc1170d8901a6001894c80bb000c71140078006001a029c003046100ce0198037001500ce00186f3196d00be0b8811a800b2d2408d4003814a000c42980a3000a01740508d37005e356c019819311b900160028003014a356c017c0a3000602946c680a11a6e0d940aa88dc800b000c05080a5014634dc4298d8d04ae32ac005802f000a2372017c6bb00d236ea002c0a3014a03ca001c079005e00140bc800300f6014c0b1407b80f6004c0c0802e80f7000c0518005005a029403d4003800a00bc0018079014635dc6ba892f023e004c07387931c66398c740848501b5001601780050026143c03c80c50136018c6d1409b805e066c002c003014a00146a9809999ae01fc09840058006147403c80051aed00be0018921014201e4699802f0a3a27e2017c201014a028c0bc802f016601ee03f8669020d000e03c8099014202940018179013634cc10080b30cd201ec69d40b38142045c2a4896c813702240018079013209ac0b18d0b0182095c6d08ce502c2102430a8ca6800701e4001809b19ae04c41158d568137028404d8079000a34ca04dc15501460294002805c8007067400180130142028c69880a500ba291407840038026028403c8099024e34cc67f809b0f5a063416980c512da000c022849104b63534084813902261e5426180b30c71000e050801312da067c16680a50006065469d81cd02ce332a0cfc0a119310636001829c824f000c0c68126833b02940158130800b00141834033800a00ca0aac00302a901b6015806c82cf07ec0b3419b80260606001818082fb1b1c0be41639b12022405184e1194d014e0448d5701c211a402941358992369a060c0c10253028c36a40c18f663622053c4850291016e458805a80bb363403c8d8880b7004c0b180a7004e12140ae8129014e017402d40a785be26f409480a700b607f43e984bf0ab2030409a800a8253))) (q (q (ReplayFast.packedGroup 6 0x329c05d803f193205ec2e08cb0801b32d40c4804501be02c40064015802a005c0028dc1008632d401281751a31005e00a8043004202c400b8ca5004a342200bc4c902be011408484850186325c2cc8273051e05f434d400d801a005a010c005007500560618ca7194a005433c401f800a0102008c0051b3a058c008401d8b3209cc032832080370014015401985ae0b6c698401181aa34ca002c00b016e006c0618ca501860024651801d018632d400f800515e200ca002c0c30022004c00286330032008200fc05d0186280c0088013000a18cc00c84690b5e02042a5801f006600861528cae803f006428980390b2d006e00c805d00220c7c0618a03192e32bc64d800500a60114004853f025235da008c0370036004472f401b800a1ab42cf821b006e1594065838307d614b4281822b0796030c267801b044612140228097013a00640a2802305b634ca00dc037000a1ab429685650196028400c822b0796007c04b40058042006c0028056804300840048029005f02946514029805202940104029803201240988129195d008609e80a3194e004c0518019009204c404e832f195d006e014800b005a00d401081790062008400d802f00de0064005804d08ea11e412a8485009e00cc09f8dc502da097c6e9404f9a9a2054374809700c61e4428183eb11320b3c26083848043002c053802f0032002c098802103a20252010c019001602540378055002600bc026800b02620164019804f0042002c12f807480b31acc0c180bd0cba016202ac029009a00bc00583cb012e035c63a81310186017c0e885eb00a9017e00c8da100d6364202ac0bd01663262026c009009a0ca4022800b015200a402a80a71b1101560548082809b00bc0148019008a02a46d0803502523622017c0290016002402e8d76805300240178d7d009a00bc024813100521c6402f402980520124098804d005e015402fc0391b99015611f801900ee051c0278dca809b00bc01480091b8e013419480a109b6004a026c02f1b1e00a4197806d028500be004802f009a00f402a805f0e0a029464a80bf011a0f1436183550435017e014802f00aa066c094813080ab013402a8021020901560538104809b004c005802901860fcc26e8cb0805f01140058093009900a60148019014a32ba014c0190026373c6e284dd013200a200cc01900aa01c4029802900be015403980710026108c014825f003200bc019846900ea06dc10a854b03f6023a03ac0c3196901c603883fb06aa00a2038c01900aa02fc10d815701f6291a033c05d0015006602a825f027a01e400c811b1c2a01143c2804d0051006603385c100320e3c01780330026035c7488029006e01c401780550066030c6588cb500c6021c281828f00a201fc085860e80e3030c64c838719610066014801900a901b60528cac80cf019c6564019808600643614065868a034202ac05500c301240448cd680ab031402a80578146329202ac02f006600e65788257009a002a01ac0a7001500c60728d54805f00c401a802f0856326a017c031007211a4032805b0a96004c21580a9005e011201cc031132205fc02a805b07be00e403d80310682037202ac0f505c61cb4089832302de1c2c31586bf146500d60728031806a00b40184035806a226405c8e570a06004c2428115075a05ca026ca030097030c64b40358dd200d404b8030806b133c025801d006a16b402280311406030c25f8ae30a0602b464b404b803a16f404280c709aa0c142c881990d060ee201ac0270266127401a83050b7a2ce404240358b4a012c01a80128097009c24e87250a6e14ac19c8683009900d60138485006a02ac0ee4035804e121439285370b8e013433885030c520fac0a7401d8b8a097c00580c300aa3292000c001003900be6528009108e328a010c0c3194900660d880b70a06024406084cf0dae018403e805708820064111812f01ee012c242813100da054c019804501e21ea4010871f01863262010c0d70f1e1b5c019802100123614683809f005e0644021800902e205dc2f781450cb60fac1f2841b00ea00d465e8071197d015e36b8d99001235d46988d9300ae365a03ec091018216cc36b825f00fa00842e180451b1234240498d8e818306c4053c0050b8e015626b8055005a2e8c254849b01b202a402280a706ee140c004813b0fd2033c6978cff00c6096c06040d9884e05aa067c0a9008a018c0098097020e0f9c64b4055800a2e8c242814900a9029e053805d1b45029e5d18005014e371a002c005018b002c00480c319450016004800500920ca2002c00b0186002c2e48b83170e001412b8a03192d001609d87e91d0e06140028139048a073c0e582a70c4503065788096813b002465140918a42024204bc0130dae00ca047c51b017e16d44b38aa309aa149444c40538336014a046c55f09aa064a041c4d1194d014e02980a900f300b4014405380a601ce004807280a703ac0a0825f08d2004c029854b005201e42e080f3011201541db808d006600dc0788a190f52389c3bb8082811b05fc0138725090a023a03cc0790113030c64d4079865e025202ac0c31959014e0408028805b030c653401981ee0a64267808c8013002c0248053003200b4004801300f23554070805480f30024009800b0092014c01680c1102601561d8803280a7) (ReplayFast.packedGroup 4 0x1140738e63001611cc05281590269005e11f8017000e00246bf803d005500360808d768007006c00681790796001c0018d13023e26f40644003800a0f2c02d80c90a1e04ac022802301361c9401382eb000612140a783eb005900361e5823f02f2123c095800b008a00340118181032a0c0c28480c90a1e053c1f58099005b08dc225401b800a001c6d0823f1b3a016c06d400780360004003401b8252001e002802d0026002400d8d81000e35dc6bd80f11c4e0df416f8d2e805b002400380af1aed001e002802f002600240038d7b023e1844016402f8012001c017402d8bba34ba015c161019a32ba011c26d01e9005e006800a800f04a4000c017003e00a40098023005603c4735813b0fd2035c762800b008605d4003802d006622a4479828f03f60004081808a800302cc028815b000100b60118017003e00a4005801300560574242812b008a05d4021802703661ecc366808b059a14c42dc402b805a002a014c0231b12005c00f80b500250096021800a8047005c05780128043002c021810708ee325a00bc01f079605e408f800b0192005616f80c3016605d4653400d800a00342e4810c801b030c0108015001a32d400280130012328c64d8ca5025232bc0158cb1099a05ec019805b019100360108015196a004c6568ca5001a)) (q (ReplayFast.packedGroup 3 0x5e0088003001200046bb8d2f0a22039c0a88197008900460018007001200440008d7e8023005401980170022004c004801b003a043c6bb401d85aa04dc02287250da6063a00dc033002e00446998bd717a603c41b48485091a009c02240178022004c0038017152634ea00bc18b008a000c0038009002e35fc0968d90802f062c0228021004a044200ac003005100460bc83cb00d1000e0bc801f0022004c033801501921b9c0018032802b007c00a800a8023006c00880170c9e140c01e801f0012054402280e3090a002c013801d0095006e008803d0202007a008c0170c9e140c549801f047e00440b1814b1a66) (q (ReplayFast.packedGroup 2 0x3c2c6800d1a0d0006002800300120002008c005000600240088001800235ea008c0030012004400b801500360004697401b85b204dc0228019000e00246bf85010da21214683825706c500660018000802f004400180070012005c6c48d751a620064288813b01ae054409087ab1d3e123c08c873901a5) (ReplayFast.packedGroup 0 0x308007001200646bf80010022016c01983b10026011c2f4800b1946)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31270 : (runProg 6 (evenMask 217) (s31270,get4 s31270 0) p31270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h51 h57 h70 h75 h83 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u35 (R u3 (R u1 Z92 1) 3) 35)
  have u7 := (R u35 (R u3 (R u1 Z101 1) 3) 35)
  have u11 := (R u35 (R u3 (R u1 Z103 1) 3) 35)
  have u19 := (R u35 (R u3 (R u1 Z104 1) 3) 35)
  have u6 := (R u70 Z247 70)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have good : Claims4 f s31270 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1173 u7 7) u19 19),Z5273,(R (R Z1173 u7 7) u19 19),(R (R Z1173 u7 7) u19 19)⟩,⟨Z1956,(R (R Z6402 u19 19) u83 83),Z1956,Z1956⟩,(R u49 Z2699 49)⟩,⟨⟨(R Z351 u67 67),Z3831,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1353,Z5476,Z1353,Z1353⟩,⟨(R (R Z2134 u97 97) u121 121),Z6672,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z2959⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4932,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨Z1516,Z5730,Z1516,Z1516⟩,⟨(R u112 Z2287 112),(R (R Z7202 u19 19) u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3131 u57 57)⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5138,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),(R Z5964 u4 4),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),(R (R Z7574 u19 19) u83 83),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3339⟩⟩,⟨⟨⟨Z182,Z3666,Z182,Z182⟩,⟨(R u32 Z1212 32),Z5312,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u35 Z1983 35),(R (R Z6426 u19 19) u83 83),(R u35 Z1983 35),(R u35 Z1983 35)⟩,Z2774⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3863,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u75 Z1402 75),Z5549,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2167,(R Z6802 u4 4),Z2167,Z2167⟩,Z2999⟩,⟨⟨Z650,Z5057,Z650,Z650⟩,⟨(R u96 Z1549 96),Z5766,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2332,Z7249,Z2332,Z2332⟩,Z3182⟩,⟨⟨Z1035,Z5166,Z1035,Z1035⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6109 u7 7),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2472 112),(R (R Z7592 u19 19) u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3712,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1255,Z5363,Z1255,Z1255⟩,⟨(R u48 Z2035 48),(R (R Z6444 u19 19) u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z2810 u51 51)⟩,⟨⟨Z489,Z3882,Z489,Z489⟩,⟨(R u96 Z1450 96),Z5628,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,(R Z6858 u4 4),Z2189,Z2189⟩,Z3044⟩,⟨⟨Z677,Z5075,Z677,Z677⟩,⟨(R u32 Z1581 32),Z5819,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),(R (R Z7421 u19 19) u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3233⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5189,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1860,Z6194,Z1860,Z1860⟩,⟨(R u115 (R u113 Z2602 113) 115),(R (R Z7616 u19 19) u83 83),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,Z3493⟩⟩,⟨⟨⟨(R u70 Z291 70),Z3771,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1333,Z5399,Z1333,Z1333⟩,⟨(R u112 Z2073 112),Z6552,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2853⟩,⟨⟨Z511,Z4791,Z511,Z511⟩,⟨Z1497,Z5701,Z1497,Z1497⟩,⟨(R u48 Z2248 48),(R (R (R Z7095 u7 7) u19 19) u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3099⟩,⟨⟨(R u75 Z768 75),Z5110,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1632 32),Z5862,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2401,(R (R Z7497 u19 19) u83 83),Z2401,Z2401⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u70 Z1127 70),Z5240,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6312,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u115 Z2662 115),(R (R Z7632 u19 19) u83 83),(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3633,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1189,Z5292,Z1189,Z1189⟩,⟨(R u70 Z1960 70),(R (R Z6408 u19 19) u83 83),(R u70 Z1960 70),(R u70 Z1960 70)⟩,Z2736⟩,⟨⟨(R (R Z377 u6 6) u7 7),Z3845,(R (R Z377 u6 6) u7 7),(R (R Z377 u6 6) u7 7)⟩,⟨Z1357,Z5497,Z1357,Z1357⟩,⟨Z2139,Z6688,Z2139,Z2139⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨(R u75 Z600 75),Z5001,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1521 32),Z5738,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2306,(R (R Z7216 u19 19) u83 83),Z2306,Z2306⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5143,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1656 96),(R (R (R Z5980 u4 4) u19 19) u83 83),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2437 112),(R (R Z7578 u19 19) u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3394⟩⟩,⟨⟨⟨Z186,Z3675,Z186,Z186⟩,⟨(R u32 Z1219 32),Z5333,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2006,(R (R Z6430 u19 19) u83 83),Z2006,Z2006⟩,(R (R Z2781 u114 114) u117 117)⟩,⟨⟨(R u65 Z450 65),Z3869,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1419 32),Z5566,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2171,(R (R (R Z6810 u4 4) u19 19) u83 83),Z2171,Z2171⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z654,Z5061,Z654,Z654⟩,⟨(R u96 Z1559 96),Z5779,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2337,Z7403,Z2337,Z2337⟩,Z3191⟩,⟨⟨(R Z1039 u83 83),Z5172,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R (R Z6118 u7 7) u19 19) u83 83),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2476 112),(R (R Z7596 u19 19) u83 83),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3735,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1281,Z5374,Z1281,Z1281⟩,⟨(R u48 Z2044 48),Z6464,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u115 Z2820 115)⟩,⟨⟨Z497,Z3886,Z497,Z497⟩,⟨(R u96 Z1457 96),Z5652,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u35 Z2203 35),(R Z7050 u7 7),(R u35 Z2203 35),(R u35 Z2203 35)⟩,Z3054⟩,⟨⟨(R Z695 u6 6),Z5081,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1601 96),Z5830,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),Z7438,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3248⟩,⟨⟨Z1095,Z5198,Z1095,Z1095⟩,⟨Z1870,Z6214,Z1870,Z1870⟩,⟨Z2628,(R (R Z7620 u19 19) u83 83),Z2628,Z2628⟩,Z3512⟩⟩,⟨⟨⟨(R u70 Z295 70),Z3794,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1338,Z5406,Z1338,Z1338⟩,⟨Z2083,Z6608,Z2083,Z2083⟩,Z2866⟩,⟨⟨(R u75 Z545 75),Z4875,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1503,Z5708,Z1503,Z1503⟩,⟨(R u48 Z2255 48),(R (R (R Z7100 u7 7) u19 19) u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3105⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5116,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1639 32),Z5869,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2405 48),Z7508,(R u48 Z2405 48),(R u48 Z2405 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u70 Z1131 70),Z5253,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R (R Z1923 u97 97) u117 117),Z6326,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2672,Z7711,Z2672,Z2672⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3641,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1197 u83 83),Z5301,(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨Z1967,(R (R Z6418 u19 19) u83 83),Z1967,Z1967⟩,Z2748⟩,⟨⟨(R u70 Z383 70),Z3852,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1364,Z5537,Z1364,Z1364⟩,⟨Z2146,(R (R Z6734 u4 4) u7 7),Z2146,Z2146⟩,Z2985⟩,⟨⟨Z622,Z5019,Z622,Z622⟩,⟨(R u32 Z1531 32),Z5745,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2314,(R (R Z7221 u19 19) u83 83),Z2314,Z2314⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z989,Z5147,Z989,Z989⟩,⟨Z1723,(R Z6004 u4 4),Z1723,Z1723⟩,⟨(R u48 Z2460 48),(R (R Z7583 u19 19) u83 83),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3412⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3699,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1235 96),Z5338,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2018,(R (R Z6434 u19 19) u83 83),Z2018,Z2018⟩,(R Z2786 u114 114)⟩,⟨⟨Z472,Z3874,Z472,Z472⟩,⟨(R u32 Z1426 32),Z5577,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2178,(R (R (R Z6814 u4 4) u19 19) u83 83),Z2178,Z2178⟩,(R u115 Z3030 115)⟩,⟨⟨Z663,Z5065,Z663,Z663⟩,⟨(R u32 Z1573 32),Z5788,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2341,(R (R Z7412 u19 19) u83 83),Z2341,Z2341⟩,Z3206⟩,⟨⟨Z1044,Z5179,Z1044,Z1044⟩,⟨(R u35 (R u3 Z1783 3) 35),(R Z6146 u7 7),(R u35 (R u3 Z1783 3) 35),(R u35 (R u3 Z1783 3) 35)⟩,⟨(R u112 Z2480 112),(R (R Z7608 u19 19) u83 83),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3454⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3760,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R (R Z1305 u81 81) u121 121),Z5381,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u48 Z2050 48),Z6492,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u115 Z2830 115)⟩,⟨⟨Z501,Z4761,Z501,Z501⟩,⟨Z1476,Z5680,Z1476,Z1476⟩,⟨(R u75 Z2225 75),(R Z7075 u7 7),(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3075⟩,⟨⟨Z720,Z5087,Z720,Z720⟩,⟨(R u96 Z1605 96),Z5842,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2377 112),Z7485,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3252⟩,⟨⟨Z1102,Z5203,Z1102,Z1102⟩,⟨Z1879,Z6230,Z1879,Z1879⟩,⟨Z2648,(R (R Z7624 u19 19) u83 83),Z2648,Z2648⟩,Z3521⟩⟩,⟨⟨⟨(R u70 Z299 70),Z3820,(R u70 Z299 70),(R u70 Z299 70)⟩,⟨Z1342,Z5414,Z1342,Z1342⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6632,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z2878⟩,⟨⟨(R u75 Z557 75),Z4899,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1508,Z5714,Z1508,Z1508⟩,⟨(R u112 Z2269 112),(R (R (R Z7104 u7 7) u19 19) u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3113⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5127,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1644 96),(R Z5874 u4 4),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2409 48),Z7546,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3322⟩,⟨⟨(R u70 Z1138 70),Z5261,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1929,Z6336,Z1929,Z1929⟩,⟨(R u49 Z2682 49),Z7808,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3656,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 Z1203 32),Z5305,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1971,(R (R Z6422 u19 19) u83 83),Z1971,Z1971⟩,(R Z2755 u50 50)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3859,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u75 Z1389 75),Z5541,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2162,(R (R (R Z6780 u4 4) u19 19) u83 83),Z2162,Z2162⟩,(R (R Z2994 u114 114) u121 121)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5045,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),Z5749,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2327,(R (R Z7225 u19 19) u83 83),Z2327,Z2327⟩,Z3176⟩,⟨⟨Z1027,Z5156,Z1027,Z1027⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6018 u4 4),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2466 48),(R (R Z7587 u19 19) u83 83),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3432⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3706,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u96 Z1244 96),Z5356,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2025 u99 99),(R (R Z6440 u19 19) u83 83),(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z2797⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3878,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1440 96),Z5586,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2183,(R Z6819 u4 4),Z2183,Z2183⟩,(R u115 Z3034 115)⟩,⟨⟨Z668,Z5069,Z668,Z668⟩,⟨(R u32 Z1577 32),Z5813,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2345,(R (R Z7417 u19 19) u83 83),Z2345,Z2345⟩,Z3211⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5184,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1844 u4 4),(R (R Z6181 u19 19) u83 83),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2484 112),(R (R Z7612 u19 19) u83 83),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3465⟩⟩,⟨⟨⟨(R u70 Z286 70),Z3764,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1316,Z5393,Z1316,Z1316⟩,⟨(R u112 Z2065 112),Z6532,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z2837 u117 117)⟩,⟨⟨Z507,Z4766,Z507,Z507⟩,⟨Z1485,Z5689,Z1485,Z1485⟩,⟨(R Z2236 u99 99),(R Z7085 u7 7),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3081⟩,⟨⟨(R (R Z749 u7 7) u11 11),Z5100,(R (R Z749 u7 7) u11 11),(R (R Z749 u7 7) u11 11)⟩,⟨(R u32 Z1627 32),Z5855,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2387 112),(R (R Z7493 u19 19) u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3261⟩,⟨⟨Z1122,Z5217,Z1122,Z1122⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6300 u19 19) u83 83),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7628 u19 19) u83 83),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3528⟩⟩,⟨⟨⟨Z346,Z3827,Z346,Z346⟩,⟨Z1349,Z5454,Z1349,Z1349⟩,⟨Z2116,Z6656,Z2116,Z2116⟩,Z2891⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4915,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1512,Z5723,Z1512,Z1512⟩,⟨(R u112 Z2279 112),(R Z7127 u7 7),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3120⟩,⟨⟨Z883,Z5133,Z883,Z883⟩,⟨(R u96 Z1648 96),Z5934,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),(R (R Z7570 u19 19) u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3331⟩,⟨⟨Z1143,Z5265,Z1143,Z1143⟩,⟨Z1951,(R (R Z6351 u19 19) u83 83),Z1951,Z1951⟩,(R u49 Z2692 49),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1177,Z5280,Z1177,Z1177⟩,⟨(R u70 Z1957 70),(R (R Z6404 u19 19) u83 83),(R u70 Z1957 70),(R u70 Z1957 70)⟩,(R u49 Z2700 49)⟩,⟨⟨(R Z352 u67 67),Z3832,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1354,Z5480,Z1354,Z1354⟩,⟨(R (R Z2135 u97 97) u121 121),Z6676,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z2962⟩,⟨⟨(R Z591 u4 4),Z4939,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1517,Z5731,Z1517,Z1517⟩,⟨Z2295,Z7212,Z2295,Z2295⟩,Z3134⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5139,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1653 96),(R (R (R Z5977 u4 4) u19 19) u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2434 112),(R (R Z7575 u19 19) u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3341⟩⟩,⟨⟨⟨Z183,Z3668,Z183,Z183⟩,⟨(R u32 Z1215 32),Z5328,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u35 Z1989 35),(R (R Z6427 u19 19) u83 83),(R u35 Z1989 35),(R u35 Z1989 35)⟩,Z2775⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3864,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R Z1408 u83 83),Z5558,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2168,(R (R (R Z6806 u4 4) u19 19) u83 83),Z2168,Z2168⟩,Z3005⟩,⟨⟨Z651,Z5058,Z651,Z651⟩,⟨(R u96 Z1556 96),Z5768,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2333,Z7269,Z2333,Z2333⟩,Z3184⟩,⟨⟨(R Z1036 u83 83),Z5167,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R Z1760 u97 97),(R Z6111 u7 7),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2473 112),(R (R Z7593 u19 19) u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3713,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5368,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),(R (R Z6446 u19 19) u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z2813 u51 51)⟩,⟨⟨Z491,Z3883,Z491,Z491⟩,⟨(R u96 Z1451 96),Z5634,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u35 Z2191 35),(R Z6862 u4 4),(R u35 Z2191 35),(R u35 Z2191 35)⟩,(R u115 Z3045 115)⟩,⟨⟨Z678,Z5076,Z678,Z678⟩,⟨(R u32 Z1582 32),Z5825,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),(R (R Z7422 u19 19) u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3234⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5192,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R Z1865 u99 99),Z6205,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u115 (R u113 Z2603 113) 115),(R (R Z7617 u19 19) u83 83),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,Z3495⟩⟩,⟨⟨⟨(R u70 Z292 70),Z3773,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1335,Z5401,Z1335,Z1335⟩,⟨(R u112 Z2074 112),Z6566,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2862⟩,⟨⟨(R u75 Z539 75),Z4848,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨Z1499,Z5704,Z1499,Z1499⟩,⟨(R u48 Z2249 48),(R (R (R Z7096 u7 7) u19 19) u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3101⟩,⟨⟨(R u75 Z769 75),Z5111,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u32 Z1633 32),Z5863,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2402 48),(R (R Z7498 u19 19) u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z1128,Z5242,Z1128,Z1128⟩,⟨(R Z1919 u97 97),Z6318,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u115 Z2663 115),Z7662,(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1190,Z5293,Z1190,Z1190⟩,⟨Z1962,(R (R Z6409 u19 19) u83 83),Z1962,Z1962⟩,Z2742⟩,⟨⟨(R (R Z378 u4 4) u7 7),Z3847,(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,⟨Z1358,Z5505,Z1358,Z1358⟩,⟨Z2141,Z6698,Z2141,Z2141⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z617,Z5007,Z617,Z617⟩,⟨(R u32 Z1522 32),Z5742,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2307,(R (R Z7217 u19 19) u83 83),Z2307,Z2307⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5144,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1657 96),(R Z5990 u4 4),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2456 48),(R (R Z7580 u19 19) u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3395⟩⟩,⟨⟨⟨Z187,Z3680,Z187,Z187⟩,⟨(R u32 Z1221 32),Z5334,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2007,(R (R Z6431 u19 19) u83 83),Z2007,Z2007⟩,(R (R Z2782 u114 114) u117 117)⟩,⟨⟨(R u65 Z452 65),Z3870,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1420 32),Z5568,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2172,(R (R (R Z6811 u4 4) u19 19) u83 83),Z2172,Z2172⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z658,Z5062,Z658,Z658⟩,⟨(R u96 Z1560 96),Z5784,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2338,Z7404,Z2338,Z2338⟩,Z3192⟩,⟨⟨(R Z1040 u83 83),Z5173,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u35 Z1770 35),(R (R (R Z6119 u7 7) u19 19) u83 83),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2477 112),(R (R Z7605 u19 19) u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3449⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3756,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1286,Z5376,Z1286,Z1286⟩,⟨(R u48 Z2045 48),Z6472,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2821⟩,⟨⟨Z498,Z4745,Z498,Z498⟩,⟨(R u96 Z1458 96),Z5658,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2212 u11 11),(R (R (R Z7069 u7 7) u19 19) u83 83),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3060⟩,⟨⟨(R Z697 u6 6),Z5082,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1602 96),Z5833,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2364 48),Z7463,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3249⟩,⟨⟨Z1096,Z5200,Z1096,Z1096⟩,⟨Z1871,Z6218,Z1871,Z1871⟩,⟨Z2645,(R (R Z7621 u19 19) u83 83),Z2645,Z2645⟩,Z3514⟩⟩,⟨⟨⟨(R u70 Z296 70),Z3801,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1339,Z5407,Z1339,Z1339⟩,⟨Z2084,Z6612,Z2084,Z2084⟩,Z2867⟩,⟨⟨(R u75 Z548 75),Z4881,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1505,Z5711,Z1505,Z1505⟩,⟨(R u48 Z2259 48),(R (R (R Z7101 u7 7) u19 19) u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3107⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5120,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1640 32),Z5870,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2406 48),Z7515,(R u48 Z2406 48),(R u48 Z2406 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u70 Z1133 70),Z5258,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1924,Z6330,Z1924,Z1924⟩,⟨Z2673,Z7712,Z2673,Z2673⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3644,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1199 u83 83),Z5302,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u70 Z1968 70),(R (R Z6419 u19 19) u83 83),(R u70 Z1968 70),(R u70 Z1968 70)⟩,Z2749⟩,⟨⟨(R u70 Z391 70),Z3854,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1373,Z5538,Z1373,Z1373⟩,⟨Z2151,(R (R (R (R Z6735 u4 4) u7 7) u19 19) u83 83),Z2151,Z2151⟩,Z2988⟩,⟨⟨Z628,Z5028,Z628,Z628⟩,⟨(R u32 Z1532 32),Z5746,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2315,(R (R Z7222 u19 19) u83 83),Z2315,Z2315⟩,Z3158⟩,⟨⟨Z1002,Z5151,Z1002,Z1002⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6008 u4 4),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2461 48),(R (R Z7584 u19 19) u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3417⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3701,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1236 96),Z5339,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2019,(R (R Z6435 u19 19) u83 83),Z2019,Z2019⟩,Z2787⟩,⟨⟨Z475,Z3875,Z475,Z475⟩,⟨(R u32 Z1430 32),Z5580,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2179,(R (R (R Z6815 u4 4) u19 19) u83 83),Z2179,Z2179⟩,Z3031⟩,⟨⟨Z665,Z5066,Z665,Z665⟩,⟨(R u32 Z1574 32),Z5795,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2342,(R (R Z7413 u19 19) u83 83),Z2342,Z2342⟩,Z3207⟩,⟨⟨Z1051,Z5181,Z1051,Z1051⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),(R Z6148 u7 7),(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,⟨(R u112 Z2481 112),(R (R Z7609 u19 19) u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3455⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3761,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R (R Z1306 u81 81) u121 121),Z5389,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u112 Z2058 112),Z6508,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u115 Z2831 115)⟩,⟨⟨Z504,Z4762,Z504,Z504⟩,⟨Z1477,Z5685,Z1477,Z1477⟩,⟨Z2227,(R Z7076 u7 7),Z2227,Z2227⟩,Z3077⟩,⟨⟨Z724,Z5091,Z724,Z724⟩,⟨(R u96 Z1606 96),Z5848,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),(R (R Z7489 u19 19) u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3253⟩,⟨⟨Z1104,Z5204,Z1104,Z1104⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6297 u19 19) u83 83),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7625 u19 19) u83 83),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3522⟩⟩,⟨⟨⟨Z328,Z3821,Z328,Z328⟩,⟨Z1343,Z5416,Z1343,Z1343⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6636,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z2879⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z4903,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨Z1509,Z5715,Z1509,Z1509⟩,⟨(R u112 Z2273 112),(R (R (R Z7105 u7 7) u19 19) u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3114⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5128,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1645 96),(R Z5883 u7 7),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),Z7548,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3324⟩,⟨⟨Z1139,Z5262,Z1139,Z1139⟩,⟨Z1930,Z6344,Z1930,Z1930⟩,(R u49 Z2686 49),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1206 32),Z5306,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1977,(R (R Z6423 u19 19) u83 83),Z1977,Z1977⟩,(R Z2756 u50 50)⟩,⟨⟨(R u65 Z437 65),Z3860,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1390,Z5543,Z1390,Z1390⟩,⟨Z2164,(R (R (R Z6793 u4 4) u19 19) u83 83),Z2164,Z2164⟩,(R (R Z2996 u114 114) u121 121)⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5046,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),Z5751,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2328,(R (R Z7226 u19 19) u83 83),Z2328,Z2328⟩,Z3179⟩,⟨⟨Z1029,Z5160,Z1029,Z1029⟩,⟨Z1749,(R Z6020 u4 4),Z1749,Z1749⟩,⟨(R u48 Z2468 48),(R (R Z7589 u19 19) u83 83),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3433⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3707,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u96 Z1245 96),Z5359,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2028 u99 99),(R (R Z6441 u19 19) u83 83),(R Z2028 u99 99),(R Z2028 u99 99)⟩,Z2807⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3879,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1444 96),Z5597,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2184,(R Z6823 u4 4),Z2184,Z2184⟩,Z3035⟩,⟨⟨Z669,Z5070,Z669,Z669⟩,⟨(R u32 Z1578 32),Z5815,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),(R (R Z7418 u19 19) u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3222⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5185,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1857,(R (R Z6182 u19 19) u83 83),Z1857,Z1857⟩,⟨(R u112 Z2485 112),(R (R Z7613 u19 19) u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3467⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3765,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1317,Z5395,Z1317,Z1317⟩,⟨(R u112 Z2067 112),Z6538,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2840⟩,⟨⟨Z508,Z4768,Z508,Z508⟩,⟨Z1486,Z5691,Z1486,Z1486⟩,⟨Z2242,(R Z7088 u7 7),Z2242,Z2242⟩,Z3082⟩,⟨⟨(R u75 Z761 75),Z5104,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1628 32),Z5856,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2388 112),(R (R Z7494 u19 19) u83 83),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3262⟩,⟨⟨(R u70 Z1124 70),Z5224,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1899,Z6304,Z1899,Z1899⟩,⟨(R u115 Z2659 115),(R (R Z7629 u19 19) u83 83),(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3531⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3828,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1350,Z5455,Z1350,Z1350⟩,⟨Z2122,Z6660,Z2122,Z2122⟩,Z2892⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z4916,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨Z1513,Z5724,Z1513,Z1513⟩,⟨(R u112 Z2280 112),(R Z7152 u7 7),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3121⟩,⟨⟨Z894,Z5134,Z894,Z894⟩,⟨(R u96 Z1649 96),Z5943,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2430 112),(R (R Z7571 u19 19) u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3333⟩,⟨⟨Z1148,Z5266,Z1148,Z1148⟩,⟨Z1953,(R (R Z6352 u19 19) u83 83),Z1953,Z1953⟩,(R u49 Z2693 49),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1178,Z5287,Z1178,Z1178⟩,⟨Z1958,(R (R Z6405 u19 19) u83 83),Z1958,Z1958⟩,Z2705⟩,⟨⟨Z353,Z3842,Z353,Z353⟩,⟨Z1355,Z5483,Z1355,Z1355⟩,⟨Z2136,Z6680,Z2136,Z2136⟩,Z2965⟩,⟨⟨(R u75 Z593 75),Z4948,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨Z1518,Z5733,Z1518,Z1518⟩,⟨Z2300,Z7213,Z2300,Z2300⟩,Z3141⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5140,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1654 96),(R (R (R Z5978 u4 4) u19 19) u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2435 112),(R (R Z7576 u19 19) u83 83),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3392⟩⟩,⟨⟨⟨Z184,Z3670,Z184,Z184⟩,⟨(R u32 Z1216 32),Z5329,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1991,(R (R Z6428 u19 19) u83 83),Z1991,Z1991⟩,Z2776⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3866,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u32 Z1414 32),Z5562,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2169,(R (R (R Z6807 u4 4) u19 19) u83 83),Z2169,Z2169⟩,Z3009⟩,⟨⟨Z652,Z5059,Z652,Z652⟩,⟨(R u96 Z1557 96),Z5772,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2334,Z7287,Z2334,Z2334⟩,Z3189⟩,⟨⟨(R Z1037 u83 83),Z5168,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z6112 u7 7),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2474 112),(R (R Z7594 u19 19) u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3715,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5369,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),(R (R Z6448 u19 19) u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u115 Z2818 115)⟩,⟨⟨Z492,Z3884,Z492,Z492⟩,⟨(R u96 Z1452 96),Z5635,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2192,(R Z6877 u4 4),Z2192,Z2192⟩,(R Z3048 u121 121)⟩,⟨⟨(R Z693 u6 6),Z5077,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u96 Z1599 96),Z5826,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),Z7426,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3235⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5194,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R Z1866 u99 99),Z6210,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u115 (R u113 Z2612 113) 115),(R (R Z7618 u19 19) u83 83),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,Z3496⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3774,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1336,Z5402,Z1336,Z1336⟩,⟨(R u112 Z2076 112),Z6568,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2864⟩,⟨⟨(R u75 Z541 75),Z4854,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨Z1501,Z5706,Z1501,Z1501⟩,⟨(R u48 Z2253 48),(R (R (R Z7097 u7 7) u19 19) u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3103⟩,⟨⟨Z774,Z5113,Z774,Z774⟩,⟨(R u32 Z1636 32),Z5865,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2403 48),(R (R Z7499 u19 19) u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u70 Z1129 70),Z5247,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R (R Z1920 u97 97) u117 117),Z6320,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u115 Z2664 115),Z7663,(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3637,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1195 u83 83),Z5294,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R u70 Z1963 70),(R (R Z6412 u19 19) u83 83),(R u70 Z1963 70),(R u70 Z1963 70)⟩,Z2743⟩,⟨⟨(R (R Z379 u4 4) u6 6),Z3848,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨Z1359,Z5508,Z1359,Z1359⟩,⟨Z2144,Z6700,Z2144,Z2144⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z618,Z5015,Z618,Z618⟩,⟨(R u32 Z1523 32),Z5743,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2312,(R (R Z7219 u19 19) u83 83),Z2312,Z2312⟩,(R Z3155 u117 117)⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5145,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1658 96),(R Z5992 u4 4),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2457 48),(R (R Z7581 u19 19) u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3397⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3684,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1229 96),Z5335,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2013,(R (R Z6432 u19 19) u83 83),Z2013,Z2013⟩,(R (R Z2783 u114 114) u117 117)⟩,⟨⟨Z459,Z3871,Z459,Z459⟩,⟨(R u32 Z1424 32),Z5571,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2176,(R (R (R Z6812 u4 4) u19 19) u83 83),Z2176,Z2176⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z659,Z5063,Z659,Z659⟩,⟨(R u96 Z1561 96),Z5785,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2339,Z7407,Z2339,Z2339⟩,Z3193⟩,⟨⟨Z1041,Z5174,Z1041,Z1041⟩,⟨(R u35 (R u3 Z1772 3) 35),(R (R (R Z6120 u7 7) u19 19) u83 83),(R u35 (R u3 Z1772 3) 35),(R u35 (R u3 Z1772 3) 35)⟩,⟨(R u112 Z2478 112),(R (R Z7606 u19 19) u83 83),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3451⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3758,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5378,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u48 Z2047 48),Z6476,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2822⟩,⟨⟨Z499,Z4751,Z499,Z499⟩,⟨Z1466,Z5671,Z1466,Z1466⟩,⟨Z2218,(R Z7070 u7 7),Z2218,Z2218⟩,Z3061⟩,⟨⟨(R u70 Z702 70),Z5083,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u96 Z1603 96),Z5837,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),Z7468,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3250⟩,⟨⟨Z1099,Z5201,Z1099,Z1099⟩,⟨Z1873,Z6224,Z1873,Z1873⟩,⟨Z2646,(R (R Z7622 u19 19) u83 83),Z2646,Z2646⟩,Z3515⟩⟩,⟨⟨⟨(R u70 Z297 70),Z3810,(R u70 Z297 70),(R u70 Z297 70)⟩,⟨Z1340,Z5408,Z1340,Z1340⟩,⟨(R (R Z2105 u9 9) u33 33),Z6616,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z2869⟩,⟨⟨(R u75 Z550 75),Z4887,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨Z1506,Z5712,Z1506,Z1506⟩,⟨(R u48 Z2260 48),(R (R (R Z7102 u7 7) u19 19) u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3108⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5122,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),Z5871,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),Z7524,(R u48 Z2407 48),(R u48 Z2407 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z1134,Z5259,Z1134,Z1134⟩,⟨Z1925,Z6332,Z1925,Z1925⟩,⟨Z2674,Z7729,Z2674,Z2674⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3649,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1200 u83 83),Z5303,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u70 Z1969 70),(R (R Z6420 u19 19) u83 83),(R u70 Z1969 70),(R u70 Z1969 70)⟩,Z2750⟩,⟨⟨(R u70 Z392 70),Z3855,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R (R Z1381 u11 11) u19 19),Z5539,(R (R Z1381 u11 11) u19 19),(R (R Z1381 u11 11) u19 19)⟩,⟨Z2156,(R (R Z6736 u4 4) u7 7),Z2156,Z2156⟩,Z2991⟩,⟨⟨Z634,Z5030,Z634,Z634⟩,⟨(R u32 Z1533 32),Z5747,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2319,(R (R Z7223 u19 19) u83 83),Z2319,Z2319⟩,Z3163⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z5152,(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6012 u4 4),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R (R Z7585 u19 19) u83 83),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3418⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3703,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1238 96),Z5345,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2023,(R (R Z6436 u19 19) u83 83),Z2023,Z2023⟩,Z2795⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,⟨(R u32 Z1431 32),Z5581,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2180,(R (R (R Z6816 u4 4) u19 19) u83 83),Z2180,Z2180⟩,Z3032⟩,⟨⟨Z666,Z5067,Z666,Z666⟩,⟨(R u32 Z1575 32),Z5801,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2343,(R (R Z7415 u19 19) u83 83),Z2343,Z2343⟩,Z3208⟩,⟨⟨Z1057,Z5182,Z1057,Z1057⟩,⟨Z1818,(R Z6156 u7 7),Z1818,Z1818⟩,⟨(R u112 Z2482 112),(R (R Z7610 u19 19) u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u70 Z284 70),Z3762,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1307,Z5390,Z1307,Z1307⟩,⟨(R u112 Z2061 112),Z6512,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u115 Z2832 115)⟩,⟨⟨Z505,Z4763,Z505,Z505⟩,⟨Z1483,Z5686,Z1483,Z1483⟩,⟨(R u75 Z2228 75),(R Z7079 u7 7),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3078⟩,⟨⟨Z740,Z5096,Z740,Z740⟩,⟨(R u96 Z1607 96),Z5849,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2385 112),(R (R Z7490 u19 19) u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3259⟩,⟨⟨(R Z1119 u6 6),Z5206,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6298 u19 19) u83 83),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7626 u19 19) u83 83),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3524⟩⟩,⟨⟨⟨Z335,Z3823,Z335,Z335⟩,⟨Z1347,Z5417,Z1347,Z1347⟩,⟨Z2110,Z6640,Z2110,Z2110⟩,Z2887⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z4904,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨Z1510,Z5716,Z1510,Z1510⟩,⟨(R u112 Z2274 112),(R (R (R Z7106 u7 7) u19 19) u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3115⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5131,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1646 96),Z5887,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2411 48),(R (R Z7567 u19 19) u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3326⟩,⟨⟨(R u70 Z1140 70),Z5263,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1932,Z6348,Z1932,Z1932⟩,(R u49 Z2687 49),Z3589⟩⟩⟩,⟨⟨⟨⟨Z178,Z3663,Z178,Z178⟩,⟨(R u32 Z1209 32),Z5308,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u35 Z1978 35),(R (R Z6424 u19 19) u83 83),(R u35 Z1978 35),(R u35 Z1978 35)⟩,(R Z2757 u50 50)⟩,⟨⟨(R u65 Z440 65),Z3861,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u75 Z1398 75),Z5547,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2165,(R Z6796 u4 4),Z2165,Z2165⟩,(R (R Z2997 u114 114) u121 121)⟩,⟨⟨Z645,Z5053,Z645,Z645⟩,⟨(R u96 Z1547 96),Z5752,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2329,Z7235,Z2329,Z2329⟩,Z3180⟩,⟨⟨Z1031,Z5164,Z1031,Z1031⟩,⟨Z1753,(R Z6022 u4 4),Z1753,Z1753⟩,⟨(R u48 Z2469 48),(R (R Z7590 u19 19) u83 83),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3434⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3708,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u96 Z1247 96),Z5361,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2030,(R (R Z6442 u19 19) u83 83),Z2030,Z2030⟩,(R Z2808 u51 51)⟩,⟨⟨Z486,Z3880,Z486,Z486⟩,⟨(R u96 Z1445 96),Z5603,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2185,(R Z6825 u4 4),Z2185,Z2185⟩,(R u115 Z3042 115)⟩,⟨⟨Z670,Z5071,Z670,Z670⟩,⟨(R u32 Z1579 32),Z5816,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),(R (R Z7419 u19 19) u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3228⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5186,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1858,(R (R Z6183 u19 19) u83 83),Z1858,Z1858⟩,⟨(R u112 Z2487 112),(R (R Z7614 u19 19) u83 83),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3488⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3767,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1327,Z5396,Z1327,Z1327⟩,⟨(R u112 Z2070 112),Z6540,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2841⟩,⟨⟨Z509,Z4773,Z509,Z509⟩,⟨Z1488,Z5692,Z1488,Z1488⟩,⟨(R u48 Z2243 48),(R Z7089 u7 7),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3092⟩,⟨⟨(R u75 Z762 75),Z5108,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1629 32),Z5858,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2389 112),(R (R Z7495 u19 19) u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3264⟩,⟨⟨Z1125,Z5230,Z1125,Z1125⟩,⟨Z1901,Z6308,Z1901,Z1901⟩,⟨(R u115 Z2660 115),(R (R Z7630 u19 19) u83 83),(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z3533⟩⟩,⟨⟨⟨(R Z348 u67 67),Z3829,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1351,Z5459,Z1351,Z1351⟩,⟨(R (R Z2130 u97 97) u121 121),Z6664,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z2946⟩,⟨⟨Z565,Z4917,Z565,Z565⟩,⟨Z1514,Z5727,Z1514,Z1514⟩,⟨(R u112 Z2281 112),(R Z7155 u7 7),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3125⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5136,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1650 96),Z5951,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2431 112),(R (R Z7572 u19 19) u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3335⟩,⟨⟨Z1152,Z5267,Z1152,Z1152⟩,⟨(R u70 Z1954 70),Z6380,(R u70 Z1954 70),(R u70 Z1954 70)⟩,(R u49 Z2694 49),Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3632,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1188,Z5291,Z1188,Z1188⟩,⟨(R u70 Z1959 70),(R (R Z6406 u19 19) u83 83),(R u70 Z1959 70),(R u70 Z1959 70)⟩,Z2734⟩,⟨⟨(R (R (R Z375 u4 4) u6 6) u7 7),Z3843,(R (R (R Z375 u4 4) u6 6) u7 7),(R (R (R Z375 u4 4) u6 6) u7 7)⟩,⟨Z1356,Z5488,Z1356,Z1356⟩,⟨Z2138,Z6686,Z2138,Z2138⟩,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨(R u75 Z599 75),Z4950,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1520 32),Z5737,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2302,(R (R Z7215 u19 19) u83 83),Z2302,Z2302⟩,Z3147⟩,⟨⟨Z920,Z5141,Z920,Z920⟩,⟨(R u96 Z1655 96),(R (R (R Z5979 u4 4) u19 19) u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),(R (R Z7577 u19 19) u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3393⟩⟩,⟨⟨⟨Z185,Z3672,Z185,Z185⟩,⟨(R u32 Z1218 32),Z5330,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2001 u7 7),(R (R Z6429 u19 19) u83 83),(R Z2001 u7 7),(R Z2001 u7 7)⟩,Z2780⟩,⟨⟨(R u65 Z449 65),Z3868,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1418 32),Z5563,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2170,(R (R (R Z6808 u4 4) u19 19) u83 83),Z2170,Z2170⟩,Z3018⟩,⟨⟨Z653,Z5060,Z653,Z653⟩,⟨(R u96 Z1558 96),Z5777,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2335,(R (R Z7398 u19 19) u83 83),Z2335,Z2335⟩,Z3190⟩,⟨⟨(R Z1038 u83 83),Z5170,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R (R Z6117 u7 7) u19 19) u83 83),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2475 112),(R (R Z7595 u19 19) u83 83),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3719,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5370,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),Z6452,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u115 Z2819 115)⟩,⟨⟨Z495,Z3885,Z495,Z495⟩,⟨(R u96 Z1456 96),Z5649,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u35 Z2200 35),(R (R (R Z7040 u7 7) u19 19) u83 83),(R u35 Z2200 35),(R u35 Z2200 35)⟩,Z3052⟩,⟨⟨Z694,Z5080,Z694,Z694⟩,⟨(R u96 Z1600 96),Z5828,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),Z7430,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3236⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5197,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R Z1869 u99 99),Z6212,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u115 (R (R Z2626 u83 83) u99 99) 115),(R (R Z7619 u19 19) u83 83),(R u115 (R (R Z2626 u83 83) u99 99) 115),(R u115 (R (R Z2626 u83 83) u99 99) 115)⟩,Z3510⟩⟩,⟨⟨⟨(R u70 Z294 70),Z3793,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1337,Z5404,Z1337,Z1337⟩,⟨Z2079,Z6604,Z2079,Z2079⟩,Z2865⟩,⟨⟨(R u75 Z542 75),Z4866,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨Z1502,Z5707,Z1502,Z1502⟩,⟨(R u48 Z2254 48),(R (R (R Z7099 u7 7) u19 19) u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3104⟩,⟨⟨Z777,Z5114,Z777,Z777⟩,⟨(R u32 Z1638 32),Z5868,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2404 48),(R (R Z7500 u19 19) u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z1130,Z5251,Z1130,Z1130⟩,⟨(R (R Z1922 u97 97) u117 117),Z6321,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2671,Z7678,Z2671,Z2671⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3639,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1196 u83 83),Z5298,(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨(R u70 Z1966 70),(R (R Z6417 u19 19) u83 83),(R u70 Z1966 70),(R u70 Z1966 70)⟩,Z2744⟩,⟨⟨(R u70 Z380 70),Z3849,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1360,Z5525,Z1360,Z1360⟩,⟨Z2145,Z6710,Z2145,Z2145⟩,Z2984⟩,⟨⟨Z621,Z5017,Z621,Z621⟩,⟨(R u32 Z1530 32),Z5744,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2313,(R (R Z7220 u19 19) u83 83),Z2313,Z2313⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5146,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1712,(R Z6002 u4 4),Z1712,Z1712⟩,⟨(R u48 Z2458 48),(R (R Z7582 u19 19) u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3399⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3697,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1232 96),Z5336,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2017,(R (R Z6433 u19 19) u83 83),Z2017,Z2017⟩,(R (R Z2785 u114 114) u117 117)⟩,⟨⟨Z471,Z3873,Z471,Z471⟩,⟨(R u32 Z1425 32),Z5575,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2177,(R (R (R Z6813 u4 4) u19 19) u83 83),Z2177,Z2177⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z660,Z5064,Z660,Z660⟩,⟨Z1572,Z5787,Z1572,Z1572⟩,⟨Z2340,(R (R Z7411 u19 19) u83 83),Z2340,Z2340⟩,Z3205⟩,⟨⟨Z1042,Z5177,Z1042,Z1042⟩,⟨(R u35 (R u3 Z1774 3) 35),(R Z6142 u7 7),(R u35 (R u3 Z1774 3) 35),(R u35 (R u3 Z1774 3) 35)⟩,⟨(R u112 Z2479 112),(R (R Z7607 u19 19) u83 83),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3452⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3759,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R (R Z1304 u81 81) u121 121),Z5380,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u48 Z2048 48),Z6480,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2823⟩,⟨⟨Z500,Z4757,Z500,Z500⟩,⟨Z1471,Z5679,Z1471,Z1471⟩,⟨(R u75 Z2219 75),(R Z7071 u7 7),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3074⟩,⟨⟨(R u70 Z714 70),Z5086,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u96 Z1604 96),Z5841,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),Z7479,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3251⟩,⟨⟨Z1100,Z5202,Z1100,Z1100⟩,⟨Z1874,Z6226,Z1874,Z1874⟩,⟨Z2647,(R (R Z7623 u19 19) u83 83),Z2647,Z2647⟩,Z3517⟩⟩,⟨⟨⟨(R u70 Z298 70),Z3813,(R u70 Z298 70),(R u70 Z298 70)⟩,⟨Z1341,Z5413,Z1341,Z1341⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6628,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z2870⟩,⟨⟨(R u75 Z551 75),Z4892,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨Z1507,Z5713,Z1507,Z1507⟩,⟨(R u48 Z2261 48),(R (R (R Z7103 u7 7) u19 19) u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3109⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5126,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),Z5872,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),Z7542,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3318⟩,⟨⟨(R u70 Z1137 70),Z5260,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1927,Z6334,Z1927,Z1927⟩,⟨(R Z2680 u114 114),Z7745,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3654,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1201,Z5304,Z1201,Z1201⟩,⟨(R u70 Z1970 70),(R (R Z6421 u19 19) u83 83),(R u70 Z1970 70),(R u70 Z1970 70)⟩,Z2754⟩,⟨⟨Z404,Z3858,Z404,Z404⟩,⟨(R (R Z1385 u11 11) u19 19),Z5540,(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨Z2159,(R (R (R Z6751 u4 4) u19 19) u83 83),Z2159,Z2159⟩,(R (R Z2993 u114 114) u121 121)⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5036,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z5748,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2326,(R (R Z7224 u19 19) u83 83),Z2326,Z2326⟩,Z3175⟩,⟨⟨(R Z1015 u4 4),Z5153,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6014 u4 4),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2465 48),(R (R Z7586 u19 19) u83 83),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3420⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3704,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u96 Z1242 96),Z5353,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2024 u99 99),(R (R Z6438 u19 19) u83 83),(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z2796⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3877,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1432 32),Z5582,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2182,(R (R (R Z6817 u4 4) u19 19) u83 83),Z2182,Z2182⟩,(R u115 Z3033 115)⟩,⟨⟨Z667,Z5068,Z667,Z667⟩,⟨(R u32 Z1576 32),Z5810,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2344,(R (R Z7416 u19 19) u83 83),Z2344,Z2344⟩,Z3210⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5183,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u35 Z1821 35),(R Z6160 u7 7),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u112 Z2483 112),(R (R Z7611 u19 19) u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3460⟩⟩,⟨⟨⟨(R u70 Z285 70),Z3763,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1315,Z5391,Z1315,Z1315⟩,⟨(R u112 Z2064 112),Z6528,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2833⟩,⟨⟨Z506,Z4764,Z506,Z506⟩,⟨Z1484,Z5687,Z1484,Z1484⟩,⟨(R u75 Z2231 75),(R (R (R Z7082 u7 7) u19 19) u83 83),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3080⟩,⟨⟨(R Z747 u11 11),Z5097,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1608 96),Z5852,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2386 112),(R (R Z7491 u19 19) u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3260⟩,⟨⟨(R Z1121 u6 6),Z5211,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6299 u19 19) u83 83),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7627 u19 19) u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3525⟩⟩,⟨⟨⟨Z336,Z3826,Z336,Z336⟩,⟨Z1348,Z5453,Z1348,Z1348⟩,⟨Z2113,Z6648,Z2113,Z2113⟩,Z2890⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z4910,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨Z1511,Z5720,Z1511,Z1511⟩,⟨(R u112 Z2275 112),(R Z7121 u7 7),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3119⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5132,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1647 96),Z5930,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),(R (R Z7568 u19 19) u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3328⟩,⟨⟨(R u70 Z1141 70),Z5264,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R Z1948 u6 6),(R (R Z6349 u19 19) u83 83),(R Z1948 u6 6),(R Z1948 u6 6)⟩,(R u49 Z2688 49),Z3613⟩⟩⟩,⟨⟨⟨⟨Z181,Z3665,Z181,Z181⟩,⟨(R u32 Z1210 32),Z5309,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1980,(R (R Z6425 u19 19) u83 83),Z1980,Z1980⟩,(R Z2759 u50 50)⟩,⟨⟨(R u65 Z441 65),Z3862,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1399,Z5548,Z1399,Z1399⟩,⟨Z2166,(R Z6799 u4 4),Z2166,Z2166⟩,(R Z2998 u114 114)⟩,⟨⟨Z646,Z5056,Z646,Z646⟩,⟨(R u96 Z1548 96),Z5760,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2331,Z7247,Z2331,Z2331⟩,Z3181⟩,⟨⟨Z1034,Z5165,Z1034,Z1034⟩,⟨Z1756,(R Z6026 u4 4),Z1756,Z1756⟩,⟨(R u48 Z2471 48),(R (R Z7591 u19 19) u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3710,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1254,Z5362,Z1254,Z1254⟩,⟨(R u48 Z2032 48),(R (R Z6443 u19 19) u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z2809 u51 51)⟩,⟨⟨Z488,Z3881,Z488,Z488⟩,⟨(R u96 Z1446 96),Z5624,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2188,(R Z6827 u4 4),Z2188,Z2188⟩,(R u115 Z3043 115)⟩,⟨⟨Z671,Z5072,Z671,Z671⟩,⟨(R u32 Z1580 32),Z5817,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),(R (R Z7420 u19 19) u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3229⟩,⟨⟨Z1070,Z5188,Z1070,Z1070⟩,⟨Z1859,(R (R Z6184 u19 19) u83 83),Z1859,Z1859⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7615 u19 19) u83 83),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3491⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3769,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1330,Z5397,Z1330,Z1330⟩,⟨(R u112 Z2071 112),Z6548,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2846⟩,⟨⟨Z510,Z4779,Z510,Z510⟩,⟨Z1489,Z5697,Z1489,Z1489⟩,⟨(R u48 Z2247 48),(R Z7091 u7 7),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3094⟩,⟨⟨(R u75 Z767 75),Z5109,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1630 32),Z5859,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2390 112),(R (R Z7496 u19 19) u83 83),(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z1126,Z5236,Z1126,Z1126⟩,⟨Z1906,Z6310,Z1906,Z1906⟩,⟨(R u115 Z2661 115),(R (R Z7631 u19 19) u83 83),(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z3536⟩⟩,⟨⟨⟨(R Z349 u67 67),Z3830,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1352,Z5464,Z1352,Z1352⟩,⟨(R (R Z2133 u97 97) u121 121),Z6670,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z2958⟩,⟨⟨(R Z588 u11 11),Z4926,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1515,Z5728,Z1515,Z1515⟩,⟨(R u112 Z2285 112),(R (R Z7189 u19 19) u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3130 u57 57)⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5137,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1651 96),(R (R Z5960 u4 4) u7 7),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2432 112),(R (R Z7573 u19 19) u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3337⟩,⟨⟨Z1163,Z5272,Z1163,Z1163⟩,⟨Z1955,Z6384,Z1955,Z1955⟩,(R u49 Z2698 49),Z3617⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31270 ok31270)
