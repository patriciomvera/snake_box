import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s13568 : Store4 := (node (node (node (node (node (lf 1106053) (lf 112163609419908) (lf 3309867) (lf 13288128534)) (node (lf 7674638256168252850312) (lf 14027448521) (lf 882780298318872584) (lf 7674638256168252850312)) (node (lf 95668787273862) (lf 16980353229) (lf 9395585036) (lf 95668787273862)) (node (lf 1523892) (lf 69827109511283) (lf 882795691481792532) (lf 1523892))) (node (node (lf 13356032135) (lf 57729259987013) (lf 3195211) (lf 107763145932836)) (node (lf 1269787) (lf 14363033811) (lf 9002758780282980319240) (lf 1269787)) (node (lf 128104447402121) (lf 1827025) (lf 891790796242714638) (lf 128104447402121)) (node (lf 12819292327) (lf 9445854497302812360920) (lf 135247849406484) (lf 12819292327))) (node (node (lf 95117487743115) (lf 7969930299079227113608) (lf 3244399) (lf 13288128554)) (node (lf 990895282853224588) (lf 119311441748167) (lf 639588115719241740) (lf 990895282853224588)) (node (lf 24741897609229) (lf 136355079848104) (lf 747675608435441678) (lf 24741897609229)) (node (lf 104466222637210) (lf 2105585) (lf 16375513108) (lf 104466222637210))) (node (node (lf 7600770206283894702214) (lf 990906280989720716) (lf 1318934) (lf 1099005860212703306)) (node (lf 160532187643941) (lf 14564270233) (lf 738667307118805004) (lf 160532187643941)) (node (lf 104465417232550) (lf 7852679251) (lf 135249460641806) (lf 104465417232550)) (node (lf 12819292319) (lf 3490065) (lf 882796790993436694) (lf 12819292319)))) (node (node (node (lf 9463472261) (lf 179225630408775) (lf 3350935) (lf 135247849668630)) (node (lf 679957) (lf 16174948557) (lf 9126969352) (lf 679957)) (node (lf 22542605918217) (lf 8523603999) (lf 9395847180) (lf 22542605918217)) (node (lf 12416622757) (lf 139654621749462) (lf 1044925280483049492) (lf 12416622757))) (node (node (lf 110510650499205) (lf 114912455614661) (lf 3490125) (lf 882796790993469478)) (node (lf 120409073885339) (lf 64327135043605) (lf 7748515291257270468616) (lf 120409073885339)) (node (lf 128105521160357) (lf 9445732885817342951584) (lf 9529622542) (lf 128105521160357)) (node (lf 12416639157) (lf 1711438235534327868) (lf 945863679390810132) (lf 12416639157))) (node (node (lf 7526974222789667537028) (lf 181425459003467) (lf 3178869) (lf 14093533226)) (node (lf 86441664369572614550798358) (lf 135804116164807) (lf 76967290503180) (lf 86441664369572614550798358)) (node (lf 103915460010125) (lf 2072749) (lf 7305793436785970806798) (lf 103915460010125)) (node (lf 12685107357) (lf 3350935) (lf 1098962979258581014) (lf 12685107357))) (node (node (lf 7600842271574514024582) (lf 5302214671) (lf 7748263089678137262088) (lf 127557442535506)) (node (lf 98967590600869) (lf 122610245066907) (lf 76970780180492) (lf 98967590600869)) (node (lf 7583703057) (lf 66528305913909) (lf 4966236180) (lf 7583703057)) (node (lf 1564861) (lf 3178789) (lf 11140382742) (lf 1564861)))) (node (node (node (lf 13221601413) (lf 113812943986823) (lf 3293509) (lf 15570108438)) (node (lf 5704458261) (lf 8855378520966094717072) (lf 882780298318888968) (lf 5704458261)) (node (lf 97318121824421) (lf 14967070879) (lf 9076842996352382992396) (lf 97318121824421)) (node (lf 16443154597) (lf 2039929) (lf 882796790993436692) (lf 16443154597))) (node (node (lf 7379454317793297612932) (lf 128107132035271) (lf 3162467) (lf 107763280150566)) (node (lf 981886983952629915) (lf 134705007206611) (lf 1044909887320571912) (lf 981886983952629915)) (node (lf 8560118005452542083208) (lf 1621361843598065704) (lf 891790796242731022) (lf 8560118005452542083208)) (node (lf 12416622761) (lf 8523800639) (lf 115454224449556) (lf 12416622761))) (node (node (lf 7527046286980976582788) (lf 12249052440094493409292) (lf 3219847) (lf 7748524331441874059332)) (node (lf 270367) (lf 14564384981) (lf 76968632680460) (lf 270367)) (node (lf 846773498580074636) (lf 201218144714798) (lf 945833992576909326) (lf 846773498580074636)) (node (lf 16980091061) (lf 3293449) (lf 90162772344854) (lf 16980091061))) (node (node (lf 97316511015053) (lf 122059751022790) (lf 6051171642093026263048) (lf 97316511015053)) (node (lf 1368103) (lf 8389369933) (lf 9395421196) (lf 1368103)) (node (lf 16174686383) (lf 139104933028021) (lf 84665214124052) (lf 16174686383)) (node (lf 1548465) (lf 3326245) (lf 134148203560982) (lf 1548465)))) (node (node (node (lf 11208302727) (lf 113263121064070) (lf 3227975) (lf 91270471270436)) (node (lf 5838725143) (lf 7718232147) (lf 9126985736) (lf 5838725143)) (node (lf 97318121824393) (lf 17114587343) (lf 693632409685622798) (lf 97318121824393)) (node (lf 65424633159703) (lf 136905775456441) (lf 107756703268884) (lf 65424633159703))) (node (node (lf 10403029131) (lf 128107132035269) (lf 3342691) (lf 134151559610406)) (node (lf 103914386186381) (lf 1098999269854716100) (lf 9076842994153359736840) (lf 103914386186381)) (node (lf 163831125213227) (lf 136904835670185) (lf 9529638926) (lf 163831125213227)) (node (lf 1531963) (lf 1056881) (lf 14093533204) (lf 1531963))) (node (node (lf 113809185431691) (lf 14832738501) (lf 7895990173451506008088) (lf 134153572876356)) (node (lf 1319065) (lf 14564368585) (lf 1044912086343385100) (lf 1319065)) (node (lf 3154468879) (lf 16175145169) (lf 8560235084195285319694) (lf 3154468879)) (node (lf 12819325103) (lf 3244303) (lf 945846087204503574) (lf 12819325103))) (node (node (lf 114910844559503) (lf 122059683840142) (lf 78074452492296) (lf 114910844559503)) (node (lf 161631833538599) (lf 14832853149) (lf 9002758782482003574796) (lf 161631833538599)) (node (lf 16174686377) (lf 138555110105268) (lf 1107970178647539732) (lf 16174686377)) (node (lf 178125984563269) (lf 3326247) (lf 945863679390810134) (lf 178125984563269))))) (node (node (node (node (lf 1138821) (lf 116561655931012) (lf 3326251) (lf 115454224449558)) (node (lf 7674638256168252833928) (lf 16174948559) (lf 945830694041583624) (lf 7674638256168252833928)) (node (lf 100066833784966) (lf 14832738461) (lf 882782497745174540) (lf 100066833784966)) (node (lf 1523894) (lf 69826975260759) (lf 891802890870751252) (lf 1523894))) (node (node (lf 891803995215036551) (lf 40136939708425) (lf 3244363) (lf 127554355527716)) (node (lf 6107160603) (lf 14631469267) (lf 74771757088776) (lf 6107160603)) (node (lf 97318121808009) (lf 1810649) (lf 945833992576466958) (lf 97318121808009)) (node (lf 16577454263) (lf 9445854497302812229816) (lf 344084) (lf 16577454263))) (node (node (lf 112709673787525) (lf 8560262142083443769480) (lf 3309935) (lf 127550328750122)) (node (lf 1302559) (lf 135804250415315) (lf 7748272099076415275020) (lf 1302559)) (node (lf 97318390243469) (lf 1117024664621220008) (lf 882783596853936142) (lf 97318390243469)) (node (lf 1548349) (lf 3219847) (lf 16509747220) (lf 1548349))) (node (node (lf 7600842263877932630150) (lf 1695823) (lf 2105366) (lf 15570108490)) (node (lf 160532187676709) (lf 1794139) (lf 747674506507763724) (lf 160532187676709)) (node (lf 96768768655502) (lf 7986896979) (lf 90162369576980) (lf 96768768655502)) (node (lf 17114325175) (lf 3359007) (lf 91264431472662) (lf 17114325175)))) (node (node (node (lf 11074084997) (lf 179226167279687) (lf 3178821) (lf 606230)) (node (lf 221207) (lf 16174948553) (lf 738665108095549448) (lf 221207)) (node (lf 57727112241189) (lf 14967070935) (lf 8560235083095773691916) (lf 57727112241189)) (node (lf 16443187381) (lf 139654621749430) (lf 1107975676205760532) (lf 16443187381))) (node (node (lf 6198790635083801870468) (lf 119310502125765) (lf 3539291) (lf 91264431505446)) (node (lf 120409073901723) (lf 119311307530437) (lf 8560172030501967134728) (lf 120409073901723)) (node (lf 128104447385737) (lf 2900082) (lf 738668406630432782) (lf 128104447385737)) (node (lf 12416639145) (lf 16980549853) (lf 1098986069003108372) (lf 12416639145))) (node (node (lf 7527046280383705464964) (lf 181425459019851) (lf 3211639) (lf 15570108458)) (node (lf 122606218076303) (lf 999917878962176198) (lf 693631310173995020) (lf 122606218076303)) (node (lf 12684992677) (lf 16980517069) (lf 7748515294555805351950) (lf 12684992677)) (node (lf 16980091067) (lf 3482023) (lf 1107970178647539734) (lf 16980091067))) (node (node (lf 1187857) (lf 5302181903) (lf 8559919828922833928200) (lf 134155988795496)) (node (lf 94569275629700) (lf 122060556427418) (lf 945832893064855564) (lf 94569275629700)) (node (lf 11879702701) (lf 13724918087124272185396) (lf 134148203397140) (lf 11879702701)) (node (lf 1564857) (lf 3195173) (lf 107756703268886) (lf 1564857)))) (node (node (node (lf 13221798021) (lf 118211393151111) (lf 3342661) (lf 16375513110)) (node (lf 46732801155093) (lf 1728595) (lf 74771756924936) (lf 46732801155093)) (node (lf 101716168335525) (lf 14967038159) (lf 127552744914956) (lf 101716168335525)) (node (lf 134702859460773) (lf 66528440393833) (lf 91264431472660) (lf 134702859460773))) (node (node (lf 7379454317793767399558) (lf 114912455614601) (lf 3195235) (lf 1044926379994988582)) (node (lf 981886983818403978) (lf 134704470319301) (lf 1098953083654324232) (lf 981886983818403978)) (node (lf 8560118009301034123400) (lf 136905372803273) (lf 78070291808270) (lf 8560118009301034123400)) (node (lf 12416622745) (lf 140754603131070) (lf 127550328750100) (lf 12416622745))) (node (node (lf 1171471) (lf 14027432133) (lf 3506557) (lf 8560235113882099269700)) (node (lf 270353) (lf 14564384969) (lf 891789696731086860) (lf 270353)) (node (lf 1433647) (lf 201219084238894) (lf 1044913185855455246) (lf 1433647)) (node (lf 16980091037) (lf 3326217) (lf 882795691481792534) (lf 16980091037))) (node (node (lf 114908697059469) (lf 999913480378695822) (lf 7305550239107557474312) (lf 114908697059469)) (node (lf 30239724216359) (lf 14832853205) (lf 8559982881516640485388) (lf 30239724216359)) (node (lf 11879686313) (lf 136905641074869) (lf 84667361607700) (lf 11879686313)) (node (lf 1515697) (lf 3162407) (lf 344086) (lf 1515697)))) (node (node (node (lf 13355786375) (lf 117661167575174) (lf 3293511) (lf 11006197796)) (node (lf 13745439023113) (lf 7718264915) (lf 7231862342004387381256) (lf 13745439023113)) (node (lf 128104984289447) (lf 14966972575) (lf 738668406630416398) (lf 128104984289447)) (node (lf 12416639143) (lf 136905641238745) (lf 108856349114388) (lf 12416639143))) (node (node (lf 10403045515) (lf 114912455598217) (lf 3178857) (lf 135251071254566)) (node (lf 121506572230797) (lf 1761367) (lf 134149546344456) (lf 121506572230797)) (node (lf 163831125229611) (lf 136355549880520) (lf 8560027918612425900046) (lf 163831125229611)) (node (lf 1414164371881811994) (lf 2105599) (lf 1099005860212703252) (lf 1414164371881811994))) (node (node (lf 113810124972175) (lf 121509793800333) (lf 7895990182247599030312) (lf 135253084520516)) (node (lf 1319057) (lf 16711885013) (lf 1098955282677137420) (lf 1319057)) (node (lf 3154436111) (lf 16175145137) (lf 115458251046926) (lf 3154436111)) (node (lf 12819325087) (lf 3293455) (lf 1107975676205760534) (lf 12819325087))) (node (node (lf 97316510998665) (lf 1712209) (lf 738665108095533064) (lf 97316510998665)) (node (lf 100617059377319) (lf 14832804045) (lf 91268860657676) (lf 100617059377319)) (node (lf 16174686353) (lf 1135043461982617780) (lf 10334978068) (lf 16174686353)) (node (lf 178126521434181) (lf 3162411) (lf 1044942872669356054) (lf 178126521434181))))) (node (node (node (node (lf 1138823) (lf 116561924366468) (lf 3473723) (lf 127550328750102)) (node (lf 188437) (lf 14027448465) (lf 1044909887320129544) (lf 188437)) (node (lf 100067236438150) (lf 16980353181) (lf 7748515293456293724172) (lf 100067236438150)) (node (lf 1482805) (lf 13798705064518622036022) (lf 90164919828500) (lf 1482805))) (node (node (lf 1188989886728962057) (lf 57729259986953) (lf 3293515) (lf 134151425392676)) (node (lf 102815008792731) (lf 14631485651) (lf 1044909887320309768) (lf 102815008792731)) (node (lf 128104984289445) (lf 1810641) (lf 1044913185855012878) (lf 128104984289445)) (node (lf 16577388711) (lf 9445854497302006923448) (lf 891820483057057812) (lf 16577388711))) (node (node (lf 95118293082253) (lf 8560262142083443753096) (lf 3375473) (lf 135247849668650)) (node (lf 17044242358287) (lf 122609976631495) (lf 8559928838321111941132) (lf 17044242358287)) (node (lf 11879686309) (lf 1974445) (lf 78070291972110) (lf 11879686309)) (node (lf 12685107381) (lf 3252619) (lf 84667361607702) (lf 12685107381))) (node (node (lf 7600842271574581174410) (lf 5302214727) (lf 630578716099051528) (lf 16375513162)) (node (lf 99517413531813) (lf 12765570287955625000986) (lf 76968632696844) (lf 99517413531813)) (node (lf 104465417232526) (lf 2007157) (lf 2818752532) (lf 104465417232526)) (node (lf 12819226783) (lf 3473695) (lf 1044926379994693654) (lf 12819226783)))) (node (node (node (lf 13221568645) (lf 179226167328839) (lf 3195205) (lf 1044950569250865174)) (node (lf 679959) (lf 14027399313) (lf 747672307484508168) (lf 679959)) (node (lf 57727112241161) (lf 14967070927) (lf 115458116829196) (lf 57727112241161)) (node (lf 12685058213) (lf 136356019486902) (lf 11006148628) (lf 12685058213))) (node (node (lf 7379382255801213173892) (lf 128106595147973) (lf 3318163) (lf 11140415526)) (node (lf 837756402579759242) (lf 134704738771155) (lf 107761266884616) (lf 837756402579759242)) (node (lf 6789194545579406164104) (lf 1908841) (lf 78068144324622) (lf 6789194545579406164104)) (node (lf 12416639129) (lf 16980549821) (lf 13153894420) (lf 12416639129))) (node (node (lf 7527046286980976582794) (lf 1679437) (lf 3252619) (lf 16375513130)) (node (lf 999903581619609754) (lf 1108007568621101266) (lf 738667307118788620) (lf 999903581619609754)) (node (lf 11611185293) (lf 16980517037) (lf 107761669537806) (lf 11611185293)) (node (lf 12685058221) (lf 3547567) (lf 10334978070) (lf 12685058221))) (node (node (lf 9346855575561) (lf 114912858267791) (lf 76974940848136) (lf 135255500439656)) (node (lf 98967322140804) (lf 120960977617050) (lf 1044912086343401484) (lf 98967322140804)) (node (lf 11879702697) (lf 13724936101522781667380) (lf 135247849242644) (lf 11879702697)) (node (lf 1564849) (lf 3227941) (lf 4966400022) (lf 1564849)))) (node (node (node (lf 882795696314450053) (lf 117661570236615) (lf 3162439) (lf 16509747222)) (node (lf 2080579607) (lf 7718215763) (lf 945830694041600008) (lf 2080579607)) (node (lf 92919941079177) (lf 17114587351) (lf 134149814779916) (lf 92919941079177)) (node (lf 1098981675520925860) (lf 136905775554793) (lf 1044926379994693652) (lf 1098981675520925860))) (node (node (lf 7379454317793767399556) (lf 128107668906183) (lf 3228003) (lf 11140677670)) (node (lf 981886983952621706) (lf 134704738771141) (lf 9127411720) (lf 981886983952621706)) (node (lf 8560118009301034107016) (lf 136905372803241) (lf 945833992576483342) (lf 8560118009301034107016)) (node (lf 16711622837) (lf 140754602934462) (lf 135247849668628) (lf 16711622837))) (node (node (lf 1216014783430656015) (lf 114912724033677) (lf 3383707) (lf 115461874925636)) (node (lf 1319071) (lf 16711885015) (lf 76970780164108) (lf 1319071)) (node (lf 25841409253391) (lf 1974385) (lf 1107963581578166286) (lf 25841409253391)) (node (lf 8523341855) (lf 3293453) (lf 891802890870751254) (lf 8523341855))) (node (node (lf 97316511015049) (lf 114363102445710) (lf 639585918843469832) (lf 97316511015049)) (node (lf 161631296618535) (lf 14832853197) (lf 90169349013516) (lf 161631296618535)) (node (lf 11879686289) (lf 139104664330421) (lf 1044919782924828692) (lf 11879686289)) (node (lf 9445588753034933305504) (lf 3211559) (lf 891820483057057814) (lf 9445588753034933305504)))) (node (node (node (lf 11208351879) (lf 117661570228358) (lf 3342663) (lf 7305793448880598712356)) (node (lf 101165808427144) (lf 120410953392339) (lf 7231871349203642138632) (lf 101165808427144)) (node (lf 101716168335497) (lf 1827037) (lf 78068144308238) (lf 101716168335497)) (node (lf 16577405111) (lf 136905641238713) (lf 127550328487956) (lf 16577405111))) (node (node (lf 1207006484530069517) (lf 128107668906181) (lf 3309929) (lf 107757106135082)) (node (lf 121508719730843) (lf 65426781003847) (lf 135249057988616) (lf 121508719730843)) (node (lf 1417261) (lf 136355549880488) (lf 90169483231246) (lf 1417261)) (node (lf 12685107355) (lf 2105597) (lf 1108013059601661972) (lf 12685107355))) (node (node (lf 113811198713999) (lf 13758931085) (lf 1318932) (lf 115462009143366)) (node (lf 1351717) (lf 14564368537) (lf 9395404812) (lf 1351717)) (node (lf 97318524477583) (lf 1153054011328954544) (lf 9076842997451894620174) (lf 97318524477583)) (node (lf 17114325179) (lf 3326223) (lf 11006148630) (lf 17114325179))) (node (node (lf 114908697043081) (lf 7583965201) (lf 747672307484491784) (lf 114908697043081)) (node (lf 819750800968704134) (lf 16980353237) (lf 882782497342308364) (lf 819750800968704134)) (node (lf 12550856885) (lf 136355885252788) (lf 747687700647411732) (lf 12550856885)) (node (lf 178126521466949) (lf 3195179) (lf 1098986069003108374) (lf 178126521466949))))) (node (node (node (node (lf 9262121092) (lf 1630279) (lf 3506491) (lf 134148203823126)) (node (lf 221205) (lf 14027432137) (lf 1107960283042840584) (lf 221205)) (node (lf 1384489) (lf 6376087583) (lf 107761535320076) (lf 1384489)) (node (lf 64324987297813) (lf 136905775308983) (lf 945846087204503572) (lf 64324987297813))) (node (node (lf 92918464454791) (lf 57729259970569) (lf 3342667) (lf 135250937036836)) (node (lf 120407194837147) (lf 1744981) (lf 9127149576) (lf 120407194837147)) (node (lf 101716168319113) (lf 1777873) (lf 1107963581577723918) (lf 101716168319113)) (node (lf 1107989974287311014) (lf 9445854496202495295672) (lf 107757106135060) (lf 1107989974287311014))) (node (node (lf 6346382602072256233604) (lf 181424653697099) (lf 3457393) (lf 606250)) (node (lf 34636696838159) (lf 135804653068499) (lf 78074720927756) (lf 34636696838159)) (node (lf 11879686285) (lf 2072781) (lf 9529802766) (lf 11879686285)) (node (lf 12685107373) (lf 3318163) (lf 1044919782924828694) (lf 12685107373))) (node (node (lf 7600842271574581174406) (lf 43435743043599) (lf 630578717441228808) (lf 16509747274)) (node (lf 99517145063557) (lf 121510733439131) (lf 891789696731103244) (lf 99517145063557)) (node (lf 104465350049934) (lf 66528306159669) (lf 107756703105044) (lf 104465350049934)) (node (lf 17114325167) (lf 3522847) (lf 1098969576328445974) (lf 17114325167)))) (node (node (node (lf 11074117765) (lf 118211393167559) (lf 3227973) (lf 14093533206)) (node (lf 679963) (lf 16174948497) (lf 74769609441288) (lf 679963)) (node (lf 57727112224777) (lf 17114587355) (lf 9003056020057410568204) (lf 57727112224777)) (node (lf 16443220149) (lf 139654554370230) (lf 91262283989012) (lf 16443220149))) (node (node (lf 7379454313395251101828) (lf 110514274869385) (lf 3514795) (lf 8560172046994641551398)) (node (lf 981871590655615114) (lf 121510330785989) (lf 945830694042025992) (lf 981871590655615114)) (node (lf 8560081976655523119240) (lf 66527500509225) (lf 882783596853772302) (lf 8560081976655523119240)) (node (lf 16711622839) (lf 1153060609204125884) (lf 13288128532) (lf 16711622839))) (node (node (lf 7527046286980775231620) (lf 42336231399437) (lf 3187075) (lf 16509747242)) (node (lf 999903581619609742) (lf 1108007568621101254) (lf 747674506507747340) (lf 999903581619609742)) (node (lf 12684992653) (lf 138554572898476) (lf 8560181040999756775438) (lf 12684992653)) (node (lf 12685058205) (lf 3178761) (lf 747687700647411734) (lf 12685058205))) (node (node (lf 82209907429036952849055752) (lf 122609439662223) (lf 639585915353808904) (lf 82209907429036952849055752)) (node (lf 98967590576260) (lf 6241869901) (lf 1098955282677153804) (lf 98967590576260)) (node (lf 11879702673) (lf 139104933028053) (lf 180244) (lf 11879702673)) (node (lf 1548473) (lf 3309861) (lf 127550328487958) (lf 1548473)))) (node (node (node (lf 9597689991) (lf 963883583378350214) (lf 3211591) (lf 7231871364596804927524)) (node (lf 5838675991) (lf 6107619411) (lf 1044909887320145928) (lf 5838675991)) (node (lf 128104447402149) (lf 14967038111) (lf 135249326424076) (lf 128104447402149)) (node (lf 1499191) (lf 136905775456473) (lf 11140382740) (lf 1499191))) (node (node (lf 9597722763) (lf 128106595147913) (lf 3309923) (lf 127554489745446)) (node (lf 15944730714125) (lf 1098999269854716114) (lf 115457848393736) (lf 15944730714125)) (node (lf 163830319906859) (lf 132506789159081) (lf 1044913185855029262) (lf 163830319906859)) (node (lf 16711622825) (lf 1056893) (lf 606228) (lf 16711622825))) (node (node (lf 1216014783430770703) (lf 14027432077) (lf 6420223625954293252120) (lf 127556503011396)) (node (lf 1319069) (lf 14564384921) (lf 945832893064839180) (lf 1319069)) (node (lf 3154468903) (lf 13577380161131920359472) (lf 9530064910) (lf 3154468903)) (node (lf 12819325111) (lf 3211535) (lf 90164919828502) (lf 12819325111))) (node (node (lf 114908697059465) (lf 122059751022734) (lf 7748272096877392019464) (lf 114908697059465)) (node (lf 161631833489447) (lf 16980353243) (lf 8560036924712169029644) (lf 161631833489447)) (node (lf 11879653521) (lf 138555110105300) (lf 1098962979258581012) (lf 11879653521)) (node (lf 1613893) (lf 3309863) (lf 107757106135062) (lf 1613893)))) (node (node (node (lf 13355835527) (lf 1646665) (lf 3162443) (lf 8560172045895129923620)) (node (lf 118759605141657) (lf 119861130461395) (lf 8560036922513145774088) (lf 118759605141657)) (node (lf 128105521160359) (lf 1827033) (lf 882783596853755918) (lf 128105521160359)) (node (lf 135802102669479) (lf 136905641107641) (lf 134148203560980) (lf 135802102669479))) (node (node (lf 1207006484530167821) (lf 128106595131529) (lf 3211631) (lf 13153894442)) (node (lf 990895282853224602) (lf 65426780905495) (lf 639588114377064460) (lf 990895282853224602)) (node (lf 33538124898341) (lf 131957033337000) (lf 7231871352502177021966) (lf 33538124898341)) (node (lf 12819325083) (lf 2105593) (lf 15570108436) (lf 12819325083))) (node (node (lf 6420178585566483398790) (lf 14832738445) (lf 2105364) (lf 14093533258)) (node (lf 160531650773029) (lf 16711885001) (lf 693631310174011404) (lf 160531650773029)) (node (lf 105015105872015) (lf 7986913395) (lf 134149948997646) (lf 105015105872015)) (node (lf 12819292335) (lf 3457297) (lf 91262283989014) (lf 12819292335))) (node (node (lf 7674638256168252850316) (lf 14027448525) (lf 74769609424904) (lf 7674638256168252850316)) (node (lf 100067236446375) (lf 14832803997) (lf 76970780344332) (lf 100067236446375)) (node (lf 1491124) (lf 138554908508340) (lf 90162772344852) (lf 1491124)) (node (lf 116561924391109) (lf 3244331) (lf 13153894422) (lf 116561924391109))))))
set_option maxRecDepth 524288 in
private def p13568 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10c23c6c10b01e91e2e0cb818502fd1c8e3918246818b031402b478987fe0822386c35f0e191e1e00d821a88c7006c388445f88be0214231478582ae03d23c1c40b03f51e0637180de8eff00ec066470182821c0234bc2650d2e091a3bec01d08051dee08a8779803204023bbc1af07491dd617982ea8ee7004c1004771846a086c16a833a8edf0b6416882148edb06040bf86778372065c33b476b82de020a2f0c2bd041916462f080850b211da613282468e9f0a9c3a7476785761d9615382a08ec703340344761839a05ac0fa475f85c60922347c137027a1a3c075475d886a0cac21183ff076d1d6e14182188eb3045c0804757836204ca3aac19102fd1a1600786848e5704ac11b833e8e471cac21345d384960b8c15282bb0e3d08fe11f87228b03160404285d280a30214245404d80a2000c02645ab810a16aa3a9c1af07451d46125874f85c60a8a1f6c2b105450ede13383b6878b0f141f6460d811618321dbc3b704111d3621a832b08461044124830785c60a8c15381fc81a30c1c068474b845a08023a4c0850af91d1e15982048813087c204474585760a8239dc2bb0e751d0e0db83a28e830b4c150473f8022080239ec2b305411cee17182a48e7301c402347378d2207e239ac08d0be91cce08d810081af02bc06b80bb06511cc61ed84008e5f0e8c19e472d80421c62395c3c9026d1ca611482188e4f08b410c4725886a19fc3594723801a080a390c27f04011c7e132820c8a5f007c297471d833203e238dc15501f11c66116821a8d031a0410547178022080c10082d105f60ca238ac33f067606dc389c2d507451a4e349824687eb04241fa46f18372065c0c146e982aa04da369c22504151a661c9836a860b099c34c824681ab035408a81930202040c0ef81f483a70c140e980c08d5706e409c469d8222040212dc25b040919e6111820a8813102410c444f821e037a224c13901c611160dc80d288830f2406f8137020e054c080443b80721aaa216c393070b10cc22583848813098c12343b9802603ba1dbc247043e093410042e58352069a069c1850301034606882e480df034c037435787720d5a1d4c3b707510f4e20483d287ab10b41ea43d1885a0f4221bc44f08910ef6227843a865710dc19540c981a203221bac3bd06e90efe1df86d2885f036c34e43e781b611121e0c0d9085d0eee1dc86e881ab002c378408381b6020a040c0db010102fe06b80be80ff036c03f40cf81aa033a066c0d501990d761e0835c813f036404f43a7877e0e9a1d2c3bf07490e8e1df83a287430efc1d043b587760ed21d9c3bb07650ebe1de83ae84f303641f34275865619e4220416784f20c8413a416382c607b40b343eb882e0faa218c43106550f1e1e3824b05c60a9415d86828dd71bac104471180121b6a1eec40907b90f6e21683da8e1f0afc106470d87260e12385c10d01ed1c2600d80068dbf083420b83fc87d3038c19586df07d11c1e1068351089a1062382c01301d51c0e20d80f8889b11342204701889e0fa406f46ff8ce6103237ec3ff04191bde0ab86f68df71ac407b46f98372060a228c42106a610fe228843e8def1ac407c443988720caa219c43306551bd60ac81368de7056409d4035822a03aa019c035000200ca34ec17500fd115614382f506511116146807e86eb0dd417e83ae8183035c06043e7835a10ba1e6c2d306260a0419442e581920b941e683e6885f0b5c04f43f987f203da1f0c42f07c110ae006822f04010f7e01d869c87970f2c1ef43cd879a10aa1f1c44508aa0f8a225c45108951bc608a80ec8083010400346e18dc20382340c68106551bbe01d801d000d111e1e584468ddb04ac07546eb83f61a4420a46e982d209f41ab46e78cfa04e2372c1fd08260fc407146e38d8e03da370c3ef082310b4208440b8656102c36fc44f08611b7601d80b48db700e400346c187e60f3e22783ce87f30fe4360820a8db300ec00346d78072012a139c30d04e60bcc17a820484e70a041398328826b041409640e581ca04d2139c22b04e51b5601c8046885310bc21446d385be0e92368c1a103051b3e0b981cd01ca054219cc33906ed027606c809c8d431a8409c43d787ae114421043f586560fd407a46bb88320f6622683d888371aec10443ff885a106a1e2c3c507fd1b360aa813a8d9703d4364c0e10d8f1aa41f94403806e1aaa1e4c3c908051b1612586a102751a5e34b82088d870f241fc46c18792107235fc45107ad1af600580ea8d77106c21683f68d0f003434346a58d4a0caa211c44d08450fc61e483f08d73038c35bc6a907f51ad6116833a8d67055c09b46b186560fd61fa845108651abe08580e08d5b056c07c46ab8022001a354c44f07d11a9e01b80628d4b10dc351c42504951a862008425885a10921e3c42506560f1c21b468d82ae1a34338469f806e1a7600f80068d3709941258699841a1a5e20b84208d2b09240fe8693883e1a46227840a8d1f041c07a43c387860fd40cb80f88d1b0ff41e183f501e91a2e0cc80f6816f06540bf403f816e00fa344c009006e1a1e00b80068d0b00dc003468386560834340c433082f114420b43ff87fe04e233dc32b0cf604ea33fc44d07fd10d621a832a8cfb0cac33dc3ff0cf3113421a46778ce203e433ac3fd0ce711441fa467182ae04ea337c15701f1) (ReplayFast.packedGroup 6 0x1f3e22e87ce828b11740a247a388ba1e8a22fc45d08bd1c5e22e8716879b11741e6427388ba09ca194c45d065107d622e81f48ddb001401646e980161bb235cc6b90dd10f160dc83c490f30424070486d82821e02366c86d0d9921de21084270ce621d61e488738e361bc43664871845a080a07fc11701fd21be374886d8cea1c6a230c26b0419117622e808508c121ae0ee81c090d306240bf42cd86260b32433c21f068107860c8837c83b7076c0f042d785ae027a3e3c1a50f8e2022432c2a505460b4418982ce8f3b0b3c40543a5874a1e743ff4103820605b40824863823205743bc41b3836605fa16bc2d705ba0a8240ec38b109a0b5440e486182ee020a17ec2d105fa0ca20e8c1d1075d217e0b98150851f075c0d3407f851e01fa1e7c191079d0ade17f82b690bb073c060485b816221660e787bc87f3043411283f88d3b057434e46c18e160434360882890af182c42ac0850b6d02463fc809100491b2e08486ca90a7004c0764851834203f20cec1890339213e0c880e8909b06941c742e583060b940c0431b815a07860f0818282f7017c18d8062817f0bfc05f407f82f601fa3d4c001032205fc1e7c7a90301024e1e7810901260092425c2a100021152424c1df02e207d2423c117068a03a2422c2f305a20c2c194445588aa080a421c24f049121060d481af06f11156102845505451ed6101820105a21ed23adc2310eb60cea314c15b0c510f9e0f983e68187015c17181b9018602d241fc6ff0ff11e060858780907b0e441a0483b872a0dda41cc11701d520de12781410d410da60c2836906f920d63bb837c90670c541da439b846a0e6c19d4825904a0e2238ec4330ce6055c38e43d3872a0df204dc227021a1fe41e9809a8d1f055c3474831872a0e223c8c759022e03b43c880ea905f1f1422f482d86fe0ddc0da879c8ef706141bf40d5806a1dec0b580d490570aa43fc425f84ae097a414c227013509be137826d0651209e1f784098822109420481f88d8f042c0ab86c6904b0e340f18318904706bc1d3482183b60332197c2a9065d0c6e18d80cc8d8f1b1c3c6470782b209ac383436987220cc2181c10f06d103ee111820881b7088c06d409d81f600ae04e802a85c306941c641e583ca033204ec09d013e0b840174047808e012c18180be84bf097c194481f861a1dd203ec07d04ed20760da83a68dc3089c08786e0903714e440cc0850a51205e15182a5102b0b4415c481387a20fba29ac1a501fd148e3fb8523010a14d2408c327059d203e18e831f0571203600c871090170a8415282f305711e5616082350f290dae0f383b482cb0594080414f829e051c0fa432f8d521a4421b80e103f60cbc1b54809834a05fa403c1570f19201611181fa90070884105480186160b3a3ffc2db05411ff600d823704350da6070836906611aae35581808ff7022c29a419d833a05fa3fbc08d0a711db60ab876c8f9f075c3e740d58032035206bc03901ad0f9e08a83e68d330d7c34c413184fe1fda097c13103e604ba0d6c1ad013d1f7e0ee87f08f870b6c3ef40d981b21f0a3b0c28f0ec11fe611381fa8fef0a0410047f585ee0eba3f9c00f029a03aa3f8c30f07690fa60a083e88fdf0b2415247ed85660a8a3f5c39506751fa61ca833c8fcf09a40ac87228fcb0be405f47e3837a06023f0c24505160a1c1a740df8282037a340c2210d011f7e0da8373074d1f7610d828104391f6e1d781cb0fb306340c041f183e207b405581c08f0f08bc3c3425b8022096a3ebc1810352060a3d4c1d701de1ea407647d5845a0cfa363c6c701bd1f4e1ca83788d431a8412447d1872a0d02049c6910d5207ec04980e08f8b06c40d481028727089c1c981fb0f8a0cc2033c00f029a03ba032c065000a019a3e7c1bd03e91f3605682f901811f2e11b801b043100c60158031051a10ba3e4c17f0f8f07140c142ed85b20b4410d414b80420bb4175830d058a08720a4c31d064a09da0a2c14b028a07d20a1c143029207d21bac1d106e91f16208843c86bb1edc3ad835c8f87045400580190eb203b401a87918206077c0d4845e87cf006400583e7036603b21f3c02b07ce1e4222ac30b08a91f0612786938d2607f23dfc30301811ef617f80c08f770a9415182d1059d1ee601082188f6f0a2c1ae47b585f60ca23d9c11701d6000408147b1804208723d7c27f04ed0c6618c83b487a70f4c209409b813600923d0c7a106611eb6090877888ab0b4c22a47ab84d2092a054c1c9015202fa3d4c1ab0f451e9e0f08317019d0f5e134824b07ae015a3d2c1db019d1e8e0b981c703e9036e15481fa81b3036c06c80190016045401541678f460a0c1ae827102ce05ec18d805e8f470a0c0b8835c8f430ffc21e479f83b60c4405580cc8f3b0b541d241cd839a071c0c0477f80ce018c18b81e10efd1d860bd80828e7f097439f417585fe0a8a040c2f505f60a8a027c04f009205d4040445f88be1d8206ac45f01a91c5e22f871681af117c06b445588be11521e6c45f079909ce22f82728653117c19441f588be07d213ac27506a50f161e280e28dc31b840fd40f5821a03d21fcc2bf03320fe23cdc6a901c11e6601081028d5b1ac43564797802e1b62398c13b0e62015a3cac021043510b61af842c8f2710fc1a847918032002c08a8030806b002c01a478f886e)) (q (ReplayFast.packedGroup 6 0x56c37fc7f90dfe03d21b3c3670661208e3ee82188b8b203c3ba43b385ee0baa0e5c1910eaa0b6c1d9881d039606022b9c5c5010a15ca3c2c2a50f0a0a8220dc26502ae106a3f5c1f50236069a3dbc30b0f6d1f76160826e8f6b0504387441b844a106c07a478f84660ca2315c0870b6d0e261c48823071d0f36159873d079a07fa2a0c54102b6056431545418a82055c2a242fb85f6220a3b5c2a505420ba44414339801a001a11dc0010f6901de168878e805b0ce44164017801a005c11d807700591da641682f70fd91d8e006822f0405096e19482af04b506ce114820303fe000413f8728807f10041ea803e81070794041876b03da1d8a0d6c1ad0366027a3b0c3590e291cbe04188610ec207cc397420184a608ec00682008e031fac3b442ed85420bb415242358fba08d410d462f8fde0b2417682a0893b1b0c43a449b893a126c380810f0c5d209e04680890acd1d7e0cc86c08e03042424d46e5913a07d211ac2350651044e38083fa8223044408981f4813b066c04e444182820fc422046d78b721aae042860e87a702142dc428f832207843aa818107a60e74147440f83fa1b9420781850cfe1aaa1e0c0e30dca0fbc15384250ebe0a8a1c9c25500221b5a176c02105d90c0e1de86a9044e043c181839283d30f0401941a98302060c17281a903d206521f5c89b07d61b4a410c4ef010a136a3d0c10f044a1e8436947f18032040a3c3c09700491e1614e87df10991de6267808509c51dde20e8890823304643df471b8546060442c80b28dbf09ac36f86f28e1f055c4404677830606043d3885a889319dc0c043a582a604da1ccc1410891037e127882701bd0e1e08381530ce90dee150817f06f606bc1c383a4851b00ec034402980520a3404141b1835606c40bf42d3823e0e641c6831506820b2e16982ca82f707b40bd46b1823a1de2052c6b10e35012635380650002208405280488c5309ac38745f584ca1c3a14fc2ad05860a7a115c22b0582086a086c10d0f0905ee0bb817a8a7f02142fa43798a7e056431441e3872a20c41c681e30fe10b6e1bc837f05b61dda390c1090dc504a60c98129024a07d2176c2f305da1c82139c1170f3103b60768180826300840068787045e04c41398218826304c4394489b821e038240ec1ab1135114613484508fa7069440e43bf877e0ee21d9c1eb07651c860108720863706fc18d41d983b20512072c1b101c91efe00e87be8d3b007434e4315871a0c541c5419383260eb43e9477384ba053403383bf8e0a004c102877306ea0efc1a74845911e211212bc2570095150e14182768a7f14fc0ab854290ff04241cdc14107351bb60ec845e81cb05cc072457d810e171a255c87f0dda15f217ac2f506160ca224ec49b0956042c24e48b185920852457c8a505d20ca2081c809034a040a456c30b059e0c8c17548ab8316063c0fa469f80121a7a206c41307e2103433980f70f16038233ac02102010e6e3c286750d6506de116833b07360e5c16d81b683cb01840f280629153000c37446ed8212043c2ca461f80061bb224dc49b0c3e043430b487f890a21fc23d430185a60a1c163883b06020ca2447c321064e0b2a3f5c88f08411176008845c82f30e543f5834102f204b2419c17f0207040c0c147c5871a0e2c0ee88328207040c08287c51109229e0f987130e2a05e41a048a5854a0a8c451c2c50f1f0abc194469986be1e3c34c40ed81da05fa450c2b300221152448c2211122200a166c21b059a0862144c2890f691b360c0817f0372065c3664739806e1ce244fc1f50286227609280ea9137069c08881f4876707b40d0813285c319641b0865483cf226c0f38869076a20cc1d9831f034a0b843d98755074d1f663ec81f49137079c0a28869833621a2228c4510f552266000887185920c3615282a1043b08743ee830d05e60bb419447a38592202a215c2df074509ce18987b4847f00343fe823f08561f2c16882fb062621ec19440ef845a0b2410d8215000221c413982a481db075c07780ed03561e8a3dfc15d01f90b7616b82dd035a06ca0e4c0b5015e07243df4137828204da44bc269049e091a3c4c2250f111b8e37180e08e9b093c3a647a5815e1e94059489391260caa44ac267078d224e1ff84110416224615d876503f51e2613287890655223e20b871e911b05e40d581f487970f2c037488b8382075c0bf4889861a09da0dbc8710d6a1f5400081b70e261c623dbc2d306510f3e1e78754877f05e43db433386660efa3dbc3370f6d221e16382a4910b07140ec81f490a7004c01081010f32214c07581df105d220e15583288503084414082428d8b09940ab86c4910303e433a813690970acc4254589850a21822bec57d021a162243fc10b08f921f611883288e830b643a045878ac602342c347b1861a0872390c7b10fba0c341944273861a0bcc155826f065209cc390431186220c5c152411d823204740fa487b84fe20d611c8200903f0a8440f82a48e2f20d40bf46e985661152020c01b00121ba40958041005d117610082550e2d00be11b801b005d115622a82a0879f11741e747a988ba1ea222ac45d08a920be22e882e8f6b11743da42fd88ba0bf2424c45d1091212e22e884a908b1174422425f88ba097a3c8c45d0f21035622e80d484df1174137414f88ba053a0a1c45d0285) (q (ReplayFast.packedGroup 6 0x83c1648760816f069c05b40cf839a0b2416080cf045a1c9c0b7884b0ec1033e0e682c9058a0b043e581b7079a0ca41ac82310676086419f839d000a000409681ed02e605dc06782e50522095c0dc824d03920b8c35081410ef1073615082a5042a0b6417482e710f906de16082c5059206dc10c800502ea1d8419441b7858a0b04118832905ce1ca415182a70b2203d427d4165836e0cdc1ad8164836f0d3c19e81cd029e217a016c1cf06d200b4122416b82a202040a5834e82a307340a7815102d61ac20a5c2f705fa0a8a016c021106606840cd82ed058a18bc0db802d041e09dc0a487af0506052c151828b0eb60cfc1b787eb039a0d3a145c2ed05820ae2016c62f036e008441981a103360bb416282c1043208c4194808105160fb415882f706fe0ddc01683330202117c1a7428b843e022c2b785ff0c261854154835f0f05073e14586230042073c39382d6839f008441981a103360bb416282c10c5e098c10782770506073c351c1a103361a8a0e7c7a70da60d0c3f581bd0fc6073c05882e30496108c1f784350c3f0d7c31243ef8bb60ebe042858a85af008441981a103360bb43d382c5058218bc10c821f04620ca417382a3054e0bfc05881b9037a1fac08081530276100420881fb0b0107a60f480ad8302217416b861f015907a60d0819b037a04740f4428b87de091630881d1810a16fa0b7c8af05ce2292072c1a100420914192828705160ebc0c081d10fc220bc0728674813b008441981a103360bb43d382c5058208cc19482e705460bfc05887a5037a1f3c00186b102de02721d7c19b037a1f3c1d7834f02e605ac08043ef804220cc0d0819b05da1e9c16282c10c5e0fbc10c823106520b9c04082a305fa0bfc05881bd0f9e1fac080884902d60d3a1f7c021106606840cd82ed0f4e0b14160862f041e09dc14183ef0ea61a8e19f87eb031e1f8a1f7c26305060d0c08387eb037a1f8c0c281cf01c202c41f782e30d4506de01081b6823f0e8c3a9811f0f310f3617383ec82eb0b9c0ba87a483671c6439382b3058a06cc13b41b78e5a1c9c16281490f5e09dc14183cd036d1ca601c831d01760b9c3d2467184da1ca2242c4d90d121212288c25d0ce112e625c86890a211a9600b83288d2b00ec343449584ca0832241c2c50ee90a5e24180850929083621986a5082e0a5c1064295852a0a6c34a45f98bf2135a2b2c0890ac917e604284ea8b5316a404285f88acb02342b245b18c0602142d8403f828200fc09b45d388020fbc1cc40f984ca174c07c467b8cf60ffc20887650cf119ee08487c081e7065c0c1817f03720614079867a883f03d43a7841e8b37055c346441f9086107c21386a907920e62027c73f04ba013a23fc47f0036166a027c239009d044e0898136816b1f3405a403d849e00f2123c269048d1d9615d876510091e8e11186eb84ca1baa3c6c35f0fbd1b2616487ef0f460a8419388890edd159e043808b0acd0f6e35187d48013041c004407d82aa1f541ed842500ae028c125402f82aa1b22004c0090f961ff4017831300f91b2608586cd0f1a0614364482382aa201a37ec26b0dfa1f52403c40f0d95200e15d88028fd3055c37b86f10cf51f561fb840110e519c60a7804a81f310041fb81570ce21bc407c47c187de0fdc3d9476d82a6018a18ac31510dd1ade0dc86de8d1b1b2c0c2876c881f061436643f382821adc0714307849e0c1c42140f58282093c20740d382ae042407a83f30d1a1aa40dc80d310f11e0613287808af71cf42bd87ec8ba70ffc21285d28a33021428c4787893a10e23c0c7c1054e1be2380c24f0e011c960a087248eff1ed40a0831485bf080c102828705be090a369c3a30ea606d40bf43b787fe10941db4105872a04122bbc3d107fe089408787870da515d62bc8575085a15da399c01d02ba1cca012c3d107b6009404a805686cf043c1f7843d06ce226a03cc2c505820ca401087dd02ba01e43bf41e580e60792222c24f028219f409c844507811dd6194823104351c0615f87008ea309941e346eb84121bac20c82a708461d4219cc84b11520ce214fc323063e0bac14f4769878a0b243f782a105561dd4187c30f07111d0e3e2818281e703cc07040938446024a395c1e30549087616482a50542207c3ba821d11621dbc190801b04891abe085880707e61a3435481b901a61aba09ac1ed02691ad6083883c836f1f5435a81b70e850c560cb83148e1306643c046b78d6e1aca37cc2a3054215ee17182bb0d350f163b4873c877b075c0e081ef034d0ed61278408871b0a8c45682a087170024384436b8f920daa0e2c17f030607141b5c1c103d606521b4c5cd010a15ea10dc01f1046086a18ac17f030606141e242cb854a0aec380423b82ae1be433d419390d20514427410587160e3418a836b020a223c165823a82f310e4218878307e20ef4153836901c101fe455818080b30e540bc834103d606ac18a83b507150106005812b0f960104395802f00b201fa094c193025207d41ad87e88fbf042421984310ce61aa43d9c0f70f1621e2205c1910eaa060416d81d7075a07020ecc11710d206443d4884f030207643ac40db8816036a1c7c2a503061f7c1c746ed80160f3a1d9c82d07660a8a07fc0ff0dda1eca426c86b07151da616482c505820acc3b481b3065120fe41f870a9063) (ReplayFast.packedGroup 6 0x2434f863f0c4217fc32b8507033221b202ec6630e12182a019c0090d3e05ac3fe87cb00ba09b40a5803309f618c431a862d0c32093c07a8141088a0a9c1e0877b052100ce11b87cb0ffa002400f883302421eb413c803282d705ac31a816b04ea18c43168619049e03d40a08445054e0f0414882a1030a0b0438b4275801205ac34f84fa82d7002400f82ed1066218c1ae805d058a066c0d0832502d5096645582b106f5091e21c86c303321a2c35a8384846b084c1b442338b12017a113c009003e0854116871904ee07fc12c821a843b048c35e405d8012007c02e41378bba04dc27842138012007c109405d80ba0c3210ac01f0ce1017616282c100121e3c10d403f849e037c1c3803e8067017401941e986d2022c19841e3810a169a0e8c62b0ae5024643480908397175c042858483670bcc2e541ad835a178a0c9c0850b65002600481930c1506b604285928327002442a417986be19920b1c63d094620fc321415588560cf2097c0211066214c0d081108163060c3d380b081df0ef41b5817e81370a942e282a08013026c0048538804b022c28c4009801203bc04d8025001203c40aa8755032206040eb812e82ab034404285270e3a1472068c0d10ac1026e004809b01df22641e782b901dd026e004802501361d540c8818103ae03c4097c1a7036221041a4884e8137026c01240d5866617fa04dc09b0c2a047c21c849d0be5026e04d831c814b02140458578813706dc0cc80a5012f021404ac35f0b8100260128009059221c4150801b054e025406a80ef0e7a025c097853b0a5611c404d851a825f21c400d8025025e14dc23780d30a5904be01280850a4a1abc28e40978a3e0214297409580121fbc17182c905420094078816305ba025c134815b012a0f6c2e8409780120b2406a80ef0e7a0a8416e802501e2058c438801b025e05541bc849b08ae116c04b85eb0bf6034c248415585920a8416e82a70fde0b8c438801b040e05540bc802f1046125a0bcc5ef1062123a0aac08502f20554134809482f31674418847e81df0b2410e82a10d920854155882507120e9c0f5831881ab00243f780ef0d920b240f140958496108435f80570132025422c4009801214e4004881881a30d7c2af40098012009405680d10be600bc30840d1836e00bc0e840098012028e18e86148013028c06a8009015b0d642ee4009804a00242f985ff0ade208c43b8897010e1264278846306d100260cc81b710461b3443781850282021437184dd00121222051c0d1004a028c056862681a30094051817901a2065c0cc817f030a047c21c83f1093a038408585ee82f318941af8439093a186a068c1790c9a00bc33540ad8cda00bc32740a3804a034405183af033218941af80a50159028e05185da81a300940c9861501470a4c08f843906560f74212826902b609d43d5824700ae0ec417780a301a1064e18e8025033205e432688230d9a21bc0c281410dc6145400484ba82f30d7c35641518c2a047e1af8612823b19341af864e81ab06cc1e2409d86460c7c1608234804b0724010862f106606840cd82fd004a024606a81cb032500960e4811f05fa009417682c10c5e06b4010883303360684162815101220ecc158832904661ee43d7828505060d3c01983ad02390246176802110661e9c0cd82c505820f34406809d06521ee414281e8805b022c1b440258392047c17e83c50c5e00b401285390c2a17cc24c856f04d205642ff85dd044e043c0bc832f07a21044048402585fa0724016811f078a2064317802506390dc604285a0804b0094199436f810a1662012c1b7004a0d66042858c804b009419dc08509110096113810f02f209a40ac8025065d0cde0438562866702142d64331810e15ba197c43d08860cc41c08352865b1fcc033818d02210bf60e480211066065c17682bb0c5e047c12282fd05ee185217ec2fd063b02142e142fd885a0be604285c085ef10b430942f3810e15b2114c085011615d210ac2a50542085417982e90ede0ca4114880a85af05641eb42d380720e2c246808508f908763b4821c852318e41af863a84e7043c414411f8522072408b8795004209cc080879111320764434811f067a211c0c68848857303bc44c83cf0d910a7612787368083006c0058041000d0a46196802c8397045c0e54049806e01220bac31d02e90a2e0088510835706ac3f5419f833e0b4a144c187065d05ee0b6817a82970c740a5411f823e0e8213bc2ab114508c618587b084330a7442240a985f202a2109c3cd061a084616084828367212c0d941cf839e00042a18726839f08b4144874a839b1744056c0850afd00b6016864b005a02b431641c98bd202142cb41658bbe02142c740ad815a0da404585f2815b008441982ed058a18bc0568021106606840cd82ed058a1e54317823106520f34040814b023e05920dbc0850b4502b63dc827705061a8c38a402d805a02b42f28173810a1652056c02d015a05263a485ce815b00b405680cf86d2022c2f440ad805a033c056830d0ffa084400082a505d209dc3d78327050621ec405872b06760cfc1ce8173025902b601680cf041e084c16482c504ee05243d78285050606dc19d833f073a05cc0968711015a060c0bf81bf115502b63d387cf015905ce0f68173034e0d3c1b8817e836f00b406782c504ee)))) (q (q (ReplayFast.packedGroup 6 0xaec10c80df037206043eb871b016602e40ca40df8e3e106433f813b02ae0522057c219059e0c5c05740d78106072c2bd80df10121f1c0d280d681bf0fbc0e580830af6099430f83c681af1d0c067c1b5032901ae33f842300d5030e01c806a817b1aec02a40838b0e022404140b784d61782052c18b073e0ab41be4079844201e434040a382ae1bfc08682a707ee0a841ff8802813b17540428582810702142ec40798ece1e0a035c7ab04d2056406186f2808310d4219867f0ce61a3a00bc24f002d00fe12781410fcd00ce04485b4802f037c204810708020e9433a40098012007c4388033044e005c009800907be00fc0198227002e004c22a80ed030a0a9c00486e907be010419885c90d32171a020c033044e005c00980ed031a04bc00486e907be033c0cc8085012a022c37b8570802f005c0198009003e08ac1e28215035205bc0774017802e002400f803308060bb41158215058a05bc452827705ea007c10281ff0006083c04140178012007c0198763045e0abc15582dd04de005c13b8216806700cc051403f814a06ca01ec0870b9500ce01e80f101aa002400f80330d0a010404e830d0576084401f86d300d600ec17380bd05461c6c15381bf016e087c03c811f0f0502de4538341036207d203cc0d70f06087c123406b81e2002400f830d042200fc15d868503a201ac08f84350862108c348856f060e021c26f406b810a0254123808b0862087c14e84ca8083010401e80d5016e01ac0bc8439086210cc3618691089601e424986050ad220ac3034079833201e407282bb05420a9c38e816281cb1c340c9406b816e01040198009003e1a1401e80d500d6047c21c86c30e9a1394232810d09d901ae004801f016e01ac15d82a510160b8c3a0821704c6092c0428423012a10d2035c0d50012007c0198685007a06640358085012a1d3205bc03300821d5401e80f1032206040eb81a7035e0784153819701aa02dc122883f093102de0428245107e122203cc6610e1612ca035c08500d5010601e80d5001200cc020800b07be0f3c04d82bb03a2002400f8685016e047c3a684ed099213bc0bd82a90f161a62035c4d9085a136a01ec0d50012007c0198685007a0274020830d04220c9403c803f0e5e06b4072803b05ce0a44151871b054e06e403584e30bbe093c090406b801201ac1278085003e163c090c67d0d2604ec131876c81cb002400f809d00f2033a035c085099d00fe158828e807b002401980e5007e06b40198009003e039401f868501aa00f4148806b010a1d34271406b8e9a133a01ec009003e00cc34280e5007e00ec06a81910eaa0f340c087e303ae06e440e81a7109e07cc0d7813d02c20784156826f00c601ac0b2813908020f5401e84fa81cb00cc07282bb019e00cc004801f1066065c0d08091048a10b417c82f681cb102c04d40b7833208a203cc869022e1d6434e81d907460cf40af81f5031a211a028c1e30bed00fe00f886910661a743e781a10fb100ce028803f006602b407a878d00f2184c19882130b9901e6004801f061a0844192814b0332021439085c1030a084c03c888b03010146019803f016e039402885dd03321634360862281cb00fc072812102e60214069861082e7034c2df4121806603d619d849881cb00cc01f80b7094e168c325875f0be502de2c0803f006618fc0728333016d03962488085090102de06985fa80b70da4045833680a3014423d403f80b600fc004801f061a084404e80e5019e084c17380bd05221b4c0d482a3037e0a9c05b81b110ce1e0a072c59100b700fc004801f061a084441981a100b602f40f440d7812e047a05ec03b05ce06f405e80b280f30ac40c7837e80b7007c419819b035607d40ae8674807f02b40b5803301aa00fc03c80cf052210e421883f101ae03d4072805b0bca0c0c2f340f582821114227863281cb13e418184f680b70a4419584250822002400f81a9037e06f405b81f302c2016c15282a105c61e7c153828d0ff2098c125863280b70a44195841100b60b9c15182a70ff205ca06bc431093e1284144847c80f305ac06a803f0066002400f80cf00761b641e6801500f20f3402d82d280f3002400f82a5054208c4156832904de01cc03081db0f3e0b9202dc0090076007c16082c50fba0ca4039806300c2076c1728161015607cc15181a7054e05fc0c286e10c6d00fe004801f05da20cc15d819700b600fc17b8610807f016c004801f006601e407a803f048a043c27880df0c15016e004801f106606840cd82ed058a0b040198121005a1b6407287b9043609b404082e70546005417f814f01ae016c0264121805a01e6004801f106606840cd82ed079a01e43e7807e807f002400f848906d203d4236803f096903d6004801f106606841768037024203d4192814b04b105ee276842d09dd04860048037003e0b0416287dd03ca0ca207ac01f02ba05ec33a405d86de17aa019c03300ba02b400487cb04c61a7c090823504ea0d7c07a814104f2182c0ab824f0e4509e6045808506d2084c04a40f589e203d428a42758e4a1c742784235824217fc28381990f69048631f85010c8e1d341af85f30c9a03d6045823480bb00cc09080ad00121a7c0b581b70282017407a824f054e0f04151818505c606040dc8836836f13c404284dc82d706dc2f941218066) (q (ReplayFast.packedGroup 6 0x205c0ce80470286015c0c0818d01f5015e0de80a903ea01ec36a4047834603ba022c773001e0f3c05d80230ee6003c1e7819d0fe6019c095818d008e03ea011c00f004603b40c68189113e003c01180ed031a1dcc1e780450346060c0df884d01360e5c16387f3029a097c19a834f00ae1f6a022c00f0ee60f3c0788045023e02ea022c00f0ee60f3c02280bb814e0024456809a808b00dc0ed831b037e046c0c1819703be0112053c2a3101e01b2022c00f079e1dcc0268105008902061af865a808b0c9c00780090df6041c075804504e20192026c0090f39011e04d800903d6011c45681a305860132023c1eb0546203c168808100d9008e01180370ee6003c1e7800901da06340c480470262050c0fa80eb00e21ce40b680bb04ae205c05380c300c904c600780ed031203c40984047801e03b40c4818d004603c4023813183da04cc3f940bf8b5617f2023c037001e050c02381f48103068c026c3a70e85008e0048773001e0f3c07880ed031a1fcc0a6875702ee013400480f100460202026c2a305420c2c01182eb0fca0132040c09b017e2054026c0810099047e004802380461b6a08dc1db037e0ba436e4105820a01ba068c0d1018a023a082c08502a103ee0fa8143043903be0df818281c7002408f40e1898a1e5c27940dd80261ba2064c2210191035e2f688950a59033e18f830b061d032611184a4818f1d4431e403384d600ca05ec1450dc902de25186430c8a0fe42f6409d82b6130204cc253106902562f78789091d023e0bc866680df02542e1406d80121eea035c00910c9015e192814a80ab0f9c010402d81ba00b200bc0dd002d00ce07d806d0179009602d809c804302b400bc017004a06940c18103101206143f887c7005a00243e281b5004206541ca803300aa14c2019c017005a00943f8808f0576069440487c703061f140da8195072a0e4401980e080ab1524239854f02f61482012c017004a0154016809900d6015c2a68533083e1e8c03784be80d7005c0168055004a01ac2a685570f02131c3d1880d08f102660168546804b00b40128538812f066c06b406f901a11ba02ac02d00aa14e202bc0090a610156016801700d6155c3a8857b01a100960168024809f025c18e402d816e005c04c802d009e01bc050805505760a9417181590c161d4422883830c2901560ac826b0e0e1b7c23081b9083206041ec867f089a061402a80570dea0d4c13e8169061207540648141026e0f941f583ca816f00b42f94099805a0cc41b4402d809e005c0b5802d00df0694047818305761ada016c16b009e005c01682bb054a0b8c15f866701320b5a016c16b005a0284027826b02b2118438386df083206e41ec867f0302015c02a86f5030a031c09f8141037609f40b48407080a0f84223806f07d60d5a047c1a50f0a060a019c809034a1d0c0da87c700661be2027c04f00d7005c00480850b5d013e00b80090c0100ce1b981948043212c0674017802e183c1e980178fee005c0b9808d0c15005e0468017020600843004017836204c42b2808d011e0da40aa80330c160d8c010801700d610d2019c0330b52209c019c6d7009e03bc3fb87f1001a02dc1b18032816f1d7419583ff011a02da027c0ef0326013c3fb40e18aa61e8423a404f834a05c40bf81830f9206140708207034a04140dc819f011e02341b481bf009e07d408d853502a604ec1fd86a901c6050427840e1834a060c0bf8207033e041407083610c9905c60d282071012040c3a187c300020b7a070c18508720cac1f883ff01c2041c29a888502e20cfc10f826b0411064e0778193006605cc2aa4033833200ca0c9c1310fed04de0ac870700aa015c1a983bb061207541f180c882630d8c15e819281df03bc291410f81121372077c0ef0cba0554077c0210206043c0778655021e03bc413410f8042040c0d981370c1e04dc01086690c9205640458369026210ec25b850d021e044a09bc1b106c6008421a867f011a023c1b485f30876056409b41b3904e19520d8c08d0c2901ae01c806a835f1cd432841a988261dda035c3d900d506660b78267041902de05b8608832709ac341417b9136204c139404f802200e439f825d009e08f415b8204808f01c40234173892a05be14c829b0d3505961b1865a802f182c2f9801709e1058e09c86d682ab02242d741498f2610ca09cc08d011215ba097c155067d04863f181f4823f14fc2d2410d856a07fa07cc221044612c2077c021045a1c6439382cd0626073c3b840e5849e1a5a03bc01108aa0aac03b82a505d2096c12a883480ef0b1c03b845c81870ba4138405b80b60732041c2231125016e07781cb0106016c061853d0292031605c873b0df9030e132853d02b2160406187f1034a060c0dc86df0e62026407240c38b02056413285dd0c4e18a415f8419060a0f6433f8423049e031427a80c306d103be0e5808300b603bc344810d01f204840428149023e1332090c5cf09c2047e05c824f05c60b2a07cc10d01f2185a086c6890b02037c2ee80850b161c0426640ef8b02039404287a308f503963d1848a81bf007408140d7915605fa03bc23900ed016e02d81cc81670b1c3b5405b80b6020c0e580d70df215ec07282e3054a0aec05980df007600e40dc867681cb052405cc2650496108433986c50de219ba059c6f9040e) (ReplayFast.packedGroup 6 0x1fa200fc00d0022007c00780090bf2174c1da85b08053023427880410c15003609c8011001e013c00680090caa08bc39f400d8012003428281570e4a0504170802902261b1c0838653046e1f42006c009047e003402280490ab2103c1f9400d8012003411f83df06d2015c363860c80af00240a0850c809f0044007800900ae055c027805d0952201c2a5405d80ba0024334822d0e7d0176004802f0ab50116085804480af004400485a90022007c0078403009f008c0848009008901260048505047e142a011c009052d00460088022801f003c056404782121eca008c01110ad010612782948023010400884330ce619bc21886a901e500460088041008e01240b785b88093004402080890d56011e33d841f018a011c26e85290d121222023c0c5008e021429c40478092011c3448056809304241118093081a10540fd87670cf1011e20f808509e10106007805a8053059432a401180820044028854d005206bc2a680e3005303140d940118046010402380490022148c02780890052197a027c0290b6d012600780ad0a461b340c286b90282043c28640479036031442b4045808a02141cd84ea808b0e6c26b404182c6011402080d50e7a1fb44508339008e22b418588a90566003c0788801064e1d0416a80a504e204341bb834b03a60d0c18d812d10c205b417281f100c9011e39e87ed06160acc416834703fe1d04167404580820124022804f0d12011a027c045009e055c1fa84ac809f020432c4049808201240078369038a065c37b808700dd0126024869501ea013c0a887de809f013c3ef4045801e0112024c00f0049011e3bf85068083010406a404580b61872020c0410672011400887ed0e7a0acc007802501e2011c024814107361b1c08484ab00b3021424b40498092021423284e709d2106c276404989aa15ec2694047801e03c402c883b04720eac3db404590960acc3a382030db20a1c14f824306021cf2020c041002200340ab800f004a01140a083f30d6606141fe83c302fd0116007802502ae1374042846509de061c3654041808203c412e82050e7e0b6401b800703d200dc343873f04ba01dc023824305020c8403983930516051c3eb816100910106020800f0f2e0da40128455008a0b1c443838f05c6065c3da808b09ce02e4274404188aa0aac157800f004a010404c8329058e1dac1b4859b01161262020c7e900ba003c01281410d8e010443f84988083021402085ba80bb144c007802500ba021402084da80bb034c24c4057810a1262022c2dd055e0aac3524041810a16fc24485af0b1a15dc112836680670c9c04f400f8272003c36b4029876e1f52007c00f004f0024011c5af010a1802007c023002603b40c481e90152003c22a87bd055e00a4100876b008a009a014c02300260f3c01481e900660474054800f08aa1ef40768189030a0abc1538057016e023c020869906e20252019c01301da062422a82af008e05141df825301660bea014c023005200ca022c1bf0089015e05e8099037e009c3b5403383d2004c22a80ed03120abc019876b04a60efc09e8145037e060c0cb870e8067003c00983cf03d202a422a87bd055603b40048027015e05f401d80d1047500a6011801301da06241e7845503d202a402380bd028a0efc129807b05f5009e00482190e3600ec0584023804607a4054800f004e019c32683cf0eaa06441e6800301820c6c02e805703d202a400783cd01820f3c001831b0eaa065c37680f1034e06ac0148841073a213c1a68343043e026c2a284ff09461504019409b84ca039404e8702811f167404285ee80cf009c01181e9033a011c02087550dda065c0948145109e041c07b83f70d860ffc02e80c9035208241328642808317c4042859e804f009c020405785b60d2440e884e805306440c081bf079e000c3aa87a90152002440e81a7051e213c0f98841073a02941a68161015e0d0c15280290156017a020c041001e008c32c8057011e1fa202bc7810a290106011804100ce009c0f480a9008e06740fa8145043a015c33080a30965015e02b866a80cf07a4023819d0252026c0f440418046009c05f402382d6008c1b2800f00ce0354020808f0f02039a033c02303d202a4007819d008e07d40a2821d01aa019c3c08663014612d2020c1e90142003c19587870822109405a800b0f2e224c1108040816b0cac21284110106224c11080f9060e11aa020c0e1060e154a011c36503d2003c04d8041001602d408e80cf0656031c1ff84110106008c12784a2816b1fa41b2835f011e196c3d184bc808307a41b2809b0152003c0768189017a076c0df80b50076010408e85a3010a035a020c0ed031207a405480bd037e003c0ed80b506ca026c01d8040813702a4004819d008e02f40fa81450016026c1ad833d067e0e5c1208325050e1f6c1a740cf819e13f2073c35f0a2d033e26880db08cd02a60c687e28137039c092812080830344020407b819e221a033c51308da142420d850080af0884375404b810e022c2b5404583ea051410e4039810e1372013c1570eaa0644224402383fa07e4153874504461c7c251400f801e0f3c3b980230d12011401c87110e52205c17180570fe6019c0a681070246049c013818d03ea012c0df824d0306065c07b83f7084a092404786fa80af003c1e786890e52))) (q (ReplayFast.packedGroup 5 0x4c4348062804b05ac00681c8803305ac00680190ee6007c3be80208033005c02f8050802f009c03c8019005a009c0418433082e005c01a84b5097a17d424c40178866105c01380170a2e14242fa84f0802f10e4013808302d600243a68017096a002c012402d82d6003400fc05f03590066331816b001a07243a680270032016c01680830866012420b801f0bea13b200fc0210d120164242401983ee0064023832c8033009c28784d90016036c235400b803e002c08a801902be2142031c11710720d14097405f8ea2009a023c02f017500fe0178047037a00fc02f815d012e014a02fc0370012017c0348073018601aa023c02f006e008c00481810fae00a403f814f00e21ccc0ae86a704e2059c023405d802200840bf87c90306062c02981c1026a03f202ac18102fe06840e081c7004600ac1dc80ba803700140108011007600bc01181f500a6006c0c0803f00be01d402a8011020100fe188879f00d9006e0028011020200140108011007e008c0be8029005e0024367888d02ee006c13880478012015c13f82a106ea0d3a01fc03b0046060c08c87bf02ee015400d879f00d50016002802f837e1b42002c005005e02a44348023028a04440748705007e029c02382e704c20d3c4198849020100160548869000a000400e817501820c6c0a2811101d5008e08181a51012008c00840038006000403440578642204202ac23300d1014e0ae815f03e9013e00488ad00d5013618880cc809312e42ae404786420c9c026402d80a600b201ac6890069005e00b8440808b1e6c218404184ca0d4201fc3750fea0a8a00bc01d002d004600e8020801f0acc004800f0fda0a8406e830b00220b3c3a082d503fe0d1c1bb401181be0082007c1c90012003c0068640801f0acc15082bb001e1074105821f03fe0934007842705660a8c171800900220924323400f8672003c01f857b096900fe36183f1008d00a617480cb0db9008e0c6819100461f4c0148182805700ac3aa4023822e008a01ac0d9004100ce38987ff074500c6010802f8eaa0694015c1a1012100a60f381dd022214d2011c8690206069440485350f52060c0f380ff0fa5002e02a800b022a006401a802b006200cc217401f90d2051401a401b8076018a006c139001a007c00780110012008c00d871106d200a4017866901161f2c131807d0c0500a600487fa804700240ab80290d9a0614365802280531a3423b400d803e00340078011001200a400d85f9001205042e983b5062a1542014c00902ae00a408486cb0226061436684c2805311e4234803f095d007e09c8011003e003c34f859b0045007e006801f0052) (q (ReplayFast.packedGroup 4 0x92000c105000a0064006800b004e016c0008017086210e435483c90026017c2814013873205aa006c01702d600040068590800b000400c816b001a004c00f800500420054377402d809e207a009c001017500460f581ef03821f5a000c02d004a00640138001054e004400280550016061401a801300661a642df40338b7a121c3c485b4802700640128001054e00440028055030a00d40168013010a00f2009c699010a15f2008c025003205ac013805b0022066c0098181037200a41b486e7028200e2014c7e30035004e00c802702d60614009836900b60fa401c4013804a0064008819b032a00040e1817d030a0084013805b055e0aac153801702d600ec014871b06520b8c13d8033008a0fa4218843706da0bc4128842908a60ea2008c011106500060048025003205ac013845505420a8c000801300ae0b8c45682e70f6e016c0ff824d008e006c0cd8832808f1f8c0c28032808b0fa4410403387d210d421182490a1100b6012802d00421ccc0088833033606840fa8019004e016c0b58033030a06043f181b906d201140c386e7011605042644045804a00b40108733002220cc0cd81a103ea00cc0c287e3006b012c1b44033804a00b4008883303360064019802700b605ac1f48045020e0cf4080835502a605241328508805b) (ReplayFast.packedGroup 3 0x2c600040128027004600ac02d816b000e000c20f800503a1000e00181b6800f00040028369001e159a002c025000200bc00281f3012d001600180250002006c0c780288007009c00580250046000401580310d12007401b8007001e05ac0048005005a0e3402e82a703420134001815302ba01fc0dc813b0802104402888050969002e0128023000200ac0188689003a00dc003816b004e0014008802d00ba0684026814f000601840a9815d00a6010c03f83ad037204ec1a783fd06aa10fc0204005804a008c0008031003a00fa000c0010046)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13568 : (runProg 6 (evenMask 217) (s13568,get4 s13568 0) p13568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h61 h74 h75 h89 h117 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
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
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u125 := (R u118 (R u117 (R u113 Z2712 113) 117) 118)
  have u101 := (R u118 (R u117 (R u113 Z2713 113) 117) 118)
  have u85 := (R u118 (R u117 (R u113 Z2714 113) 117) 118)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s13568 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1761 u97 97) u114 114),Z3524,(R (R (R Z7369 u61 61) u75 75) u125 125)⟩,⟨Z404,(R u112 Z2061 112),(R Z6754 u74 74),Z404⟩,⟨(R (R Z985 u81 81) u115 115),(R u112 Z2388 112),(R (R (R Z6981 u61 61) u85 85) u125 125),(R (R Z985 u81 81) u115 115)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z3000,(R Z7205 u74 74),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩⟩,⟨⟨(R u65 Z130 65),Z1821,Z3663,(R (R Z7530 u61 61) u125 125)⟩,⟨Z618,(R (R (R Z2133 u73 73) u97 97) u121 121),Z6815,Z618⟩,⟨Z1025,(R u112 Z2474 112),(R Z7044 u74 74),Z1025⟩,⟨(R u89 Z1397 89),Z3099,(R (R Z7236 u74 74) u85 85),(R u89 Z1397 89)⟩⟩,⟨⟨Z276,Z1866,Z3821,(R (R (R Z7659 u61 61) u85 85) u125 125)⟩,⟨(R Z723 u74 74),Z2217,(R Z6889 u85 85),(R Z723 u74 74)⟩,⟨Z1101,(R (R Z2678 u114 114) u115 115),(R Z7099 u101 101),Z1101⟩,⟨(R (R Z1516 u85 85) u125 125),(R u112 (R u96 Z3310 96) 112),(R (R (R Z7291 u61 61) u74 74) u125 125),(R (R Z1516 u85 85) u125 125)⟩⟩,⟨⟨Z348,(R Z1972 u101 101),(R (R (R Z6290 u61 61) u75 75) u125 125),(R Z7805 u101 101)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u112 Z2286 112),(R Z6918 u75 75),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1196 u85 85) u119 119),(R u49 Z2901 49),(R (R Z7172 u61 61) u125 125),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u96 Z1604 96),Z3397,(R Z7322 u75 75),(R u96 Z1604 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z1788 u3 3) u33 33) u51 51),Z3613,(R (R Z7375 u75 75) u101 101)⟩,⟨(R u9 (R u1 Z415 1) 9),(R u112 Z2070 112),(R (R (R Z6763 u61 61) u74 74) u125 125),(R u9 (R u1 Z415 1) 9)⟩,⟨Z992,(R u48 Z2411 48),(R (R (R Z7015 u61 61) u101 101) u125 125),Z992⟩,⟨(R u89 Z1335 89),(R (R Z3046 u115 115) u121 121),(R Z7209 u74 74),(R u89 Z1335 89)⟩⟩,⟨⟨Z180,Z1845,Z3677,(R Z7568 u85 85)⟩,⟨Z654,Z2156,Z6841,Z654⟩,⟨Z1030,(R u112 Z2487 112),(R (R (R Z7052 u61 61) u74 74) u125 125),Z1030⟩,⟨(R u96 Z1440 96),(R (R Z3182 u54 54) u61 61),(R Z7250 u74 74),(R u96 Z1440 96)⟩⟩,⟨⟨Z295,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3842,(R (R (R Z7672 u61 61) u85 85) u125 125)⟩,⟨Z747,Z2229,(R (R Z6901 u74 74) u75 75),Z747⟩,⟨Z1138,(R u118 (R u117 Z2769 117) 118),Z7128,Z1138⟩,⟨(R u96 Z1548 96),Z3328,(R Z7304 u75 75),(R u96 Z1548 96)⟩⟩,⟨⟨Z352,(R u55 Z1993 55),Z6724,(R (R Z7822 u61 61) u125 125)⟩,⟨(R (R Z931 u81 81) u114 114),Z2334,(R (R Z6924 u75 75) u101 101),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1221 32),Z2962,(R (R (R Z7180 u74 74) u75 75) u101 101),(R u32 Z1221 32)⟩,⟨(R u96 Z1643 96),Z3488,(R (R (R Z7331 u61 61) u75 75) u125 125),(R u96 Z1643 96)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1798,Z3639,(R (R (R Z7387 u61 61) u75 75) u125 125)⟩,⟨(R u9 Z463 9),Z2079,(R Z6769 u75 75),(R u9 Z463 9)⟩,⟨Z1016,(R u112 Z2431 112),Z7025,Z1016⟩,⟨(R u89 Z1342 89),Z3052,(R Z7217 u74 74),(R u89 Z1342 89)⟩⟩,⟨⟨Z191,Z1850,Z3765,(R (R Z7596 u61 61) u125 125)⟩,⟨(R Z667 u73 73),Z2168,(R Z6857 u101 101),(R Z667 u73 73)⟩,⟨Z1039,(R (R Z2652 u50 50) u51 51),(R Z7059 u75 75),Z1039⟩,⟨(R u96 Z1450 96),(R u55 Z3229 55),(R (R Z7265 u74 74) u101 101),(R u96 Z1450 96)⟩⟩,⟨⟨Z299,(R Z1950 u54 54),Z3868,Z7734⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 Z2269 112),(R (R Z6905 u74 74) u85 85),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1142 u85 85),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R Z7145 u101 101),(R Z1142 u85 85)⟩,⟨(R u96 Z1558 96),Z3357,(R (R Z7308 u75 75) u85 85),(R u96 Z1558 96)⟩⟩,⟨⟨Z382,(R (R Z2024 u101 101) u119 119),Z6734,Z382⟩,⟨Z936,(R u48 Z2362 48),(R (R (R Z6931 u61 61) u75 75) u125 125),Z936⟩,⟨(R u96 Z1236 96),Z2985,(R (R Z7190 u74 74) u85 85),(R u96 Z1236 96)⟩,⟨(R u96 Z1649 96),Z3496,(R (R Z7340 u75 75) u85 85),(R u96 Z1649 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1814 u97 97) u115 115),Z3645,(R (R Z7500 u61 61) u125 125)⟩,⟨(R u9 Z525 9),(R u9 Z2099 9),(R (R (R Z6778 u61 61) u75 75) u125 125),(R u9 Z525 9)⟩,⟨Z1021,(R u112 Z2435 112),(R Z7038 u74 74),Z1021⟩,⟨Z1380,Z3087,(R (R Z7228 u74 74) u85 85),Z1380⟩⟩,⟨⟨(R u65 Z225 65),Z1856,Z3774,(R (R Z7631 u61 61) u125 125)⟩,⟨Z705,(R Z2188 u74 74),Z6872,Z705⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z2674,(R (R (R Z7067 u61 61) u75 75) u125 125),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1466,(R u48 (R u32 Z3284 32) 48),(R (R (R Z7277 u61 61) u74 74) u125 125),Z1466⟩⟩,⟨⟨Z330,(R u118 Z1967 118),Z4973,(R (R Z7767 u61 61) u125 125)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2279 112),(R Z6911 u74 74),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u55 Z1164 55),(R u118 Z2878 118),Z7152,(R u55 Z1164 55)⟩,⟨(R u96 Z1600 96),Z3385,(R Z7313 u75 75),(R u96 Z1600 96)⟩⟩,⟨⟨Z389,(R (R Z2029 u101 101) u119 119),(R (R Z6747 u61 61) u125 125),Z389⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 Z2378 112),Z6968,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1245 96),(R (R Z2994 u114 114) u121 121),(R Z7200 u74 74),(R u96 Z1245 96)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3506,(R Z7355 u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z1762 u97 97) u114 114),Z3525,(R (R Z7370 u75 75) u101 101)⟩,⟨Z405,(R u112 Z2064 112),(R Z6757 u74 74),Z405⟩,⟨(R (R Z986 u81 81) u115 115),(R u112 Z2389 112),(R Z6993 u101 101),(R (R Z986 u81 81) u115 115)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z3011,(R Z7206 u74 74),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩⟩,⟨⟨(R Z139 u75 75),Z1822,Z3665,(R (R Z7556 u61 61) u125 125)⟩,⟨(R u9 Z631 9),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z6821 u85 85) u101 101),(R u9 Z631 9)⟩,⟨Z1027,(R u112 Z2477 112),(R Z7046 u74 74),Z1027⟩,⟨(R u89 Z1399 89),Z3101,(R (R (R (R Z7237 u61 61) u74 74) u85 85) u125 125),(R u89 Z1399 89)⟩⟩,⟨⟨Z286,Z1869,Z3824,(R (R Z7661 u85 85) u101 101)⟩,⟨Z724,Z2218,Z6894,Z724⟩,⟨Z1133,(R Z2680 u114 114),(R Z7108 u85 85),Z1133⟩,⟨Z1519,Z3320,(R (R (R Z7292 u61 61) u74 74) u125 125),Z1519⟩⟩,⟨⟨Z349,Z1977,(R (R (R Z6292 u61 61) u75 75) u125 125),(R (R (R Z7807 u61 61) u101 101) u125 125)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2295,(R Z6919 u75 75),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1197 u85 85) u119 119),(R u49 Z2907 49),(R (R Z7174 u74 74) u75 75),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u96 Z1605 96),Z3460,(R (R Z7324 u75 75) u101 101),(R u96 Z1605 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1789 u3 3) u33 33) u51 51),Z3632,(R (R (R (R Z7376 u61 61) u75 75) u101 101) u125 125)⟩,⟨(R u9 (R u1 Z417 1) 9),(R u112 Z2073 112),(R Z6765 u75 75),(R u9 (R u1 Z417 1) 9)⟩,⟨Z993,(R u112 Z2428 112),Z7016,Z993⟩,⟨(R u89 Z1337 89),(R (R Z3047 u115 115) u121 121),(R Z7213 u74 74),(R u89 Z1337 89)⟩⟩,⟨⟨Z188,Z1846,Z3741,(R (R Z7570 u85 85) u101 101)⟩,⟨Z660,Z2164,Z6842,Z660⟩,⟨Z1031,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R Z7054 u75 75),Z1031⟩,⟨(R u96 Z1444 96),(R u118 Z3201 118),(R Z7254 u74 74),(R u96 Z1444 96)⟩⟩,⟨⟨Z296,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3852,(R (R (R Z7677 u61 61) u85 85) u125 125)⟩,⟨Z765,(R Z2237 u75 75),(R Z6902 u74 74),Z765⟩,⟨(R u118 Z1139 118),(R u118 Z2774 118),Z7130,(R u118 Z1139 118)⟩,⟨(R u96 Z1549 96),Z3335,(R Z7305 u75 75),(R u96 Z1549 96)⟩⟩,⟨⟨Z353,(R u55 Z1996 55),Z6725,(R (R Z7841 u61 61) u125 125)⟩,⟨(R (R Z932 u81 81) u114 114),(R (R Z2345 u101 101) u125 125),(R Z6925 u75 75),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1229 96),(R Z2970 u50 50),(R (R Z7185 u74 74) u75 75),(R u96 Z1229 96)⟩,⟨(R u96 Z1644 96),Z3489,(R (R Z7333 u75 75) u85 85),(R u96 Z1644 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1809,Z3641,(R (R (R Z7396 u61 61) u75 75) u125 125)⟩,⟨Z475,Z2083,(R (R Z6771 u75 75) u101 101),Z475⟩,⟨Z1017,(R u112 Z2432 112),(R (R Z7026 u61 61) u125 125),Z1017⟩,⟨Z1351,Z3054,(R (R Z7219 u74 74) u101 101),Z1351⟩⟩,⟨⟨Z192,Z1851,Z3767,(R Z7606 u101 101)⟩,⟨(R Z669 u73 73),Z2170,(R Z6860 u101 101),(R Z669 u73 73)⟩,⟨Z1040,Z2671,(R (R Z7060 u75 75) u101 101),Z1040⟩,⟨(R u96 Z1451 96),(R (R Z3259 u119 119) u125 125),(R (R Z7266 u74 74) u101 101),(R u96 Z1451 96)⟩⟩,⟨⟨Z300,(R u118 Z1962 118),Z3878,Z7748⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2273 112),(R Z6908 u74 74),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1148,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R Z7146 u101 101),Z1148⟩,⟨(R u96 Z1561 96),Z3359,(R Z7310 u75 75),(R u96 Z1561 96)⟩⟩,⟨⟨Z383,(R Z2025 u101 101),Z6739,Z383⟩,⟨Z941,(R u112 Z2375 112),Z6940,Z941⟩,⟨(R u96 Z1238 96),Z2988,(R (R Z7194 u74 74) u101 101),(R u96 Z1238 96)⟩,⟨(R u96 Z1652 96),Z3498,(R (R (R (R Z7342 u61 61) u75 75) u85 85) u125 125),(R u96 Z1652 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1815 u97 97) u115 115),Z3649,(R (R (R Z7511 u61 61) u85 85) u125 125)⟩,⟨Z567,(R u9 Z2102 9),Z6796,Z567⟩,⟨Z1022,(R u112 Z2436 112),(R Z7039 u74 74),Z1022⟩,⟨(R u89 Z1388 89),Z3092,(R (R Z7229 u74 74) u85 85),(R u89 Z1388 89)⟩⟩,⟨⟨(R u65 Z231 65),Z1857,Z3793,(R (R Z7632 u61 61) u125 125)⟩,⟨Z706,Z2189,(R (R Z6882 u61 61) u125 125),Z706⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z2675 u114 114) u115 115),Z7089,(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1489 u25 25) u61 61),(R u112 (R u96 Z3300 96) 112),(R Z7280 u74 74),(R (R Z1489 u25 25) u61 61)⟩⟩,⟨⟨Z335,Z1968,Z5334,(R (R Z7768 u61 61) u125 125)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2280 112),(R Z6914 u74 74),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u55 Z1167 55),(R u118 Z2879 118),(R (R Z7157 u61 61) u125 125),(R u55 Z1167 55)⟩,⟨(R u96 Z1601 96),Z3388,(R Z7318 u75 75),(R u96 Z1601 96)⟩⟩,⟨⟨Z391,Z2030,(R Z6750 u74 74),Z391⟩,⟨Z967,(R u112 Z2385 112),(R (R Z6970 u61 61) u125 125),Z967⟩,⟨(R u96 Z1247 96),(R Z2995 u121 121),(R (R (R Z7201 u61 61) u74 74) u125 125),(R u96 Z1247 96)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3517,(R Z7356 u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1763 u97 97) u114 114),Z3594,(R (R Z7371 u75 75) u101 101)⟩,⟨(R u9 (R u1 Z408 1) 9),(R u112 Z2065 112),(R Z6758 u74 74),(R u9 (R u1 Z408 1) 9)⟩,⟨(R (R Z988 u81 81) u115 115),(R u112 Z2390 112),Z6994,(R (R Z988 u81 81) u115 115)⟩,⟨Z1307,(R Z3023 u51 51),(R (R Z7207 u74 74) u101 101),Z1307⟩⟩,⟨⟨(R (R Z165 u2 2) u3 3),Z1828,Z3668,(R (R Z7565 u61 61) u125 125)⟩,⟨Z647,(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z6823 u85 85),Z647⟩,⟨Z1028,(R u112 Z2478 112),(R Z7047 u74 74),Z1028⟩,⟨(R u89 Z1401 89),Z3103,(R Z7248 u74 74),(R u89 Z1401 89)⟩⟩,⟨⟨Z287,Z1870,Z3826,(R (R Z7665 u85 85) u101 101)⟩,⟨Z735,Z2226,Z6895,Z735⟩,⟨(R u118 Z1134 118),(R u118 (R u117 Z2764 117) 118),(R (R Z7110 u85 85) u101 101),(R u118 Z1134 118)⟩,⟨(R u96 Z1546 96),Z3322,(R (R Z7299 u75 75) u101 101),(R u96 Z1546 96)⟩⟩,⟨⟨Z350,(R u55 Z1989 55),(R Z6715 u75 75),(R (R (R Z7816 u61 61) u101 101) u125 125)⟩,⟨Z920,(R Z2318 u61 61),(R (R Z6920 u75 75) u85 85),Z920⟩,⟨(R (R Z1198 u85 85) u119 119),Z2946,(R (R (R Z7176 u74 74) u75 75) u85 85),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u96 Z1606 96),Z3464,(R Z7326 u75 75),(R u96 Z1606 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1791 u3 3) u33 33) u51 51),Z3633,(R Z7377 u75 75)⟩,⟨(R u9 (R u1 Z421 1) 9),(R u112 Z2074 112),(R Z6766 u75 75),(R u9 (R u1 Z421 1) 9)⟩,⟨Z999,(R u112 Z2429 112),(R (R Z7021 u61 61) u125 125),Z999⟩,⟨(R u89 Z1338 89),(R (R Z3049 u115 115) u121 121),(R (R (R Z7214 u61 61) u74 74) u125 125),(R u89 Z1338 89)⟩⟩,⟨⟨Z189,Z1847,Z3756,(R (R (R Z7577 u61 61) u85 85) u125 125)⟩,⟨(R Z665 u73 73),Z2165,(R (R Z6847 u61 61) u125 125),(R Z665 u73 73)⟩,⟨Z1036,Z2628,(R (R Z7056 u75 75) u85 85),Z1036⟩,⟨(R u96 Z1445 96),(R u118 Z3202 118),(R (R (R Z7256 u61 61) u74 74) u125 125),(R u96 Z1445 96)⟩⟩,⟨⟨Z297,Z1924,Z3854,(R (R (R Z7686 u61 61) u85 85) u125 125)⟩,⟨(R Z773 u75 75),(R Z2238 u75 75),(R Z6903 u74 74),(R Z773 u75 75)⟩,⟨(R u118 Z1140 118),(R u118 Z2775 118),(R (R Z7136 u61 61) u125 125),(R u118 Z1140 118)⟩,⟨(R u96 Z1556 96),Z3339,(R (R (R Z7306 u61 61) u75 75) u125 125),(R u96 Z1556 96)⟩⟩,⟨⟨Z354,Z2010,(R (R Z6730 u61 61) u125 125),(R (R Z7842 u61 61) u125 125)⟩,⟨(R (R Z933 u81 81) u114 114),(R (R Z2346 u101 101) u125 125),(R Z6926 u75 75),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1232 96),(R Z2971 u50 50),(R (R Z7186 u74 74) u75 75),(R u96 Z1232 96)⟩,⟨(R u96 Z1645 96),Z3491,(R (R (R Z7335 u75 75) u85 85) u101 101),(R u96 Z1645 96)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z1812 u97 97) u115 115),Z3642,(R (R (R Z7397 u61 61) u75 75) u125 125)⟩,⟨(R u9 Z513 9),(R u9 Z2093 9),(R Z6772 u75 75),(R u9 Z513 9)⟩,⟨Z1018,(R u112 Z2433 112),(R (R Z7035 u61 61) u125 125),Z1018⟩,⟨(R Z1359 u74 74),Z3080,(R Z7221 u74 74),(R Z1359 u74 74)⟩⟩,⟨⟨Z193,Z1852,Z3769,(R (R (R Z7611 u61 61) u101 101) u125 125)⟩,⟨(R Z670 u73 73),Z2176,(R (R (R Z6862 u61 61) u101 101) u125 125),(R Z670 u73 73)⟩,⟨Z1041,Z2672,(R Z7061 u75 75),Z1041⟩,⟨(R u96 Z1452 96),(R (R Z3261 u119 119) u125 125),(R (R Z7270 u74 74) u101 101),(R u96 Z1452 96)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z1963,Z3881,(R (R Z7753 u61 61) u125 125)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2274 112),(R (R Z6909 u74 74) u101 101),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1160,Z2840,(R Z7150 u101 101),Z1160⟩,⟨(R u32 Z1582 32),Z3378,(R Z7311 u75 75),(R u32 Z1582 32)⟩⟩,⟨⟨Z385,(R (R Z2026 u101 101) u119 119),(R Z6740 u101 101),Z385⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 Z2376 112),(R (R Z6958 u61 61) u125 125),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1241 96),Z2991,(R Z7196 u74 74),(R u96 Z1241 96)⟩,⟨(R u96 Z1658 96),Z3500,(R Z7353 u75 75),(R u96 Z1658 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1817 u97 97) u115 115),Z3651,Z7522⟩,⟨(R (R Z612 u74 74) u75 75),Z2110,Z6808,(R (R Z612 u74 74) u75 75)⟩,⟨Z1023,(R u112 Z2472 112),(R (R Z7041 u74 74) u85 85),Z1023⟩,⟨(R u89 Z1390 89),Z3093,(R (R Z7232 u74 74) u85 85),(R u89 Z1390 89)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1858,Z3799,(R (R Z7644 u85 85) u101 101)⟩,⟨Z707,Z2203,(R (R Z6883 u61 61) u125 125),Z707⟩,⟨Z1095,(R (R Z2676 u114 114) u115 115),(R (R Z7094 u61 61) u125 125),Z1095⟩,⟨(R u89 Z1498 89),(R u112 (R u96 Z3306 96) 112),(R Z7281 u74 74),(R u89 Z1498 89)⟩⟩,⟨⟨Z336,(R u118 Z1969 118),(R (R (R Z6230 u61 61) u74 74) u125 125),(R (R Z7781 u61 61) u125 125)⟩,⟨Z883,(R u112 Z2281 112),(R (R (R Z6916 u61 61) u74 74) u125 125),Z883⟩,⟨Z1180,(R Z2891 u119 119),Z7161,Z1180⟩,⟨(R u96 Z1602 96),Z3390,(R (R (R Z7319 u61 61) u75 75) u125 125),(R u96 Z1602 96)⟩⟩,⟨⟨Z392,(R u48 Z2050 48),(R Z6751 u74 74),Z392⟩,⟨(R Z983 u81 81),(R u112 Z2386 112),(R Z6972 u85 85),(R Z983 u81 81)⟩,⟨(R u89 Z1281 89),(R (R Z2996 u114 114) u121 121),(R Z7202 u74 74),(R u89 Z1281 89)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3519,(R Z7359 u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z1765,Z3595,(R (R Z7374 u75 75) u101 101)⟩,⟨(R u9 (R u1 Z411 1) 9),(R u112 Z2067 112),(R Z6762 u74 74),(R u9 (R u1 Z411 1) 9)⟩,⟨Z989,(R u48 Z2405 48),(R (R Z7000 u61 61) u125 125),Z989⟩,⟨Z1327,Z3035,(R Z7208 u74 74),Z1327⟩⟩,⟨⟨Z173,Z1834,Z3670,(R (R Z7566 u61 61) u125 125)⟩,⟨Z648,Z2136,(R (R (R Z6828 u61 61) u85 85) u125 125),Z648⟩,⟨Z1029,(R u112 Z2481 112),(R Z7051 u74 74),Z1029⟩,⟨(R Z1411 u75 75),Z3104,(R (R Z7249 u74 74) u101 101),(R Z1411 u75 75)⟩⟩,⟨⟨Z294,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3829,(R (R (R (R Z7666 u61 61) u85 85) u101 101) u125 125)⟩,⟨Z741,Z2227,(R (R Z6900 u61 61) u125 125),Z741⟩,⟨(R u118 Z1137 118),(R u118 (R u117 Z2768 117) 118),(R (R (R Z7117 u61 61) u85 85) u125 125),(R u118 Z1137 118)⟩,⟨(R u96 Z1547 96),Z3326,(R Z7301 u75 75),(R u96 Z1547 96)⟩⟩,⟨⟨Z351,Z1990,(R Z6719 u85 85),(R (R (R Z7817 u61 61) u101 101) u125 125)⟩,⟨Z923,Z2328,(R Z6923 u75 75),Z923⟩,⟨(R (R Z1200 u85 85) u119 119),Z2950,(R (R Z7178 u74 74) u75 75),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u96 Z1607 96),Z3467,(R Z7329 u75 75),(R u96 Z1607 96)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1796,Z3635,(R (R (R Z7382 u61 61) u75 75) u125 125)⟩,⟨(R u9 (R u1 Z424 1) 9),(R u112 Z2076 112),(R (R Z6767 u75 75) u85 85),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1005,(R u112 Z2430 112),Z7024,Z1005⟩,⟨(R u89 Z1340 89),(R (R Z3051 u115 115) u121 121),(R (R Z7215 u74 74) u85 85),(R u89 Z1340 89)⟩⟩,⟨⟨Z190,Z1848,Z3763,Z7591⟩,⟨(R Z666 u73 73),Z2167,(R Z6856 u101 101),(R Z666 u73 73)⟩,⟨Z1038,Z2648,(R Z7058 u75 75),Z1038⟩,⟨(R u96 Z1446 96),(R Z3207 u125 125),(R (R (R Z7264 u61 61) u74 74) u125 125),(R u96 Z1446 96)⟩⟩,⟨⟨Z298,Z1931,Z3866,(R (R (R Z7687 u61 61) u85 85) u125 125)⟩,⟨(R Z775 u75 75),(R Z2240 u75 75),(R Z6904 u74 74),(R Z775 u75 75)⟩,⟨(R u118 Z1141 118),(R u118 (R Z2786 u114 114) 118),Z7139,(R u118 Z1141 118)⟩,⟨(R u96 Z1557 96),Z3351,(R Z7307 u75 75),(R u96 Z1557 96)⟩⟩,⟨⟨Z379,Z2021,(R Z6732 u75 75),Z379⟩,⟨(R (R Z934 u81 81) u114 114),(R u48 Z2350 48),(R Z6929 u75 75),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1235 96),Z2984,(R (R (R (R Z7187 u61 61) u74 74) u75 75) u125 125),(R u96 Z1235 96)⟩,⟨(R u96 Z1648 96),Z3495,(R (R Z7337 u75 75) u85 85),(R u96 Z1648 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1813 u97 97),Z3644,Z7491⟩,⟨(R u9 Z516 9),(R u9 Z2096 9),(R Z6773 u75 75),(R u9 Z516 9)⟩,⟨Z1019,(R u112 Z2434 112),(R (R Z7036 u61 61) u125 125),Z1019⟩,⟨Z1360,Z3086,(R (R (R Z7226 u61 61) u74 74) u125 125),Z1360⟩⟩,⟨⟨(R u65 Z221 65),Z1854,Z3773,(R (R Z7622 u61 61) u125 125)⟩,⟨Z676,(R Z2185 u74 74),(R (R Z6868 u61 61) u125 125),Z676⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z2673,(R Z7062 u75 75),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1457 96),(R u48 (R u32 Z3280 32) 48),(R (R (R (R Z7271 u61 61) u74 74) u101 101) u125 125),(R u96 Z1457 96)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R u118 Z1966 118),Z4938,(R (R Z7758 u61 61) u125 125)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2275 112),(R Z6910 u74 74),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u55 Z1161 55),(R Z2866 u54 54),(R (R (R Z7151 u61 61) u101 101) u125 125),(R u55 Z1161 55)⟩,⟨(R u96 Z1599 96),Z3384,(R (R Z7312 u75 75) u101 101),(R u96 Z1599 96)⟩⟩,⟨⟨Z386,(R (R Z2027 u101 101) u119 119),Z6741,Z386⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 Z2377 112),Z6965,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1244 96),(R (R Z2993 u114 114) u121 121),(R Z7199 u74 74),(R u96 Z1244 96)⟩,⟨Z1712,Z3505,(R (R Z7354 u75 75) u101 101),Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1818,Z3661,Z7525⟩,⟨(R (R Z614 u74 74) u75 75),(R (R Z2130 u97 97) u121 121),Z6812,(R (R Z614 u74 74) u75 75)⟩,⟨Z1024,(R u112 Z2473 112),(R Z7043 u74 74),Z1024⟩,⟨Z1395,Z3094,(R (R Z7235 u74 74) u85 85),Z1395⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z1860,Z3820,(R (R (R Z7651 u61 61) u85 85) u125 125)⟩,⟨(R Z720 u74 74),Z2209,(R Z6885 u75 75),(R Z720 u74 74)⟩,⟨Z1100,(R (R Z2677 u114 114) u115 115),Z7097,Z1100⟩,⟨(R u89 Z1504 89),(R u112 (R u96 Z3309 96) 112),(R (R (R Z7282 u61 61) u74 74) u125 125),(R u89 Z1504 89)⟩⟩,⟨⟨Z347,(R u118 Z1970 118),(R (R (R Z6232 u61 61) u74 74) u125 125),(R (R (R Z7802 u61 61) u101 101) u125 125)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u112 Z2285 112),(R Z6917 u75 75),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1191,(R u49 Z2895 49),(R (R Z7171 u61 61) u125 125),Z1191⟩,⟨(R u96 Z1603 96),Z3395,(R (R Z7320 u75 75) u85 85),(R u96 Z1603 96)⟩⟩,⟨⟨Z403,(R u112 Z2058 112),(R (R Z6752 u74 74) u85 85),Z403⟩,⟨(R (R Z984 u81 81) u115 115),(R u112 Z2387 112),(R (R Z6974 u85 85) u101 101),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R Z2997 u114 114) u121 121),(R (R Z7203 u74 74) u85 85),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z1759 u97 97) u114 114),Z3521,(R (R (R Z7361 u61 61) u75 75) u125 125),(R (R Z1759 u97 97) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13568 ok13568)
